import Lean
import Lean.Replay

/- Optional separate kernel replay. This file imports only Lean.
   It loads the dependencies of the proof and feeds the declarations
   in the proof module back to the kernel. It then traces the constants
   referenced by the target, following both their types and bodies,
   and replays the full dependency closure in an empty environment. -/
open Lean

def audit (env : Environment) (target : Name) : IO Unit := do
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut todo : List Name := [target]
  repeat
    match todo with
    | [] => break
    | n :: ns =>
      todo := ns
      if !seen.contains n then
        seen := seen.insert n
        let some info := env.find? n | throw <| IO.userError s!"Unresolved constant {n}"
        if info.isUnsafe || info.isPartial then
          throw <| IO.userError s!"Non-logical dependency {n}"
        if let .axiomInfo _ := info then
          axioms := axioms.insert n
        for dep in info.getUsedConstantsAsSet do
          if !seen.contains dep then todo := dep :: todo
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for a in axioms do
    unless allowed.contains a do
      throw <| IO.userError s!"Unexpected axiom {a}"
  IO.println s!"Target {target}"
  IO.println s!"Transitive declaration count {seen.toList.length}"
  IO.println s!"Axioms {axioms.toList}"
  let mut closure : HashMap Name ConstantInfo := {}
  for n in seen do
    let some c := env.find? n | throw <| IO.userError s!"Unresolved dependency {n}"
    closure := closure.insert n c
  let fresh ← mkEmptyEnvironment 0
  let rebuilt ← fresh.replay closure
  unless rebuilt.contains target do throw <| IO.userError "Dependency replay failed"
  IO.println "Kernel replay from the empty environment succeeded"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (path, target) ← match args with
    | [] | ["Bermond"] =>
      pure (".lake/build/lib/Bermond.olean", `Bermond.hamiltonDecomposition_boxProd)
    | ["Orders"] => pure (".lake/build/lib/Orders.olean", `Orders.product)
    | ["SmallRank"] => pure (".lake/build/lib/SmallRank.olean", `SmallRank.rankFour)
    | _ => throw <| IO.userError "Usage: lake env lean --run Replay.lean [Bermond|Orders|SmallRank]"
  let (mod, _) ← readModuleData path
  let base ← importModules mod.imports {} 0
  if base.contains target then throw <| IO.userError "Target already in the base environment"
  let mut decls : HashMap Name ConstantInfo := {}
  for c in mod.constants do
    -- Lean also writes compiler specializations marked unsafe or
    -- partial. The kernel replay API excludes these. No such entry
    -- is allowed in the checked target's dependency closure.
    if c.isUnsafe || c.isPartial then continue
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"Local axiom {c.name}"
    decls := decls.insert c.name c
  let checked ← base.replay decls
  unless checked.contains target do throw <| IO.userError "Target was not replayed"
  IO.println s!"Kernel replay completed for {decls.toList.length} logical declarations"
  audit checked target


