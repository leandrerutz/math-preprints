/- The input target and all its loaded dependencies are taken directly from
   the compiled module. The new environment starts empty. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let moduleName := (args.headD "Bermond").toName
  let tgt := ((args.drop 1).headD "Bermond.hamiltonDecomposition_boxProd").toName
  Lean.withImportModules #[{module := moduleName}] {} 0 fun env => do
    let some (.thmInfo before) := env.find? tgt
      | throw <| IO.userError s!"No input theorem {tgt}"
    let initial := (← mkEmptyEnvironment 0).setMainModule moduleName
    if initial.contains tgt then throw <| IO.userError "Unexpected target in empty environment"
    let ctx := { newConstants := env.constants.map₁, verbose := true, compare := false : Context }
    let fresh ← replay ctx initial (some tgt)
    let some (.thmInfo result) := fresh.find? tgt
      | throw <| IO.userError s!"No checked theorem {tgt}"
    unless before.type == result.type && before.value == result.value do
      throw <| IO.userError "The target changed during replay"
    let cs := fresh.constants.toList
    let ax := cs.filterMap (fun (_, c) => if let .axiomInfo v := c then some v.name else none)
    let ok := [`Quot.sound, `propext, `Classical.choice]
    unless (ax.length == 3 && ax.all (fun a => ok.contains a)) do
      throw <| IO.userError s!"Unrecognized axioms {ax}"
    IO.println s!"Checked {tgt} in an initially empty environment"
    IO.println s!"Resulting constants: {cs.length}"
    IO.println s!"Axioms: {ax}"
    -- Negative controls. Both declarations are constructed in memory
    -- for these tests only. Neither is written to a module or added to
    -- any environment used for the successful replay.
    let wrongBody := { result with name := `Review.wrongBody, all := [`Review.wrongBody], value := mkConst ``True.intro }
    let wrongClaim := { result with name := `Review.wrongClaim, all := [`Review.wrongClaim], type := mkConst ``True }
    for bad in [wrongBody,wrongClaim] do
      let d := Declaration.thmDecl bad
      match fresh.addDecl' d true with
      | .error (.declTypeMismatch ..) =>
        IO.println s!"Lean4Lean rejected {bad.name} with a type mismatch"
      | _ => throw <| IO.userError s!"unexpected Lean4Lean control result for {bad.name}"
      match fresh.addDecl d with
      | .error (.declTypeMismatch ..) =>
        IO.println s!"Lean kernel rejected {bad.name} with a type mismatch"
      | _ => throw <| IO.userError s!"unexpected kernel control result for {bad.name}"

