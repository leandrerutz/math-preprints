/-
Hamilton decompositions of Cartesian products
Lean 4.37.1 and mathlib 4.37.1

Main theorem    Bermond.hamiltonDecomposition_boxProd
Specification   Bermond.HamiltonDecomposition
Product         SimpleGraph.boxProd

Read the final two sections first to see the graph-level statement.
Every construction is internal to Lean. No graph search, files or
external certificates are used in this proof.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Abel

public import Mathlib.Combinatorics.SimpleGraph.Paths

@[expose] public section

/- 01. Finite chains at a pivot -/
section Chapter01
/-
  The finite incidence argument for the opening lemma. A half is a path
  segment at the pivot, indexed separately on either side of a path. Edges
  at this fixed vertex are identified by their other end when ordinary.
  Protected copies are never identified with ordinary copies. All ambient
  sets and all choices are arbitrary subject to the displayed hypotheses.
-/
set_option autoImplicit false
namespace Opening

variable {V H : Type}

def InjOn (p : H → Prop) (f : H → V) : Prop :=
  ∀ ⦃i j⦄, p i → p j → f i = f j → i = j

def Distinct : List V → Prop
  | [] => True
  | a :: l => a ∉ l ∧ Distinct l

theorem remove_one {x : V} {l : List V} (hx : x ∈ l) :
    ∃ r : List V, r.length + 1 = l.length ∧
       ∀ y, y ∈ l → y ≠ x → y ∈ r := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with ha | hl
    · refine ⟨l, rfl, ?_⟩
      intro y hy hn
      rcases List.mem_cons.mp hy with h | h
      · exact False.elim (hn (h.trans ha.symm))
      · exact h
    · obtain ⟨r,len,sub⟩ := ih hl
      refine ⟨a :: r, congrArg Nat.succ len, ?_⟩
      intro y hy hn
      rcases List.mem_cons.mp hy with h | h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons.mpr (.inr (sub y h hn))

/-- Drop forbidden entries. The forbidden list may overcount. -/
theorem screen (l : List V) (hd : Distinct l) (bad : List V) :
    ∃ r : List V, Distinct r ∧ l.length ≤ r.length + bad.length ∧
      ∀ x, x ∈ r → x ∈ l ∧ x ∉ bad := by
  induction l generalizing bad with
  | nil => exact ⟨[], trivial, Nat.zero_le _, fun x hx => by cases hx⟩
  | cons a l ih =>
    change a ∉ l ∧ Distinct l at hd
    by_cases h : a ∈ bad
    · obtain ⟨b,hb,sub⟩ := remove_one h
      obtain ⟨r,dr,len,mem⟩ := ih hd.2 b
      refine ⟨r, dr, ?_, ?_⟩
      · rw [List.length_cons]; omega
      · intro x hx
        obtain ⟨hl,hn⟩ := mem x hx
        refine ⟨List.mem_cons.mpr (.inr hl), fun hin => hn (sub x hin ?_)⟩
        intro he
        exact hd.1 (he ▸ hl)
    · obtain ⟨r,dr,len,mem⟩ := ih hd.2 bad
      refine ⟨a :: r, ⟨fun ha => hd.1 (mem a ha).1,dr⟩, ?_, ?_⟩
      · rw [List.length_cons,List.length_cons]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with ha | hr
        · exact ⟨List.mem_cons.mpr (.inl ha),ha.symm ▸ h⟩
        · exact ⟨List.mem_cons.mpr (.inr (mem x hr).1),(mem x hr).2⟩

/-- Conditions after excluding protected starts. The map 'far' lists
    endpoints. 'near' lists neighbours of the pivot. Only movable halves
    require their near vertices to be distinct. -/
structure Data (V H : Type) where
  c : V
  far : H → V
  near : H → V
  move : H → Prop
  farUnique : ∀ ⦃i j⦄, far i = far j → i = j
  nearUnique : InjOn move near
  farOff : ∀ i, far i ≠ c
  nearOff : ∀ i, near i ≠ c
  finite : ∃ l : List V, ∀ x, x ∈ l

namespace Data
variable (d : Data V H)

def Source (s : V) := s ≠ d.c ∧ ∀ i, d.move i → d.near i ≠ s
def Free (x : V) := ∀ i, d.far i ≠ x
def Edge (x y : V) := ∃ i, d.move i ∧ d.far i = x ∧ d.near i = y
def Sink (x : V) := ¬ ∃ y, d.Edge x y

inductive Walk (s : V) : V → Nat → Prop
  | origin : Walk s s 0
  | next {x y : V} {k : Nat} : Walk s x k → d.Edge x y → Walk s y (k+1)

def Reaches (s x : V) := ∃ k, d.Walk s x k
def Terminal (s t : V) := d.Reaches s t ∧ d.Sink t

theorem det {x y z : V} (a : d.Edge x y) (b : d.Edge x z) : y = z := by
  obtain ⟨i,_,fi,ni⟩ := a
  obtain ⟨j,_,fj,nj⟩ := b
  have he := d.farUnique (fi.trans fj.symm)
  subst j
  exact ni.symm.trans nj

theorem back {x y z : V} (a : d.Edge y x) (b : d.Edge z x) : y = z := by
  obtain ⟨i,mi,fi,ni⟩ := a
  obtain ⟨j,mj,fj,nj⟩ := b
  have he := d.nearUnique mi mj (ni.trans nj.symm)
  subst j
  exact fi.symm.trans fj

theorem noPred {s x : V} (hs : d.Source s) (h : d.Edge x s) : False := by
  obtain ⟨i,mi,_,ni⟩ := h
  exact hs.2 i mi ni

/-- No vertex can recur, even across two different starting chains. -/
theorem cancel {s r x : V} {k m : Nat} (hs : d.Source s) (hr : d.Source r)
    (a : d.Walk s x k) (b : d.Walk r x m) : s = r ∧ k = m := by
  induction a generalizing m with
  | origin =>
    cases b with
    | origin => exact ⟨rfl,rfl⟩
    | next _ e => exact False.elim (d.noPred hs e)
  | @next x y k _ e ih =>
    cases b with
    | origin => exact False.elim (d.noPred hr e)
    | @next z _ l q f =>
      have h := d.back e f
      subst z
      obtain ⟨same,levels⟩ := ih q
      exact ⟨same,congrArg Nat.succ levels⟩

theorem single {s x y : V} {k : Nat} (a : d.Walk s x k) (b : d.Walk s y k) :
    x = y := by
  induction a generalizing y with
  | origin => cases b; rfl
  | @next x _ _ _ e ih =>
    cases b with
    | @next z _ _ q f =>
      have h := ih q
      subst z
      exact d.det e f

theorem sinkLast {s x y : V} {k m : Nat} (a : d.Walk s x k) (b : d.Walk s y m)
    (endX : d.Sink x) (le : k ≤ m) : x = y := by
  induction b with
  | origin =>
    have e : k = 0 := by omega
    subst k
    exact d.single a .origin
  | @next z y m p e ih =>
    by_cases h : k ≤ m
    · have eq := ih h
      subst z
      exact False.elim (endX ⟨y,e⟩)
    · have eq : k = m + 1 := by omega
      subst k
      exact d.single a (.next p e)

theorem oneSink {s x y : V} (a : d.Terminal s x) (b : d.Terminal s y) :
    x = y := by
  obtain ⟨⟨k,p⟩,ex⟩ := a
  obtain ⟨⟨m,q⟩,ey⟩ := b
  by_cases le : k ≤ m
  · exact d.sinkLast p q ex le
  · exact (d.sinkLast q p ey (by omega)).symm

/-- Existence by deleting the current vertex from a finite cover of all
    possible future levels. No termination hypothesis is used. -/
theorem terminates {s : V} (hs : d.Source s) : ∃ t, d.Terminal s t := by
  have aux : ∀ b : Nat, ∀ l : List V, l.length ≤ b → ∀ {x k}, d.Walk s x k →
      (∀ y m, d.Walk s y m → k ≤ m → y ∈ l) → ∃ t, d.Terminal s t := by
    intro b
    induction b with
    | zero =>
      intro l len x k p sub
      obtain ⟨r,hr,_⟩ := remove_one (sub x k p (Nat.le_refl k))
      omega
    | succ b ih =>
      intro l len x k p sub
      by_cases cont : ∃ y, d.Edge x y
      · obtain ⟨r,hr,keep⟩ := remove_one (sub x k p (Nat.le_refl k))
        obtain ⟨y,e⟩ := cont
        refine ih r (by omega) (.next p e) ?_
        intro z m q hm
        refine keep z (sub z m q (by omega)) ?_
        intro he
        subst z
        have h := (d.cancel hs hs p q).2
        omega
      · exact ⟨x, ⟨k,p⟩,cont⟩
  obtain ⟨l,all⟩ := d.finite
  exact aux l.length l (Nat.le_refl _) .origin (fun y _ _ _ => all y)

theorem avoidsPivot {s t : V} (hs : d.Source s) (p : d.Reaches s t) : t ≠ d.c := by
  obtain ⟨k,w⟩ := p
  cases w with
  | origin => exact hs.1
  | next _ e =>
    obtain ⟨i,_,_,ni⟩ := e
    exact ni ▸ d.nearOff i

theorem stuck {s t : V} (term : d.Terminal s t)
    (out : ∀ i, ¬ d.move i → d.far i ≠ t) : d.Free t := by
  intro i eq
  by_cases m : d.move i
  · exact term.2 ⟨d.near i,i,m,eq,rfl⟩
  · exact out i m eq

/-- Only the halves on the selected chain will be reversed. -/
def Flip (s : V) (i : H) := d.move i ∧ d.Reaches s (d.far i)

theorem incoming {s x : V} :
    d.Reaches s x ↔ x = s ∨ ∃ i, d.Flip s i ∧ d.near i = x := by
  constructor
  · rintro ⟨k,w⟩
    cases w with
    | origin => exact .inl rfl
    | @next z _ l q e =>
      obtain ⟨i,mi,fi,ni⟩ := e
      exact .inr ⟨i,⟨mi,⟨l,fi.symm ▸ q⟩⟩,ni⟩
  · rintro (eq | ⟨i,⟨m,⟨k,w⟩⟩,ni⟩)
    · subst x
      exact ⟨0,.origin⟩
    · exact ⟨k+1,.next w ⟨i,m,rfl,ni⟩⟩

theorem outgoing {s t x : V} (term : d.Terminal s t) :
    d.Reaches s x ↔ x = t ∨ ∃ i, d.Flip s i ∧ d.far i = x := by
  constructor
  · intro p
    by_cases out : ∃ y, d.Edge x y
    · obtain ⟨y,i,m,fi,_⟩ := out
      exact .inr ⟨i,⟨m,fi.symm ▸ p⟩,fi⟩
    · exact .inl (d.oneSink ⟨p,out⟩ term)
  · rintro (eq | ⟨i,⟨_,p⟩,fi⟩)
    · exact eq.symm ▸ term.1
    · exact fi ▸ p

end Data

open Classical in
noncomputable def alter (flip : H → Prop) (f g : H → V) (i : H) : V :=
  if flip i then g i else f i

def Hits (p : H → Prop) (f : H → V) (x : V) : Prop := ∃ i, p i ∧ f i = x

open Classical in
/-- Replacing the specified entries gives the same distinct set after
    trading one distinguished member. The unmodified indices may have
    arbitrary values subject only to the initial injection and exclusions. -/
theorem trade {p flip : H → Prop} {f g : H → V} {a b : V}
    (sub : ∀ i, flip i → p i)
    (fi : InjOn p f) (gi : InjOn flip g)
    (fresh : ∀ i, p i → f i ≠ a) (miss : ∀ i, flip i → g i ≠ b)
    (bal : ∀ x, (x = a ∨ Hits flip f x) ↔ (x = b ∨ Hits flip g x)) :
    InjOn p (alter flip f g) ∧ (∀ i, p i → alter flip f g i ≠ b) ∧
      ∀ x, (x = a ∨ Hits p f x) ↔ (x = b ∨ Hits p (alter flip f g) x) := by
  have separate : ∀ i, p i → ¬ flip i → ¬ (f i = b ∨ Hits flip g (f i)) := by
    intro i pi no h
    rcases (bal (f i)).mpr h with eq | ⟨j,hj,e⟩
    · exact fresh i pi eq
    · have hji := fi (sub j hj) pi e
      exact no (hji ▸ hj)
  refine ⟨?_,?_,?_⟩
  · intro i j pi pj eq
    by_cases hi : flip i <;> by_cases hj : flip j <;> simp only [alter,hi,hj,ite_true,ite_false] at eq
    · exact gi hi hj eq
    · exact False.elim (separate j pj hj (.inr ⟨i,hi,eq⟩))
    · exact False.elim (separate i pi hi (.inr ⟨j,hj,eq.symm⟩))
    · exact fi pi pj eq
  · intro i pi
    by_cases hi : flip i
    · simp only [alter,hi,ite_true]; exact miss i hi
    · simp only [alter,hi,ite_false]; exact fun e => separate i pi hi (.inl e)
  · intro x
    have left : (x = a ∨ Hits flip f x) → (x = a ∨ Hits p f x) := by
      rintro (h|⟨i,hi,e⟩)
      · exact .inl h
      · exact .inr ⟨i,sub i hi,e⟩
    have right : (x = b ∨ Hits flip g x) → (x = b ∨ Hits p (alter flip f g) x) := by
      rintro (h|⟨i,hi,e⟩)
      · exact .inl h
      · exact .inr ⟨i,sub i hi,by simp only [alter,hi,ite_true,e]⟩
    constructor
    · rintro (e|⟨i,pi,e⟩)
      · exact right ((bal x).mp (.inl e))
      · by_cases hi : flip i
        · exact right ((bal x).mp (.inr ⟨i,hi,e⟩))
        · exact .inr ⟨i,pi,by simp only [alter,hi,ite_false,e]⟩
    · rintro (e|⟨i,pi,e⟩)
      · exact left ((bal x).mpr (.inl e))
      · by_cases hi : flip i
        · simp only [alter,hi,ite_true] at e
          exact left ((bal x).mpr (.inr ⟨i,hi,e⟩))
        · simp only [alter,hi,ite_false] at e
          exact .inr ⟨i,pi,e⟩

namespace Data
variable (d : Data V H)

/-- The two reassignments of incidences at the pivot. -/
noncomputable def afterFar (s : V) := alter (d.Flip s) d.far d.near
noncomputable def afterNear (s : V) := alter (d.Flip s) d.near d.far

/-- All conclusions about incidences needed by a successful opening.
    The new path contributes c,s as ends, and the matching receives c,t.
    'Hits' counts support. Injectivity and the exclusions upgrade equality
    of supports to equality with multiplicities. -/
structure Success (s t : V) : Prop where
  start : d.Source s
  last : d.Terminal s t
  newFree : d.Free t
  different : t ≠ d.c
  onlyMovable : ∀ i, d.Flip s i → d.move i
  unchanged : ∀ i, ¬ d.move i →
    d.afterNear s i = d.near i ∧ d.afterFar s i = d.far i
  farDistinct : InjOn (fun _ => True) (d.afterFar s)
  noOldAtStart : ∀ i, d.afterFar s i ≠ s
  noOldAtPivot : ∀ i, d.afterFar s i ≠ d.c
  endpoints : ∀ x, (x = t ∨ Hits (fun _ => True) d.far x) ↔
                    (x = s ∨ Hits (fun _ => True) (d.afterFar s) x)
  nearDistinct : InjOn d.move (d.afterNear s)
  noOldAtLast : ∀ i, d.move i → d.afterNear s i ≠ t
  incidentEdges : ∀ x, (x = s ∨ Hits d.move d.near x) ↔
                       (x = t ∨ Hits d.move (d.afterNear s) x)

open Classical in
theorem switch {s t : V} (hs : d.Source s) (term : d.Terminal s t)
    (ht : d.Free t) : d.Success s t := by
  have bal : ∀ x, (x = s ∨ Hits (d.Flip s) d.near x) ↔
      (x = t ∨ Hits (d.Flip s) d.far x) :=
    fun _ => d.incoming.symm.trans (d.outgoing term)
  have fInj : InjOn (fun _ => True) d.far := fun _ _ _ _ h => d.farUnique h
  have sub : ∀ i, d.Flip s i → d.move i := fun _ h => h.1
  obtain ⟨de,ex,rng⟩ := trade (p := fun _ : H => True) (fun _ _ => trivial)
    fInj (fun _ _ a b => d.nearUnique a.1 b.1) (fun i _ => ht i)
    (fun i a => hs.2 i a.1) (fun x => (bal x).symm)
  obtain ⟨dn,en,rn⟩ := trade sub d.nearUnique (fun _ _ _ _ h => d.farUnique h)
    hs.2 (fun i _ => ht i) bal
  refine ⟨hs,term,ht,d.avoidsPivot hs term.1,sub,?_,de,
          fun i => ex i trivial,?_,rng,dn,en,rn⟩
  · intro i h
    have nf : ¬ d.Flip s i := fun hi => h hi.1
    simp only [afterFar,afterNear,alter,nf,ite_false,and_self]
  · intro i
    by_cases h : d.Flip s i
    · simp only [afterFar,alter,h,ite_true]; exact d.nearOff i
    · simp only [afterFar,alter,h,ite_false]; exact d.farOff i

/-- With no protected incidence on an old half, every available start
    works. This is used when the main opening has to be prescribed. -/
theorem prescribed {s : V} (hs : d.Source s) (h : ∀ i, d.move i) :
    ∃ t, d.Success s t := by
  obtain ⟨t,tm⟩ := d.terminates hs
  exact ⟨t,d.switch hs tm (d.stuck tm (fun i n => False.elim (n (h i))))⟩

/-- Pack the terminal vertices before discarding the blocked ones. -/
theorem terminalList (l : List V) (nd : Distinct l)
    (src : ∀ s, s ∈ l → d.Source s) :
    ∃ r : List V, Distinct r ∧ r.length = l.length ∧
      ∀ t, t ∈ r → ∃ s, s ∈ l ∧ d.Terminal s t := by
  induction l with
  | nil => exact ⟨[],trivial,rfl,fun _ h => by cases h⟩
  | cons a l ih =>
    change a ∉ l ∧ Distinct l at nd
    have sa := src a (List.mem_cons_self)
    have rest : ∀ s, s ∈ l → d.Source s :=
      fun s hs => src s (List.mem_cons.mpr (.inr hs))
    obtain ⟨r,dr,len,tr⟩ := ih nd.2 rest
    obtain ⟨t,term⟩ := d.terminates sa
    have off : t ∉ r := by
      intro h
      obtain ⟨s,hs,⟨⟨k,w⟩,_⟩⟩ := tr t h
      obtain ⟨m,v⟩ := term.1
      have same := (d.cancel sa (rest s hs) v w).1
      exact nd.1 (same.symm ▸ hs)
    refine ⟨t :: r,⟨off,dr⟩,congrArg Nat.succ len,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with he | hr
    · exact ⟨a,List.mem_cons_self,he.symm ▸ term⟩
    · obtain ⟨s,hs,ok⟩ := tr x hr
      exact ⟨s,List.mem_cons.mpr (.inr hs),ok⟩

/-- With q eligible cycles and at most p protected incidences, at least
    2q-p different free partners remain. The input list consists of the
    unprotected starts, with 'lost' accounting for the deleted starts.
    Blocked ends list the old halves with an immovable incidence. -/
theorem pivotCount {q p lost : Nat} (starts blocked : List V)
    (nd : Distinct starts) (src : ∀ s, s ∈ starts → d.Source s)
    (enough : 2*q ≤ starts.length + lost)
    (cover : ∀ i, ¬ d.move i → d.far i ∈ blocked)
    (budget : lost + blocked.length ≤ p) :
    ∃ r : List V, Distinct r ∧ 2*q - p ≤ r.length ∧
      ∀ t, t ∈ r → ∃ s, s ∈ starts ∧ d.Success s t := by
  obtain ⟨l,dl,len,tr⟩ := d.terminalList starts nd src
  obtain ⟨r,dr,bound,pass⟩ := screen l dl blocked
  refine ⟨r,dr,by omega,?_⟩
  intro t ht
  obtain ⟨hl,ok⟩ := pass t ht
  obtain ⟨s,hs,tm⟩ := tr t hl
  have free := d.stuck tm (fun i h e => ok (e ▸ cover i h))
  exact ⟨s,hs,d.switch (src s hs) tm free⟩

/-- A forbidden list shorter than the guaranteed number of partners
    cannot prevent an opening. It may contain repeated entries. -/
theorem avoid {q p lost : Nat} (starts blocked forbidden : List V)
    (nd : Distinct starts) (src : ∀ s, s ∈ starts → d.Source s)
    (enough : 2*q ≤ starts.length + lost)
    (cover : ∀ i, ¬ d.move i → d.far i ∈ blocked)
    (budget : lost + blocked.length ≤ p)
    (room : forbidden.length + p < 2*q) :
    ∃ s t, s ∈ starts ∧ d.Success s t ∧ t ∉ forbidden := by
  obtain ⟨r,dr,bnd,f⟩ := d.pivotCount starts blocked nd src enough cover budget
  obtain ⟨l,_,le,g⟩ := screen r dr forbidden
  cases l with
  | nil => simp only [List.length_nil] at le; omega
  | cons x l =>
    obtain ⟨hr,ok⟩ := g x (List.mem_cons_self)
    obtain ⟨s,hs,h⟩ := f x hr
    exact ⟨s,x,hs,h,ok⟩

end Data

/- The list operation. Vertex weights of a list count occurrences.
   For a symmetric weight w, charge records every consecutive pair in
   an undirected path, with multiplicity. -/
namespace Orders

def mass (f : V → Nat) : List V → Nat
 | [] => 0
 | x :: r => f x + mass f r

def charge (w : V → V → Nat) : List V → Nat
 | [] => 0
 | [_] => 0
 | x :: y :: r => w x y + charge w (y :: r)

theorem massAppend (f : V → Nat) (l r : List V) :
    mass f (l ++ r) = mass f l + mass f r := by
  induction l with
  | nil => simp [mass]
  | cons x xs ih =>
    change f x + mass f (xs ++ r) = (f x + mass f xs) + mass f r
    rw [ih,Nat.add_assoc]

theorem massReverse (f : V → Nat) (l : List V) :
    mass f l.reverse = mass f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,massAppend,ih]
    simp only [mass,Nat.add_zero,Nat.add_comm]

def Starts (l : List V) (x : V) := ∃ r, l = x :: r
def Ends (l : List V) (x : V) := Starts l.reverse x

theorem endsIff {l : List V} {x : V} :
    Ends l x ↔ ∃ r, l = r ++ [x] := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨r.reverse,?_⟩
    have e := congrArg List.reverse h
    rw [List.reverse_reverse,List.reverse_cons] at e
    exact e
  · rintro ⟨r,h⟩
    refine ⟨r.reverse,?_⟩
    rw [h,List.reverse_append]
    rfl

theorem chargeJoin (w : V → V → Nat) {l r : List V} {x y : V}
    (a : Ends l x) (b : Starts r y) :
    charge w (l ++ r) = charge w l + w x y + charge w r := by
  obtain ⟨s,hs⟩ := endsIff.mp a
  obtain ⟨t,ht⟩ := b
  subst l
  subst r
  clear a
  induction s with
  | nil => simp [charge]
  | cons z s ih =>
    cases s with
    | nil =>
      simp only [List.cons_append,List.nil_append,charge]; omega
    | cons u us =>
      change w z u + charge w (((u :: us) ++ [x]) ++ y :: t) =
        w z u + charge w ((u :: us) ++ [x]) + w x y + charge w (y :: t)
      rw [ih]
      omega

theorem chargeReverse {w : V → V → Nat} (symm : ∀ x y, w x y = w y x) (l : List V) :
    charge w l.reverse = charge w l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b r =>
      have endB : Ends (b :: r).reverse b := by
        unfold Ends; rw [List.reverse_reverse]; exact ⟨r,rfl⟩
      have startA : Starts [a] a := ⟨[],rfl⟩
      rw [List.reverse_cons,chargeJoin w endB startA,ih,symm b a]
      simp only [charge]; omega

/-- Each list here runs from the outer endpoint to the neighbour of c. -/
def join (c : V) (l r : List V) : List V := l ++ c :: r.reverse

theorem endsJoin {c x y : V} {l r : List V} (a : Starts l x) (b : Starts r y) :
    Starts (join c l r) x ∧ Ends (join c l r) y := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  subst l
  subst r
  constructor
  · exact ⟨u ++ c :: (y :: v).reverse,rfl⟩
  · unfold Ends join
    rw [List.reverse_append,List.reverse_cons,List.reverse_reverse]
    exact ⟨v ++ [c] ++ (x :: u).reverse,rfl⟩

theorem chargeJoinAt {c x y : V} {l r : List V} (a : Ends l x) (b : Ends r y)
    {w : V → V → Nat} (symm : ∀ x y, w x y = w y x) :
    charge w (join c l r) = charge w l + charge w r + w c x + w c y := by
  have t : Starts (c :: r.reverse) c := ⟨r.reverse,rfl⟩
  unfold join
  rw [chargeJoin w a t,symm x c]
  have h : charge w (c :: r.reverse) = w c y + charge w r := by
    obtain ⟨u,e⟩ := b
    rw [← chargeReverse symm r,e,charge]
  rw [h]
  omega

end Orders

namespace Data
open Orders
variable (d : Data V H)

open Classical in
noncomputable def piece (pieces : H → List V) (s : V) (i : H) :=
  if d.Flip s i then (pieces i).reverse else pieces i

variable {pieces : H → List V}

open Classical in
theorem pieceEnds (first : ∀ i, Starts (pieces i) (d.far i))
    (last : ∀ i, Ends (pieces i) (d.near i)) (s : V) (i : H) :
    Starts (d.piece pieces s i) (d.afterFar s i) ∧
    Ends (d.piece pieces s i) (d.afterNear s i) := by
  by_cases h : d.Flip s i
  · simp only [piece,h,ite_true,afterFar,afterNear,alter,Ends,List.reverse_reverse]
    exact ⟨last i,first i⟩
  · simp only [piece,h,ite_false,afterFar,afterNear,alter]
    exact ⟨first i,last i⟩

open Classical in
theorem pieceMass (pieces : H → List V) (s : V) (i : H) (f : V → Nat) :
    mass f (d.piece pieces s i) = mass f (pieces i) := by
  by_cases h : d.Flip s i <;> simp only [piece,h,ite_true,ite_false,massReverse]

open Classical in
theorem pieceCharge (pieces : H → List V) (s : V) (i : H)
    {w : V → V → Nat} (symm : ∀ x y, w x y = w y x) :
    charge w (d.piece pieces s i) = charge w (pieces i) := by
  by_cases h : d.Flip s i <;> simp only [piece,h,ite_true,ite_false,chargeReverse symm]

/-- Every old path keeps all vertex multiplicities. Away from the pivot,
    even edge multiplicities are unchanged. This allows both halves to flip. -/
theorem pathChange (first : ∀ i, Starts (pieces i) (d.far i))
    (last : ∀ i, Ends (pieces i) (d.near i)) (s : V) (i j : H) :
    let a := join d.c (pieces i) (pieces j)
    let b := join d.c (d.piece pieces s i) (d.piece pieces s j)
    (Starts b (d.afterFar s i) ∧ Ends b (d.afterFar s j)) ∧
    (∀ f, mass f a = mass f b) ∧
    (∀ w : V → V → Nat, (∀ x y, w x y = w y x) →
       charge w a + w d.c (d.afterNear s i) + w d.c (d.afterNear s j) =
       charge w b + w d.c (d.near i) + w d.c (d.near j)) := by
  have hi := d.pieceEnds first last s i
  have hj := d.pieceEnds first last s j
  refine ⟨endsJoin hi.1 hj.1,?_,?_⟩
  · intro f
    simp only [join,massAppend,mass,massReverse,pieceMass]
  · intro w symm
    rw [chargeJoinAt (last i) (last j) symm,chargeJoinAt hi.2 hj.2 symm,
        d.pieceCharge pieces s i symm,d.pieceCharge pieces s j symm]
    omega

end Data
end Opening
end Chapter01

/- 02. Binary chains and colored selections -/
section Chapter02
/- Binary chains and colored independent sets.
   Tested with Lean and mathlib v4.8.0. -/
set_option autoImplicit false
namespace Cells
open Finset
open scoped Classical
noncomputable section

inductive Bit where
  | lo
  | hi
deriving DecidableEq

def Bit.plus : Bit → Bit → Bit
  | lo, x => x
  | hi, lo => hi
  | hi, hi => lo

instance : Zero Bit := ⟨Bit.lo⟩
instance : Add Bit := ⟨Bit.plus⟩
instance : AddCommMonoid Bit where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_zero a := by cases a <;> rfl
  zero_add a := by cases a <;> rfl
  nsmul := nsmulRec

@[simp] theorem cancelBit (x : Bit) : x + x = 0 := by cases x <;> rfl
@[simp] theorem high : Bit.hi ≠ 0 := by intro h; cases h

variable {V A I : Type}

theorem swapCancel (t : Finset I) (f : I → I → Bit)
    (sym : ∀ x y, f x y = f y x) (diag : ∀ x, f x x = 0) :
    (∑ x ∈ t, ∑ y ∈ t, f x y) = 0 := by
  let F : I × I → Bit := fun p => f p.1 p.2
  have res : ∑ p ∈ t ×ˢ t, F p = 0 := by
    refine sum_involution (fun p _ => Prod.swap p) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ _
      change f x y + f y x = 0
      rw [sym y x,cancelBit]
    · rintro ⟨x,y⟩ _ nz he
      have e : y = x := congrArg Prod.fst he
      subst y; exact nz (diag x)
    · rintro ⟨x,y⟩ h
      simpa only [mem_product,Prod.fst_swap,Prod.snd_swap,and_comm] using h
    · intros; rfl
  rw [sum_product] at res
  exact res

theorem distribute {ι : Type} (p : Prop) [Decidable p] (t : Finset ι) (f : ι → Bit) :
    (if p then ∑ x ∈ t, f x else 0) = ∑ x ∈ t, if p then f x else 0 := by
  by_cases h : p <;> simp [h]

theorem nonzeroTerm {t : Finset I} {f : I → Bit} (h : ∑ i ∈ t, f i ≠ 0) :
    ∃ i ∈ t, f i ≠ 0 := by
  by_contra hn
  exact h (sum_eq_zero (fun i hi => by
    by_contra n; exact hn ⟨i,hi,n⟩))

abbrev Chain (V : Type) := Finset V → Bit

def total (t : Finset I) (f : I → Chain V) : Chain V :=
  fun s => ∑ i ∈ t, f i s

def link (x : V) (z : Chain V) : Chain V :=
  fun s => if x ∈ s then 0 else z (insert x s)

def cone (x : V) (z : Chain V) : Chain V :=
  fun s => if x ∈ s then z (s.erase x) else 0

def over (t : Finset V) (z : Chain V) : Chain V :=
  total t (fun x => link x z)

variable [Fintype V]
def bd (z : Chain V) : Chain V := over univ z

omit [Fintype V] in
@[simp] theorem link_zero (x : V) : link x (0 : Chain V) = 0 := by
  funext s; simp [link]

omit [Fintype V] in
theorem link_total (x : V) (t : Finset I) (f : I → Chain V) :
    link x (total t f) = total t (fun i => link x (f i)) := by
  funext s
  by_cases h : x ∈ s <;> simp [link,total,h]

omit [Fintype V] in
theorem over_total (a : Finset V) (t : Finset I) (f : I → Chain V) :
    over a (total t f) = total t (fun i => over a (f i)) := by
  funext s
  simp only [over,link_total,total]
  exact sum_comm

omit [Fintype V] in
theorem link_swap (x y : V) (z : Chain V) : link x (link y z) = link y (link x z) := by
  funext s
  by_cases eq : x = y
  · subst y; rfl
  have sw : insert x (insert y s) = insert y (insert x s) := by
    ext a; simp only [mem_insert]; exact or_left_comm
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
    simp [link,hx,hy,eq,Ne.symm eq,sw]

omit [Fintype V] in
@[simp] theorem link_twice (x : V) (z : Chain V) : link x (link x z) = 0 := by
  funext s; simp [link]

omit [Fintype V] in
theorem link_over (x : V) (t : Finset V) (z : Chain V) :
    link x (over t z) = over t (link x z) := by
  unfold over; rw [link_total]; simp only [link_swap x]

omit [Fintype V] in
theorem over_swap (a b : Finset V) (z : Chain V) :
    over a (over b z) = over b (over a z) := by
  change over a (total b _) = total b _
  rw [over_total]; simp only [link_over]

omit [Fintype V] in
@[simp] theorem over_zero (a : Finset V) : over a (0 : Chain V) = 0 := by
  funext s; simp [over,total]

omit [Fintype V] in
@[simp] theorem over_twice (t : Finset V) (z : Chain V) :
    over t (over t z) = 0 := by
  funext s
  simp only [over,link_total,total,Pi.zero_apply]
  apply swapCancel t (fun x y => link x (link y z) s)
  · intro x y; rw [link_swap]
  · intro x; simp

@[simp] theorem bd_twice (z : Chain V) : bd (bd z) = 0 := over_twice _ _

theorem bd_add (z y : Chain V) : bd (z + y) = bd z + bd y := by
  funext s
  change (∑ x : V, link x (z+y) s) =
       (∑ x : V, link x z s) + (∑ x : V, link x y s)
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ s <;> simp [link,hx]

omit [Fintype V] in
theorem lk_cone_ne {x y : V} (ne : x ≠ y) (z : Chain V) :
    link x (cone y z) = cone y (link x z) := by
  funext s
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
    simp [link,cone,hx,hy,ne,Ne.symm ne,erase_insert_of_ne ne]

omit [Fintype V] in
theorem lk_cone_self (x : V) (z : Chain V) (s : Finset V) :
    link x (cone x z) s + cone x (link x z) s = z s := by
  by_cases hx : x ∈ s
  · simp [link,cone,hx,insert_erase hx]
  · simp [link,cone,hx,erase_insert hx]

theorem cone_id (x : V) (z : Chain V) :
    bd (cone x z) + cone x (bd z) = z := by
  funext s
  have aux : cone x (bd z) s = ∑ y : V, cone x (link y z) s := by
    by_cases h : x ∈ s <;> simp [bd,over,total,cone,h]
  rw [Pi.add_apply,aux]
  change ((∑ y : V, link y (cone x z) s) + _) = z s
  rw [← sum_add_distrib, sum_eq_single_of_mem x (mem_univ _)]
  · exact lk_cone_self x z s
  · intro y _ h; rw [lk_cone_ne h,cancelBit]

omit [Fintype V] in
theorem cone_ret {x : V} {z : Chain V} (away : ∀ t, z t ≠ 0 → x ∉ t) :
    link x (cone x z) = z := by
  funext s
  by_cases hx : x ∈ s
  · have h : z s = 0 := by by_contra hn; exact away s hn hx
    simp [link,hx,h]
  · simp [link,cone,hx,erase_insert hx]

/-- Conflict families. We keep the original vertex type even after
    removing cells, recording the surviving cells in U. -/
abbrev Rel (V : Type) := V → V → Prop

def Face (U : Finset V) (D : Rel V) (s : Finset V) : Prop :=
  s ⊆ U ∧ ∀ x ∈ s, ∀ y ∈ s, ¬ D x y

def Valid (U : Finset V) (D : Rel V) (j : ℕ) (z : Chain V) : Prop :=
  ∀ s, z s ≠ 0 → s.card = j ∧ Face U D s

def Fill (U : Finset V) (D : Rel V) (h : ℕ) : Prop :=
  ∀ j, j < h → ∀ z, Valid U D j z → bd z = 0 →
    ∃ c, Valid U D (j+1) c ∧ bd c = z

def Simple (D : Rel V) : Prop :=
  (∀ x, ¬ D x x) ∧ (∀ ⦃x y⦄, D x y → D y x)

theorem fill0 (U : Finset V) (D : Rel V) : Fill U D 0 := by
  intro j hj; omega

variable {U : Finset V} {D : Rel V} {z : Chain V} {j h : ℕ}

omit [Fintype V] in
theorem face_insert {s : Finset V} {x : V} (sim : Simple D)
    (hs : Face U D s) (hx : x ∈ U) (far : ∀ y ∈ s, ¬ D x y) :
    Face U D (insert x s) := by
  refine ⟨insert_subset hx hs.1,?_⟩
  intro a ha b hb
  rcases mem_insert.mp ha with rfl|a' <;> rcases mem_insert.mp hb with rfl|b'
  · exact sim.1 _
  · exact far _ b'
  · exact fun h => far _ a' (sim.2 h)
  · exact hs.2 _ a' _ b'

omit [Fintype V] in
theorem validCone {x : V} (sim : Simple D) (hz : Valid U D j z) (hx : x ∈ U)
    (far : ∀ s, z s ≠ 0 → ∀ y ∈ s, ¬ D x y) :
    Valid U D (j+1) (cone x z) := by
  intro s nz
  by_cases h : x ∈ s
  · have n : z (s.erase x) ≠ 0 := by simpa [cone,h] using nz
    obtain ⟨sz,fac⟩ := hz _ n
    refine ⟨?_,?_⟩
    · have hp := card_pos.mpr (show s.Nonempty from ⟨x,h⟩)
      rw [card_erase_of_mem h] at sz
      omega
    · have r := face_insert sim fac hx (far _ n)
      rw [insert_erase h] at r
      exact r
  · simp [cone,h] at nz

theorem isolated (sim : Simple D) {x : V} (hx : x ∈ U) (far : ∀ y ∈ U, ¬ D x y) :
    Fill U D h := by
  intro j _ z hz cycle
  refine ⟨cone x z,validCone sim hz hx (fun s ns y hy => far y ((hz s ns).2.1 hy)),?_⟩
  have id := cone_id x z
  have empty : cone x (0 : Chain V) = 0 := by funext s; simp [cone]
  rwa [cycle,empty,add_zero] at id

theorem validBd (hz : Valid U D (j+1) z) : Valid U D j (bd z) := by
  intro s nz
  obtain ⟨x,_,support⟩ := nonzeroTerm (t := univ) (f := fun x => link x z s) nz
  by_cases h : x ∈ s
  · simp [link,h] at support
  have n : z (insert x s) ≠ 0 := by simpa [link,h] using support
  obtain ⟨size,sub,ind⟩ := hz _ n
  rw [card_insert_of_notMem h] at size
  refine ⟨by omega,?_,?_⟩
  · exact Subset.trans (subset_insert _ _) sub
  · exact fun a ha b hb => ind a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)

/-- Deleting an edge and deleting the two closed neighbourhoods. -/
def drop (D : Rel V) (x y : V) : Rel V :=
  fun a b => D a b ∧ ¬ (a=x ∧ b=y) ∧ ¬ (a=y ∧ b=x)

def away (U : Finset V) (D : Rel V) (x y : V) : Finset V :=
  U.filter fun a => a ≠ x ∧ a ≠ y ∧ ¬ D x a ∧ ¬ D y a

omit [Fintype V] in
theorem drop_simple (sim : Simple D) (x y : V) : Simple (drop D x y) := by
  refine ⟨fun a h => sim.1 a h.1,?_⟩
  rintro a b ⟨e,h,k⟩
  exact ⟨sim.2 e,fun f => k ⟨f.2,f.1⟩,fun f => h ⟨f.2,f.1⟩⟩

omit [Fintype V] in
theorem validDrop (hz : Valid U D j z) (x y : V) : Valid U (drop D x y) j z := by
  intro s n
  obtain ⟨sz,sub,ind⟩ := hz s n
  exact ⟨sz,sub,fun a ha b hb k => ind a ha b hb k.1⟩

omit [Fintype V] in
theorem erase_pair {x y : V} {s : Finset V} (ne : x ≠ y) (hx : x ∈ s) (hy : y ∈ s)
    (n : z s ≠ 0) : link x (link y z) ((s.erase x).erase y) ≠ 0 := by
  have h : y ∈ s.erase x := mem_erase.mpr ⟨Ne.symm ne,hy⟩
  rw [link_swap x y]
  simp only [link,notMem_erase,ite_false,insert_erase h,insert_erase hx]
  exact n

omit [Fintype V] in
theorem pair_support {x y : V} {s : Finset V} (n : link x (link y z) s ≠ 0) :
    x ∉ s ∧ y ∉ insert x s ∧ z (insert y (insert x s)) ≠ 0 := by
  by_cases a : x ∈ s
  · simp [link,a] at n
  by_cases b : y ∈ insert x s
  · simp [link,b] at n
  exact ⟨a,b,by simpa only [link,a,b,ite_false] using n⟩

omit [Fintype V] in
theorem pair_valid {x y : V} (hz : Valid U (drop D x y) (j+1) z) :
    Valid (away U D x y) D (j-1) (link x (link y z)) := by
  intro s n
  obtain ⟨ax,ay,nz⟩ := pair_support n
  obtain ⟨sz,sub,ind⟩ := hz _ nz
  rw [card_insert_of_notMem ay,card_insert_of_notMem ax] at sz
  have su : s ⊆ insert y (insert x s) :=
    fun a ha => mem_insert_of_mem (mem_insert_of_mem ha)
  have ex : ∀ a ∈ s, a ≠ x := fun a ha h => ax (h ▸ ha)
  have ey : ∀ a ∈ s, a ≠ y := fun a ha h => ay (mem_insert_of_mem (h ▸ ha))
  have xIn : x ∈ insert y (insert x s) := mem_insert_of_mem (mem_insert_self _ _)
  have yIn : y ∈ insert y (insert x s) := mem_insert_self _ _
  refine ⟨by omega,?_,?_⟩
  · intro a ha
    refine mem_filter.mpr ⟨sub (su ha),ex a ha,ey a ha,?_,?_⟩
    · exact fun h => ind x xIn a (su ha)
        ⟨h,fun e => ey a ha e.2,fun e => ex a ha e.2⟩
    · exact fun h => ind y yIn a (su ha)
        ⟨h,fun e => ey a ha e.2,fun e => ex a ha e.2⟩
  · intro a ha b hb h
    exact ind a (su ha) b (su hb) ⟨h,fun e => ex a ha e.1,fun e => ey a ha e.1⟩

omit [Fintype V] in
theorem cones_valid {x y : V} (sim : Simple D) (hx : x ∈ U) (hy : y ∈ U)
    (hz : Valid (away U D x y) D j z) :
    Valid U (drop D x y) (j+1+1) (cone y (cone x z)) := by
  have base : Valid U (drop D x y) j z := by
    intro s n
    obtain ⟨sz,sub,ind⟩ := validDrop hz x y s n
    exact ⟨sz,fun _ ha => (mem_filter.mp (sub ha)).1,ind⟩
  have a := drop_simple sim x y
  have b : Valid U (drop D x y) (j+1) (cone x z) := by
    refine validCone a base hx ?_
    intro s n u hu h
    exact (mem_filter.mp ((hz s n).2.1 hu)).2.2.2.1 h.1
  refine validCone a b hy ?_
  intro s n u hu h
  have ne : u ≠ x := fun e => h.2.2 ⟨rfl,e⟩
  by_cases he : x ∈ s
  · have nz : z (s.erase x) ≠ 0 := by simpa [cone,he] using n
    exact (mem_filter.mp ((hz _ nz).2.1 (mem_erase.mpr ⟨ne,hu⟩))).2.2.2.2 h.1
  · simp [cone,he] at n

omit [Fintype V] in
theorem cones_ret {x y : V} (ne : x ≠ y) (hz : Valid (away U D x y) D j z) :
    link x (link y (cone y (cone x z))) = z := by
  have a : ∀ t, z t ≠ 0 → x ∉ t := fun t n hx =>
    (mem_filter.mp ((hz t n).2.1 hx)).2.1 rfl
  have b : ∀ t, cone x z t ≠ 0 → y ∉ t := by
    intro t n hy
    by_cases h : x ∈ t
    · have nz : z (t.erase x) ≠ 0 := by simpa [cone,h] using n
      exact (mem_filter.mp ((hz _ nz).2.1 (mem_erase.mpr ⟨Ne.symm ne,hy⟩))).2.2.1 rfl
    · simp [cone,h] at n
  rw [cone_ret b,cone_ret a]

omit [Fintype V] in
theorem link_add (x : V) (a b : Chain V) :
    link x (a+b) = link x a + link x b := by
  funext s
  by_cases h : x ∈ s <;> simp [link,h]

theorem delete_or_remove (sim : Simple D) {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (e : D x y) (del : Fill U (drop D x y) h)
    (rem : Fill (away U D x y) D (h-1)) : Fill U D h := by
  have ne : x ≠ y := by intro eq; subst y; exact sim.1 x e
  intro j hj z hz cyc
  obtain ⟨c,vc,bc⟩ := del j hj z (validDrop hz x y) cyc
  have none : link x (link y z) = 0 := by
    funext s
    by_contra hn
    obtain ⟨_,_,n⟩ := pair_support (show link x (link y z) s ≠ 0 from hn)
    exact (hz _ n).2.2 x (mem_insert_of_mem (mem_insert_self _ _)) y (mem_insert_self _ _) e
  have clean : ∀ a, Valid U (drop D x y) (j+1) a →
      link x (link y a) = 0 → Valid U D (j+1) a := by
    intro a va zero s n
    obtain ⟨sz,sub,ind⟩ := va s n
    refine ⟨sz,sub,?_⟩
    intro u hu v hv edge
    apply ind u hu v hv
    refine ⟨edge,?_,?_⟩
    · rintro ⟨rfl,rfl⟩
      exact erase_pair ne hu hv n (congrFun zero _)
    · rintro ⟨rfl,rfl⟩
      exact erase_pair ne hv hu n (congrFun zero _)
  by_cases empty : link x (link y c) = 0
  · exact ⟨c,clean c vc empty,bc⟩
  have pos : 0 < j := by
    by_contra neg
    apply empty; funext s
    by_contra hn
    obtain ⟨a,b,n⟩ := pair_support (show link x (link y c) s ≠ 0 from hn)
    have sz := (vc _ n).1
    rw [card_insert_of_notMem b,card_insert_of_notMem a] at sz
    omega
  have cycle : bd (link x (link y c)) = 0 := by
    unfold bd
    rw [← link_over,← link_over]
    change link x (link y (bd c)) = 0
    rw [bc,none]
  obtain ⟨b,vb,bb⟩ := rem (j-1) (by omega) _ (pair_valid vc) cycle
  rw [show j-1+1 = j by omega] at vb
  let k := cone y (cone x b)
  have whole : Valid U (drop D x y) (j+1) (bd k) := validBd (cones_valid sim hx hy vb)
  have valid : Valid U (drop D x y) (j+1) (c + bd k) := by
    intro s n
    by_cases h : c s = 0
    · exact whole s (by simpa [h] using n)
    · exact vc s h
  refine ⟨c + bd k,clean _ valid ?_,?_⟩
  · rw [link_add,link_add]
    have hk : link x (link y k) = b := cones_ret ne vb
    unfold bd
    rw [link_over y,link_over x,hk]
    change link x (link y c) + bd b = 0
    rw [bb]
    funext s; exact cancelBit _
  · rw [bd_add,bc,bd_twice,add_zero]

/- A color family is a system of compatible fillings indexed by all
    subsets up through the requested cardinality. -/
variable (col : V → A)

def part (U : Finset V) (col : V → A) (s : Finset A) :=
  U.filter fun v => col v ∈ s

def faces (F : Finset A → Chain V) (s : Finset A) : Chain V :=
  total s (fun a => F (s.erase a))

def Good (U : Finset V) (D : Rel V) (col : V → A) (T : Finset A) (n : ℕ)
    (F : Finset A → Chain V) : Prop :=
  F ∅ ∅ = Bit.hi ∧ ∀ s ⊆ T, s.card ≤ n →
    Valid (part U col s) D s.card (F s) ∧ bd (F s) = faces F s

theorem bd_faces {T : Finset A} {F : Finset A → Chain V} {n : ℕ}
    (good : Good U D col T n F) {s : Finset A} (sub : s ⊆ T) (sz : s.card = n+1) :
    bd (faces F s) = 0 := by
  funext t
  change over univ (total s _) t = (0:Bit)
  rw [over_total]
  let g : A → A → Bit := fun a b => if b = a then 0 else F ((s.erase a).erase b) t
  have gs : ∀ a b, g a b = g b a := by
    intro a b
    by_cases h : a = b
    · subst b; rfl
    have swap : (s.erase a).erase b = (s.erase b).erase a := by
      ext x; simp only [mem_erase]; exact and_left_comm
    simp [g,Ne.symm h,h,swap]
  have zero := swapCancel s g gs (fun a => by simp [g])
  refine Eq.trans (b := ∑ a ∈ s, ∑ b ∈ s, g a b) ?_ zero
  apply sum_congr rfl
  intro a ha
  have eq := (good.2 (s.erase a) (Subset.trans (erase_subset _ _) sub)
    (by rw [card_erase_of_mem ha,sz];omega)).2
  change bd (F (s.erase a)) t = _
  rw [eq,← sum_erase_add _ _ ha]
  have gg : g a a = 0 := by simp [g]
  rw [gg,add_zero]
  apply sum_congr rfl
  intro b hb
  simp [g,(mem_erase.mp hb).1]

theorem faces_valid {T : Finset A} {F : Finset A → Chain V} {n : ℕ}
    (good : Good U D col T n F) {s : Finset A} (sub : s ⊆ T) (sz : s.card = n+1) :
    Valid (part U col s) D n (faces F s) := by
  intro t nz
  obtain ⟨a,ha,na⟩ := nonzeroTerm (t := s) (f := fun a => F (s.erase a) t) nz
  have sa : (s.erase a).card = n := by rw [card_erase_of_mem ha,sz];omega
  obtain ⟨cnt,sub',ind⟩ :=
    (good.2 _ (Subset.trans (erase_subset a s) sub) sa.le).1 t na
  refine ⟨cnt.trans sa,?_,ind⟩
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp (sub' hx)
  exact mem_filter.mpr ⟨h1,(mem_erase.mp h2).2⟩

theorem build {T : Finset A} (rule : ∀ s ⊆ T, Fill (part U col s) D s.card)
    (n : ℕ) : ∃ F, Good U D col T n F := by
  induction n with
  | zero =>
    let F : Finset A → Chain V := fun _ t => if t = ∅ then Bit.hi else 0
    refine ⟨F,by simp [F],?_⟩
    intro s _ z
    have e : s = ∅ := card_eq_zero.mp (by omega)
    subst s
    constructor
    · intro t n
      by_cases h : t = ∅
      · subst t; simp [Face]
      · simp [F,h] at n
    · funext t
      change (∑ x : V, link x (F ∅) t) = ∑ a ∈ (∅ : Finset A), F ((∅ : Finset A).erase a) t
      rw [sum_empty]; apply sum_eq_zero; intro x _; simp [link,F]
  | succ n ih =>
    obtain ⟨F,good⟩ := ih
    have step : ∀ s : Finset A, ∃ c : Chain V,
        (s.card ≤ n → c = F s) ∧ (s ⊆ T → s.card = n+1 →
         Valid (part U col s) D (n+1) c ∧ bd c = faces F s) := by
      intro s
      by_cases go : s ⊆ T ∧ s.card = n+1
      · obtain ⟨c,vc,hc⟩ := rule s go.1 n (by omega) _
          (faces_valid col good go.1 go.2) (bd_faces col good go.1 go.2)
        exact ⟨c,fun le => by omega,fun _ _ => ⟨vc,hc⟩⟩
      · exact ⟨F s,fun _ => rfl,fun sub eq => False.elim (go ⟨sub,eq⟩)⟩
    let G := fun s => Classical.choose (step s)
    have lo : ∀ s, s.card ≤ n → G s = F s :=
      fun s => (Classical.choose_spec (step s)).1
    refine ⟨G,by rw [lo ∅ (by simp),good.1],?_⟩
    intro s sub sz
    have same : faces G s = faces F s := by
      funext t; apply sum_congr rfl
      intro a ha
      exact congrFun (lo (s.erase a) (by rw [card_erase_of_mem ha]; omega)) t
    rw [same]
    by_cases h : s.card ≤ n
    · rw [lo s h]
      exact good.2 s sub h
    · have eq : s.card = n+1 := by omega
      rw [eq]
      exact (Classical.choose_spec (step s)).2 sub eq

/-- Equivalent version of the color projection. The boundary operator
    restricted to a set of vertices squares to zero. Consequently a
    repeated color gives zero, and separate color operators commute. -/
def fiber (a : A) := univ.filter (fun x => col x = a)
def probe : List A → Chain V → Chain V
  | [], g => g
  | a :: l, g => over (fiber col a) (probe l g)

theorem split_bd {S : Finset A} (hz : Valid (part U col S) D j z) :
    bd z = total S (fun a => over (fiber col a) z) := by
  funext t
  change (∑ x : V, link x z t) = ∑ a ∈ S, ∑ x ∈ fiber col a, link x z t
  simp only [fiber,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_ite_eq S (col x) (fun _ => link x z t)]
  by_cases yes : col x ∈ S
  · rw [ite_eq_left yes]
  rw [ite_eq_right yes]
  by_contra n
  by_cases h : x ∈ t
  · simp [link,h] at n
  have nz : z (insert x t) ≠ 0 := by simpa [link,h] using n
  exact yes (mem_filter.mp ((hz _ nz).2.1 (mem_insert_self _ _))).2

theorem fiber_zero {S : Finset A} (hz : Valid (part U col S) D j z) {a : A}
    (no : a ∉ S) : over (fiber col a) z = 0 := by
  funext t; apply sum_eq_zero
  intro x hx
  change link x z t = 0
  by_contra n
  by_cases h : x ∈ t
  · simp [link,h] at n
  have nz : z (insert x t) ≠ 0 := by simpa [link,h] using n
  have haveA : col x ∈ S := (mem_filter.mp ((hz _ nz).2.1 (mem_insert_self _ _))).2
  exact no ((mem_filter.mp hx).2 ▸ haveA)

theorem probe_total (l : List A) (s : Finset I) (f : I → Chain V) :
    probe col l (total s f) = total s (fun i => probe col l (f i)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [probe,ih,over_total]

theorem probe_over (l : List A) (t : Finset V) (w : Chain V) :
    probe col l (over t w) = over t (probe col l w) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [probe,ih,over_swap,probe]

theorem probe_repeated (l : List A) {a : A} (ha : a ∈ l) (w : Chain V) :
    probe col l (over (fiber col a) w) = 0 := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with h|h
    · subst b; rw [probe,probe_over,over_twice]
    · rw [probe,ih h,over_zero]

theorem probe_missing (l : List A) {a : A} (ha : a ∈ l) {w : Chain V}
    (missing : over (fiber col a) w = 0) : probe col l w = 0 := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with h|h
    · subst b; rw [probe,← probe_over,missing]
      clear ha ih
      induction l with
      | nil => rfl
      | cons x l ih' => simp only [probe,ih',over_zero]
    · rw [probe,ih h,over_zero]

theorem high_probe {T : Finset A} {F : Finset A → Chain V} (good : Good U D col T T.card F)
    (l : List A) (nd : l.Nodup) (sub : l.toFinset ⊆ T) :
    probe col l (F l.toFinset) ∅ = Bit.hi := by
  induction l with
  | nil => exact good.1
  | cons a l ih =>
    obtain ⟨an,ld⟩ := List.nodup_cons.mp nd
    let s := (a :: l).toFinset
    have mem : a ∈ s := List.mem_toFinset.mpr (List.mem_cons_self)
    have dropA : s.erase a = l.toFinset := by
      rw [show s = insert a l.toFinset by simp [s],erase_insert (by simpa using an)]
    have prev := ih ld (Subset.trans (show l.toFinset ⊆ s by
      simp only [s,List.toFinset_cons]; exact subset_insert _ _) sub)
    obtain ⟨val,bdy⟩ := good.2 s sub (card_le_card sub)
    have test := congrArg (fun w => probe col l w ∅) bdy
    change probe col l (bd (F s)) ∅ = probe col l (faces F s) ∅ at test
    rw [split_bd col val,faces,probe_total,probe_total] at test
    change (∑ b ∈ s, probe col l (over (fiber col b) (F s)) ∅) =
        ∑ b ∈ s, probe col l (F (s.erase b)) ∅ at test
    have keep : ∀ b ∈ s, b ≠ a → b ∈ l := by
      intro b hb h
      exact (List.mem_cons.mp (List.mem_toFinset.mp hb)).resolve_left h
    have singleLeft : ∀ b ∈ s, b ≠ a → probe col l (over (fiber col b) (F s)) ∅ = 0 := by
      intro b hb h
      rw [probe_repeated col l (keep b hb h)]; rfl
    have singleRight : ∀ b ∈ s, b ≠ a → probe col l (F (s.erase b)) ∅ = 0 := by
      intro b hb h
      have sub' := Subset.trans (erase_subset b s) sub
      have vz := (good.2 (s.erase b) sub' (card_le_card sub')).1
      rw [probe_missing col l (keep b hb h) (fiber_zero col vz (notMem_erase _ _))]; rfl
    rw [sum_eq_single_of_mem a mem singleLeft,sum_eq_single_of_mem a mem singleRight,
        dropA,prev] at test
    rw [probe,← probe_over]
    exact test

theorem extract_cells (l : List A) {t : Finset V} (n : probe col l z t ≠ 0) :
    ∃ B, z B ≠ 0 ∧ t ⊆ B ∧ ∀ a ∈ l, ∃ x ∈ B, col x = a := by
  induction l generalizing t with
  | nil => exact ⟨t,n,Subset.rfl,fun _ h => by cases h⟩
  | cons a l ih =>
    obtain ⟨x,hx,nx⟩ :=
      nonzeroTerm (t := fiber col a) (f := fun x => link x (probe col l z) t) n
    by_cases h : x ∈ t
    · simp [link,h] at nx
    have nz : probe col l z (insert x t) ≠ 0 := by simpa [link,h] using nx
    obtain ⟨B,hB,sub,hit⟩ := ih nz
    refine ⟨B,hB,Subset.trans (subset_insert _ _) sub,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with e|e
    · exact ⟨x,sub (mem_insert_self _ _),(mem_filter.mp hx).2.trans e.symm⟩
    · exact hit b e

/-- A colorful independent set under the binary filling conditions. -/
theorem colorful {T : Finset A} (rule : ∀ s ⊆ T, Fill (part U col s) D s.card) :
    ∃ B, Face U D B ∧ B.card = T.card ∧ B.image col = T := by
  obtain ⟨F,good⟩ := build col rule T.card
  have hi := high_probe col good T.toList T.nodup_toList (by simp)
  rw [toList_toFinset] at hi
  obtain ⟨B,nz,_,hit⟩ :=
    extract_cells col T.toList (z := F T) (t := ∅) (by rw [hi]; exact high)
  obtain ⟨sz,sub,ind⟩ := (good.2 T Subset.rfl le_rfl).1 B nz
  refine ⟨B,⟨fun _ h => (mem_filter.mp (sub h)).1,ind⟩,sz,?_⟩
  ext a
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    exact e ▸ (mem_filter.mp (sub hx)).2
  · exact fun h => mem_image.mpr (hit a (mem_toList.mpr h))

end
end Cells
end Chapter02

/- 03. The independent array bound -/
section Chapter03
/- The array bound and its colorful consequence. Rows in this file are
   zero based. The bound is given in additive form to avoid truncation. -/
set_option autoImplicit false
namespace Cells
open Finset
open scoped Classical
noncomputable section
variable {V A B : Type} [Fintype V] {U : Finset V} {D : Rel V} {h : ℕ}

def edges (D : Rel V) : Finset (V × V) := univ.filter fun p => D p.1 p.2

theorem fewer {x y : V} (e : D x y) : (edges (drop D x y)).card < (edges D).card := by
  have sub : edges (drop D x y) ⊆ edges D := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩
  apply card_lt_card
  apply (ssubset_iff_of_subset sub).mpr
  exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,e⟩,fun h => (mem_filter.mp h).2.2.1 ⟨rfl,rfl⟩⟩

/-- It suffices to offer one edge at a time until the target is proved.
    In the removal branch the target is one smaller. -/
theorem play (P : Rel V → Prop)
    (strategy : ∀ D, Simple D → P D → Fill U D h ∨
       ∃ x ∈ U, ∃ y ∈ U, D x y ∧ P (drop D x y) ∧ Fill (away U D x y) D (h-1))
    (sim : Simple D) (goal : P D) : Fill U D h := by
  have aux : ∀ n : ℕ, ∀ R, (edges R).card ≤ n → Simple R → P R → Fill U R h := by
    intro n
    induction n with
    | zero =>
      intro R k sr pr
      rcases strategy R sr pr with done|⟨x,_,y,_,e,_⟩
      · exact done
      · have := fewer e; omega
    | succ n ih =>
      intro R k sr pr
      rcases strategy R sr pr with done|⟨x,hx,y,hy,e,p,fin⟩
      · exact done
      have lt := fewer e
      exact delete_or_remove sr hx hy e
        (ih _ (by omega) (drop_simple sr _ _) p) fin
  exact aux _ D le_rfl sim goal

def Near (D : Rel V) (x y : V) := x = y ∨ D x y

def Separate (U S : Finset V) (D : Rel V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ U, Near D x z → Near D y z → x = y

/-- Cells with disjoint closed neighborhoods contribute one each. -/
theorem separated {S : Finset V} (sub : S ⊆ U) (num : h ≤ S.card)
    (sim : Simple D) (goal : Separate U S D) : Fill U D h := by
  induction h generalizing D S U with
  | zero => exact fill0 _ _
  | succ h ih =>
    refine play (Separate U S) ?_ sim goal
    intro R sr apart
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    by_cases has : ∃ y ∈ U, R x y
    · obtain ⟨y,hy,e⟩ := has
      refine .inr ⟨x,sub hx,y,hy,e,?_,?_⟩
      · intro a ha b hb z hz i j
        exact apart a ha b hb z hz (i.imp_right And.left) (j.imp_right And.left)
      · have ss : S.erase x ⊆ away U R x y := by
          intro a ha
          obtain ⟨ax,hsa⟩ := mem_erase.mp ha
          have noX : ¬ Near R a x := fun k =>
            ax (apart a hsa x hx x (sub hx) k (.inl rfl))
          have noY : ¬ Near R a y := fun k =>
            ax (apart a hsa x hx y hy k (.inr e))
          exact mem_filter.mpr ⟨sub hsa,ax,fun t => noY (.inl t),
            fun k => noX (.inr (sr.2 k)),fun k => noY (.inr (sr.2 k))⟩
        have cnt : h ≤ (S.erase x).card := by rw [card_erase_of_mem hx]; omega
        apply ih ss cnt sr
        intro a ha b hb z hz i j
        exact apart a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 z (mem_filter.mp hz).1 i j
    · exact .inl (isolated sr (sub hx) (fun y hy r => has ⟨y,hy,r⟩))

variable (row : V → ℕ) (column : V → B)

def Proper (D : Rel V) := ∀ ⦃x y⦄, D x y → row x = row y ∨ column x = column y
def line (U : Finset V) (row : V → ℕ) (i : ℕ) := U.filter fun x => row x = i

def Size (U : Finset V) (row : V → ℕ) (h : ℕ) :=
  ∀ i < h, 2*h ≤ (line U row i).card + i + 1

def CellsDistinct := ∀ ⦃x y⦄, row x = row y → column x = column y → x = y

omit [Fintype V] in
theorem lose_two (unique : CellsDistinct row column) (ok : Proper row column D)
    {x y : V} {i : ℕ} (a : row x ≠ i) (b : row y ≠ i) :
    (line U row i).card ≤ (line (away U D x y) row i).card + 2 := by
  let R := line U row i
  let L := line (away U D x y) row i
  have sub : L ⊆ R := by
    intro z hz
    obtain ⟨h,k⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,k⟩
  have bound : (R \ L).card ≤ ({column x,column y} : Finset B).card := by
    apply card_le_card_of_injOn column
    · intro z hz
      obtain ⟨h,n⟩ := mem_sdiff.mp hz
      obtain ⟨m,rz⟩ := mem_filter.mp h
      have nx : z ≠ x := fun e => a (e ▸ rz)
      have ny : z ≠ y := fun e => b (e ▸ rz)
      by_cases e : D x z
      · exact mem_insert.mpr (.inl ((ok e).resolve_left (fun r => a (r.trans rz))).symm)
      by_cases f : D y z
      · exact mem_insert.mpr (.inr (mem_singleton.mpr
           ((ok f).resolve_left (fun r => b (r.trans rz))).symm))
      exact False.elim (n (mem_filter.mpr ⟨mem_filter.mpr ⟨m,nx,ny,e,f⟩,rz⟩))
    · intro z hz w hw eq
      apply unique _ eq
      exact (mem_filter.mp (mem_sdiff.mp hz).1).2.trans
        (mem_filter.mp (mem_sdiff.mp hw).1).2.symm
  have pair := card_insert_le (column x) ({column y}: Finset B)
  rw [card_singleton] at pair
  have count := card_sdiff_add_card_eq_card sub
  change R.card ≤ L.card + 2
  omega

omit [Fintype V] in
theorem line_separated (unique : CellsDistinct row column) (ok : Proper row column D)
    {i : ℕ} (none : ¬ ∃ x ∈ line U row i, ∃ y ∈ line U row i, D x y) :
    Separate U (line U row i) D := by
  intro x hx y hy z hz a b
  have eq : ∀ w ∈ line U row i, Near D w z → column w = column z := by
    intro w hw nw
    rcases nw with e | e
    · exact congrArg column e
    rcases ok e with rr|cc
    · have h : row z = i := rr.symm.trans (mem_filter.mp hw).2
      exact False.elim (none ⟨w,hw,z,mem_filter.mpr ⟨hz,h⟩,e⟩)
    · exact cc
  exact unique ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    ((eq x hx a).trans (eq y hy b).symm)

/-- Extra rows and partial conflict sets are both allowed. -/
theorem array_bound (unique : CellsDistinct row column) (sz : Size U row h)
    (sim : Simple D) (ok : Proper row column D) : Fill U D h := by
  induction h generalizing D U with
  | zero => exact fill0 _ _
  | succ h ih =>
    refine play (Proper row column) ?_ sim ok
    intro R sr prop
    by_cases has : ∃ x ∈ line U row h, ∃ y ∈ line U row h, R x y
    · obtain ⟨x,hx,y,hy,e⟩ := has
      obtain ⟨xu,rx⟩ := mem_filter.mp hx
      obtain ⟨yu,ry⟩ := mem_filter.mp hy
      refine .inr ⟨x,xu,y,yu,e,fun a b f => prop f.1,?_⟩
      refine ih ?_ sr prop
      intro i hi
      have bound := lose_two row column (U := U) (x := x) (y := y) (i := i) unique prop
        (by omega) (by omega)
      have := sz i (by omega)
      omega
    · have cnt := sz h (by omega)
      exact .inl (separated (S := line U row h) (filter_subset _ _) (by omega) sr
        (line_separated row column unique prop has))

def clash (x y : V) :=
  x ≠ y ∧ (row x = row y ∨ column x = column y)

omit [Fintype V] in
theorem clash_simple : Simple (clash row column) := by
  refine ⟨fun _ h => h.1 rfl,?_⟩
  intro x y h
  exact ⟨Ne.symm h.1,h.2.imp Eq.symm Eq.symm⟩

/-- Distinct rows, distinct columns, every requested color exactly once. -/
theorem transversal (unique : CellsDistinct row column)
    (col : V → A) (T : Finset A)
    (size : ∀ s ⊆ T, Size (part U col s) row s.card) :
    ∃ B' ⊆ U, B'.card = T.card ∧ B'.image col = T ∧
      Set.InjOn row (↑B') ∧ Set.InjOn column (↑B') ∧ Set.InjOn col (↑B') := by
  have rule : ∀ s ⊆ T, Fill (part U col s) (clash row column) s.card :=
    fun s hs => array_bound row column unique (size s hs) (clash_simple row column)
      (fun _ _ h => h.2)
  obtain ⟨b,⟨sub,ind⟩,cnt,colors⟩ := colorful col rule
  refine ⟨b,sub,cnt,colors,?_,?_,?_⟩
  · intro x hx y hy he
    by_contra n
    exact ind x hx y hy ⟨n,.inl he⟩
  · intro x hx y hy he
    by_contra n
    exact ind x hx y hy ⟨n,.inr he⟩
  · exact card_image_iff.mp (by rw [colors,cnt])

end
end Cells
end Chapter03

/- 04. Choosing one cell in each row -/
section Chapter04
/- Each choice is encoded by a row, a cycle and a Boolean distinguishing
   its two incident edges. No topology or matching theorem is assumed. -/
set_option autoImplicit false
namespace Cells
open Finset
open scoped Classical
noncomputable section

variable {V A : Type} [Fintype A] {k : ℕ}

theorem choose_rows (count : Fintype.card A = k)
    (nbr : Fin k → A × Bool → V) (simple : ∀ i, Function.Injective (nbr i))
    (ban : Fin k → Finset V) (bound : ∀ i, (ban i).card ≤ i.val+1) :
    ∃ choice : Fin k → A × Bool, Function.Bijective (fun i => (choice i).1) ∧
      Function.Injective (fun i => nbr i (choice i)) ∧ ∀ i, nbr i (choice i) ∉ ban i := by
  let row : Fin k × A × Bool → ℕ := fun p => p.1.val
  let dest : Fin k × A × Bool → V := fun p => nbr p.1 p.2
  let shade : Fin k × A × Bool → A := fun p => p.2.1
  let U := univ.filter (fun p : Fin k × A × Bool => dest p ∉ ban p.1)
  have unique : CellsDistinct row dest := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he hd
    have e : i = j := Fin.ext he
    subst j
    have : a = b := simple i hd
    subst b; rfl
  have sz : ∀ s ⊆ univ, Size (part U shade s) row s.card := by
    intro s _ j hj
    have le := card_le_univ s
    let i : Fin k := ⟨j,by omega⟩
    let raw := s ×ˢ (univ : Finset Bool)
    let bad := raw.filter fun a => nbr i a ∈ ban i
    let good := raw \ bad
    have cut : bad.card ≤ (ban i).card := card_le_card_of_injOn (nbr i)
      (fun a ha => (mem_filter.mp ha).2) (fun _ _ _ _ e => simple i e)
    have put : good.card ≤ (line (part U shade s) row j).card := by
      apply card_le_card_of_injOn (fun a => (i,a))
      · intro a ha
        obtain ⟨m,n⟩ := mem_sdiff.mp ha
        have out : nbr i a ∉ ban i := fun h => n (mem_filter.mpr ⟨m,h⟩)
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,out⟩,(mem_product.mp m).1⟩,rfl⟩
      · intro a _ b _ he; exact congrArg Prod.snd he
    have calc1 : raw.card = s.card * 2 := by simp [raw,card_product]
    have calc2 : good.card + bad.card = raw.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have calc3 : (ban i).card ≤ j+1 := bound i
    omega
  obtain ⟨B,sub,eq,_,ir,ic,ik⟩ := transversal row dest unique shade univ sz
  let maprow : B → Fin k := fun x => x.val.1
  have inj : Function.Injective maprow := by
    intro p q e
    exact Subtype.ext (ir p.property q.property (congrArg Fin.val e))
  have card : Fintype.card B = Fintype.card (Fin k) := by
    rw [Fintype.card_coe,eq,card_univ,count,Fintype.card_fin]
  have sur := ((Fintype.bijective_iff_injective_and_card maprow).2 ⟨inj,card⟩).2
  let choice := fun i => (Classical.choose (sur i)).val.2
  have ok : ∀ i, (i,choice i) ∈ B := by
    intro i
    let x := Classical.choose (sur i)
    have h : x.val.1 = i := Classical.choose_spec (sur i)
    have p : (i,choice i) = x.val := Prod.ext h.symm rfl
    rw [p]; exact x.property
  refine ⟨choice,?_,?_,?_⟩
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [count,Fintype.card_fin]⟩
    intro i j e
    exact congrArg Prod.fst (ik (ok i) (ok j) e)
  · intro i j e
    exact congrArg Prod.fst (ic (ok i) (ok j) e)
  · exact fun i => (mem_filter.mp (sub (ok i))).2

def earlier (tail : Fin k → V) (i : Fin k) : Finset V :=
  (univ.filter (fun j : Fin k => j.val < i.val)).image tail

theorem earlier_card (tail : Fin k → V) (i : Fin k) : (earlier tail i).card ≤ i.val := by
  let s := univ.filter (fun j : Fin k => j.val < i.val)
  have h : s.card ≤ (range i.val).card :=
    card_le_card_of_injOn Fin.val (fun _ m => mem_range.mpr (mem_filter.mp m).2)
      (fun _ _ _ _ e => Fin.ext e)
  rw [card_range] at h
  exact le_trans card_image_le h

/-- This covers both variants. In the first variant only u is forbidden
    outside the block. In the second, u and v are forbidden. In that case
    one forbidden neighbour is already excluded by the main cycle. -/
theorem ordered (count : Fintype.card A = k)
    (tail : Fin k → V) (nbr : Fin k → A × Bool → V)
    (simple : ∀ i, Function.Injective (nbr i))
    (noLoop : ∀ i a, nbr i a ≠ tail i) (u v : V)
    (skip : ∀ i, u = v ∨ ∃ w ∈ insert u (earlier tail i), ∀ a, nbr i a ≠ w) :
    ∃ choice : Fin k → A × Bool,
      Function.Bijective (fun i => (choice i).1) ∧
      Function.Injective (fun i => nbr i (choice i)) ∧
      (∀ i, nbr i (choice i) ≠ u ∧ nbr i (choice i) ≠ v) ∧
      ∀ i j, nbr i (choice i) = tail j → i.val < j.val := by
  let all := fun i => insert v (insert u (earlier tail i))
  let ban := fun i => (all i).filter fun w => ∃ a, nbr i a = w
  have bound : ∀ i, (ban i).card ≤ i.val+1 := by
    intro i
    have e := earlier_card tail i
    have f := card_insert_le u (earlier tail i)
    have g : (all i).card ≤ (insert u (earlier tail i)).card + 1 := card_insert_le v _
    rcases skip i with same|⟨w,hw,miss⟩
    · have a : all i = insert u (earlier tail i) := by
        simp [all,← same]
      have b : (ban i).card ≤ (all i).card := card_filter_le _ _
      rw [a] at b
      omega
    · have b : (ban i).card < (all i).card := by
        apply card_lt_card
        refine (ssubset_iff_of_subset (show ban i ⊆ all i from filter_subset _ _)).mpr
          ⟨w,mem_insert_of_mem hw,?_⟩
        intro h
        obtain ⟨a,he⟩ := (mem_filter.mp h).2
        exact miss a he
      omega
  obtain ⟨choice,bij,inj,out⟩ := choose_rows count nbr simple ban bound
  have free : ∀ i, nbr i (choice i) ∉ all i := fun i hi =>
    out i (mem_filter.mpr ⟨hi,choice i,rfl⟩)
  refine ⟨choice,bij,inj,?_,?_⟩
  · intro i
    have h := free i
    simp only [all,mem_insert,not_or] at h
    exact ⟨h.2.1,h.1⟩
  · intro i j e
    by_cases h : j.val < i.val
    · have m : nbr i (choice i) ∈ earlier tail i :=
        mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,e.symm⟩
      exact False.elim (free i (mem_insert_of_mem (mem_insert_of_mem m)))
    have ne : i.val ≠ j.val := by
      intro he
      have eq := Fin.ext he
      subst j
      exact noLoop _ _ e
    omega

end
end Cells
end Chapter04

/- 05. Walk arithmetic and splicing -/
section Chapter05
/- Paths, circuits, and replacement. All multiplicities are natural
   numbers. The symmetric contribution of an edge counts each directed
   incidence once and is invariant under reversal. -/
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

abbrev Tally (V : Type) := ((V → ℕ) → ℕ) × ((V → V → ℕ) → ℕ)
variable {V W X I : Type}

def pt (a : V) : Tally V := (fun f => f a, 0)
def bond (a b : V) : Tally V := (0, fun f => f a b + f b a)

theorem flip (a b : V) : bond a b = bond b a :=
  Prod.ext rfl (funext fun f => Nat.add_comm (f a b) (f b a))

def push (g : V → W) : Tally V →+ Tally W where
  toFun P := (fun f => P.1 (fun a => f (g a)),fun f => P.2 (fun a b => f (g a) (g b)))
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem push_pt (g : V → W) (x : V) : push g (pt x) = pt (g x) := rfl
@[simp] theorem push_bond (g : V → W) (x y : V) :
    push g (bond x y) = bond (g x) (g y) := rfl
theorem push_push (g : V → W) (f : W → X) (P : Tally V) :
    push f (push g P) = push (f ∘ g) P := rfl
@[simp] theorem push_id (P : Tally V) : push id P = P := rfl

def sites : Tally V →+ Tally V where
  toFun P := (P.1,0)
  map_zero' := rfl
  map_add' _ _ := rfl

def links : Tally V →+ Tally V where
  toFun P := (0,P.2)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem sites_pt (x : V) : sites (pt x) = pt x := rfl
@[simp] theorem sites_bond (x y : V) : sites (bond x y) = 0 := rfl
@[simp] theorem links_pt (x : V) : links (pt x) = 0 := rfl
@[simp] theorem links_bond (x y : V) : links (bond x y) = bond x y := rfl
@[simp] theorem sites_push (g : V → W) (P : Tally V) :
    sites (push g P) = push g (sites P) := rfl
@[simp] theorem links_push (g : V → W) (P : Tally V) :
    links (push g P) = push g (links P) := rfl
@[simp] theorem sites_sites (P : Tally V) : sites (sites P) = sites P := rfl
@[simp] theorem links_links (P : Tally V) : links (links P) = links P := rfl
@[simp] theorem sites_links (P : Tally V) : sites (links P) = 0 := rfl
@[simp] theorem links_sites (P : Tally V) : links (sites P) = 0 := rfl

theorem split (P : Tally V) : sites P + links P = P := by
  apply Prod.ext
  · change P.1 + 0 = P.1; simp
  · change 0 + P.2 = P.2; simp

def visits (x : V) : Tally V →+ ℕ where
  toFun P := P.1 (fun y => if y = x then 1 else 0)
  map_zero' := rfl
  map_add' _ _ := rfl

def uses (x y : V) : Tally V →+ ℕ where
  toFun P := P.2 (fun u v => if u = x ∧ v = y then 1 else 0)
  map_zero' := rfl
  map_add' _ _ := rfl

def order : Tally V →+ ℕ where
  toFun P := P.1 (fun _ => 1)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem visit_pt (x y : V) : visits x (pt y) = if y = x then 1 else 0 := rfl
@[simp] theorem visit_bond (x y z : V) : visits x (bond y z) = 0 := rfl
@[simp] theorem visits_sites (x : V) (P : Tally V) : visits x (sites P) = visits x P := rfl
@[simp] theorem visits_links (x : V) (P : Tally V) : visits x (links P) = 0 := rfl
@[simp] theorem use_pt (x y z : V) : uses x y (pt z) = 0 := rfl
theorem use_bond (x y a b : V) : uses x y (bond a b) =
    (if a = x ∧ b = y then 1 else 0) + (if b = x ∧ a = y then 1 else 0) := rfl
@[simp] theorem uses_sites (x y : V) (P : Tally V) : uses x y (sites P) = 0 := rfl
@[simp] theorem uses_links (x y : V) (P : Tally V) : uses x y (links P) = uses x y P := rfl
@[simp] theorem order_pt (x : V) : order (pt x) = 1 := rfl
@[simp] theorem order_bond (x y : V) : order (bond x y) = 0 := rfl
@[simp] theorem order_sites (P : Tally V) : order (sites P) = order P := rfl
@[simp] theorem order_links (P : Tally V) : order (links P) = 0 := rfl

theorem use_pos {x y a b : V} :
    0 < uses x y (bond a b) ↔ (a=x ∧ b=y) ∨ (b=x ∧ a=y) := by
  rw [use_bond]
  split_ifs with h k k
  · exact iff_of_true (by decide) (.inl h)
  · exact iff_of_true (by decide) (.inl h)
  · exact iff_of_true (by decide) (.inr k)
  · exact iff_of_false (by decide) (fun d => d.elim h k)

theorem use_same (x y : V) : 0 < uses x y (bond x y) := use_pos.mpr (.inl ⟨rfl,rfl⟩)

def sky (V : Type) [Fintype V] : Tally V := ∑ x : V, pt x
@[simp] theorem sky_visits [Fintype V] (x : V) : visits x (sky V) = 1 := by
  simp [sky,map_sum]
@[simp] theorem sky_sites [Fintype V] : sites (sky V) = sky V := by simp [sky,map_sum]
@[simp] theorem sky_links [Fintype V] : links (sky V) = 0 := by simp [sky,map_sum]
@[simp] theorem sky_uses [Fintype V] (x y : V) : uses x y (sky V) = 0 := by simp [sky,map_sum]
@[simp] theorem sky_order [Fintype V] : order (sky V) = Fintype.card V := by
  simp [sky,map_sum]
theorem sky_equiv [Fintype V] [Fintype W] (e : V ≃ W) : push e (sky V) = sky W := by
  simp only [sky,map_sum,push_pt]
  exact e.sum_comp pt
theorem sky_prod [Fintype V] [Fintype W] :
    sky (V × W) = ∑ x : V, push (fun y : W => (x,y)) (sky W) := by
  simp only [sky,map_sum,push_pt,Fintype.sum_prod_type]

/-- An ordered walk with the given multiplicities. Repeated vertices
    are permitted until the vertex tally is specified. -/
inductive Path (a : V) : V → Tally V → Prop
  | one : Path a a (pt a)
  | step {b P} (p : Path a b P) (c : V) : Path a c (P + bond b c + pt c)

def Circuit (P : Tally V) := ∃ a b Q, Path a b Q ∧ P = Q + bond a b

def Hamilton [Fintype V] (E : Tally V) :=
  sites E = 0 ∧ Circuit (sky V + E)

variable {a b c d x y : V} {P Q R : Tally V}

theorem Path.concat (p : Path a b P) (q : Path c d Q) :
    Path a d (P + Q + bond b c) := by
  induction q with
  | one =>
    rw [add_right_comm]
    exact p.step _
  | @step u B _ v ih =>
    convert ih.step v using 1
    ac_rfl

theorem Path.rev (p : Path a b P) : Path b a P := by
  induction p with
  | one => exact .one
  | @step u B _ v ih =>
    have h := (Path.one (a := v)).concat ih
    rw [flip v u] at h
    convert h using 1
    ac_rfl

theorem Path.map (p : Path a b P) (f : V → W) : Path (f a) (f b) (push f P) := by
  induction p with
  | one => exact .one
  | step _ v ih =>
    rw [map_add,map_add,push_pt,push_bond]
    exact ih.step _

theorem Circuit.map (h : Circuit P) (f : V → W) : Circuit (push f P) := by
  obtain ⟨u,v,R,p,e⟩ := h
  exact ⟨f u,f v,push f R,p.map _,by rw [e,map_add,push_bond]⟩

theorem Path.close (h : Path a b P) : Circuit (P + bond a b) := ⟨a,b,P,h,rfl⟩

theorem Path.pos (p : Path a b P) : 0 < order P := by
  induction p with
  | one => simp
  | step _ _ _ => simp

theorem Path.last (p : Path a b P) : 0 < visits b P := by
  cases p <;> simp

theorem Path.first (p : Path a b P) : 0 < visits a P := p.rev.last

theorem Path.peel (p : Path a b P) :
    (b = a ∧ P = pt a) ∨ ∃ u L, Path a u L ∧ P = L + bond u b + pt b := by
  cases p with
  | one => exact .inl ⟨rfl,rfl⟩
  | step q _ => exact .inr ⟨_,_,q,rfl⟩

theorem Path.vertex (p : Path a b P) (h : 0 < visits x P) :
    ∃ L R, Path a x L ∧ Path x b R ∧ P + pt x = L + R := by
  induction p with
  | one =>
    by_cases e : a = x
    · subst x; exact ⟨_,_,.one,.one,rfl⟩
    · simp [e] at h
  | @step u B q v ih =>
    by_cases e : v = x
    · subst x; exact ⟨_,_,q.step _,.one,rfl⟩
    simp [e] at h
    obtain ⟨L,R,l,r,eq⟩ := ih h
    refine ⟨L,_,l,r.step _,?_⟩
    calc
      _ = (B + pt x) + bond u v + pt v := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl

theorem Path.cutInside (p : Path a b P) (h : 0 < visits c P) (ha : a ≠ c) (hb : b ≠ c) :
    ∃ u v L R, Path a u L ∧ Path b v R ∧
      P = L + R + pt c + bond c u + bond c v := by
  obtain ⟨L,R,l,r,eq⟩ := p.vertex h
  obtain ⟨u,A,p1,ea⟩ := l.peel.resolve_left (fun k => ha k.1.symm)
  obtain ⟨v,B,p2,eb⟩ := r.rev.peel.resolve_left (fun k => hb k.1.symm)
  refine ⟨u,v,A,B,p1,p2,?_⟩
  apply add_right_cancel (b := pt c)
  rw [eq,ea,eb,flip u c,flip v c]
  ac_rfl

/-- The order conditions rule out a loop and the length-two exception. -/
theorem Circuit.vertex (p : Circuit P) (h : 0 < visits c P) (sz : 1 < order P) :
    ∃ a b Q, Path a b Q ∧ P = Q + pt c + bond c a + bond c b := by
  obtain ⟨x,y,L,q,eq⟩ := p
  subst P
  simp at h sz
  obtain ⟨A,B,l,r,e⟩ := q.vertex h
  have circ := r.concat l
  obtain ⟨b,R,path,he⟩ := circ.peel.resolve_left (by
    intro m
    have := congrArg order m.2
    have t := congrArg order e
    simp at this t; omega)
  obtain ⟨a,Q,path2,hf⟩ := path.rev.peel.resolve_left (by
    intro m
    have u := congrArg order m.2
    have v := congrArg order he
    have t := congrArg order e
    simp at u v t; omega)
  refine ⟨a,b,Q,path2.rev,?_⟩
  apply add_right_cancel (b := pt c)
  calc
    _ = (L+pt c) + bond y x := by rw [flip y x]; ac_rfl
    _ = _ := by rw [e,add_comm A B,he,hf,flip a c,flip b c]; ac_rfl

theorem Path.edgeCut (p : Path a b P) (h : 0 < uses x y P) :
    ∃ L R, ((Path a x L ∧ Path y b R) ∨ (Path a y L ∧ Path x b R)) ∧
        P = L + R + bond x y := by
  induction p with
  | one => simp at h
  | @step u B q v ih =>
    simp at h
    by_cases has : 0 < uses x y B
    · obtain ⟨L,R,ord,eq⟩ := ih has
      refine ⟨L,R + bond u v + pt v,?_,by rw [eq]; ac_rfl⟩
      rcases ord with ⟨l,r⟩|⟨l,r⟩
      · exact .inl ⟨l,r.step _⟩
      · exact .inr ⟨l,r.step _⟩
    · rcases use_pos.mp (show 0 < uses x y (bond u v) by omega) with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨_,_,.inl ⟨q,.one⟩,by ac_rfl⟩
      · exact ⟨_,_,.inr ⟨q,.one⟩,by rw [flip]; ac_rfl⟩

theorem Circuit.cut (p : Circuit (P + bond x y)) : Path x y P := by
  obtain ⟨a,b,Q,q,e⟩ := p
  by_cases h : 0 < uses x y Q
  · obtain ⟨L,R,ord,eq⟩ := q.edgeCut h
    have pe : P = L + R + bond a b := by
      apply add_right_cancel (b := bond x y)
      rw [e,eq]; ac_rfl
    rw [pe]
    rcases ord with ⟨l,r⟩|⟨l,r⟩
    · exact l.rev.concat r.rev
    · exact (l.rev.concat r.rev).rev
  · have t := congrArg (uses x y) e
    simp only [map_add] at t
    have pos := use_same x y
    rcases use_pos.mp (show 0 < uses x y (bond a b) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rwa [add_right_cancel e]
    · rw [flip] at e
      rw [add_right_cancel e]; exact q.rev

/-- Joining disjoint circuits after a cut in each. Disjointness for
    simple circuits is checked by the vertex tally at the end. -/
theorem Circuit.merge (l : Circuit (P + bond a b)) (r : Circuit (Q + bond c d)) :
    Circuit (P + Q + bond a c + bond b d) := by
  rw [add_right_comm]
  exact (l.cut.concat r.cut.rev).close

theorem Path.glue (p : Path a b P) (q : Path b c Q) :
    ∃ B, Path a c B ∧ B + pt b = P + Q := by
  induction q with
  | one => exact ⟨_,p,rfl⟩
  | @step u B _ v ih =>
    obtain ⟨X,r,e⟩ := ih
    refine ⟨_,r.step v,?_⟩
    calc
      _ = (X+pt b)+bond u v+pt v := by ac_rfl
      _ = _ := by rw [e]; ac_rfl

/-- Wire includes its edges and internal vertices only. -/
def Wire (a b : V) (P : Tally V) := Path a b (P + pt a + pt b)
theorem Path.wire (p : Path a b P) (hne : a ≠ b) :
    ∃ Q, Wire a b Q ∧ P = Q + pt a + pt b := by
  obtain ⟨u,L,q,eq⟩ := p.peel.resolve_left (fun f => hne f.1.symm)
  obtain ⟨A,hA⟩ : ∃ A, L = A + pt a := by
    rcases q.rev.peel with ⟨ae,e⟩|⟨v,B,_,e⟩
    · exact ⟨0,by rw [e,zero_add,ae]⟩
    · exact ⟨_,e⟩
  have he : P = (A + bond u b) + pt a + pt b := by rw [eq,hA]; ac_rfl
  exact ⟨_,by unfold Wire; rwa [← he],he⟩

theorem Wire.bare (a b : V) : Wire a b (bond a b) := by
  unfold Wire; rw [add_comm (bond a b)]; exact Path.one.step b

theorem Wire.rev (p : Wire a b P) : Wire b a P := by
  unfold Wire at *
  rw [add_right_comm]
  exact p.rev

theorem Wire.join (p : Wire a b P) (q : Wire b c Q) :
    Wire a c (P + pt b + Q) := by
  obtain ⟨L,h,e⟩ := Path.glue p q
  have eq : L = (P + pt b + Q) + pt a + pt c := by
    apply add_right_cancel (b := pt b)
    rw [e]; ac_rfl
  unfold Wire; rwa [← eq]

theorem Wire.cycle (p : Wire a b P) (q : Wire b a Q) :
    Circuit (P + Q + pt a + pt b) := by
  have h := p.join q
  unfold Wire at h
  obtain ⟨x,R,r,e⟩ := h.peel.resolve_left (fun z => by
    have := congrArg order z.2
    simp at this)
  have eq : P + Q + pt a + pt b = R + bond x a := by
    apply add_right_cancel (b := pt a)
    rw [← e]; ac_rfl
  rw [eq,flip x a]; exact r.close

def Patch (X Y : Tally V) := ∀ P, Circuit (P+X) → Circuit (P+Y)

theorem Wire.patch (p : Wire a b P) : Patch (bond a b) P := by
  intro X h
  obtain ⟨L,q,eq⟩ := h.cut.glue (show Path b a (P + pt b + pt a) from p.rev)
  obtain ⟨v,B,r,e⟩ := q.peel.resolve_left (fun z => by
    have st := congrArg order z.2
    have t := congrArg order eq
    have pos := h.cut.pos
    simp at st t; omega)
  have fin : X + P = B + bond a v := by
    apply add_right_cancel (b := pt a)
    apply add_right_cancel (b := pt b)
    rw [flip a v,← e,eq]; ac_rfl
  rw [fin]; exact r.close

theorem Patch.refl (P : Tally V) : Patch P P := fun _ h => h

theorem Patch.add {S : Tally V} (h : Patch P Q) (k : Patch R S) :
    Patch (P+R) (Q+S) := by
  intro X circ
  have t := h (X+R) (by rw [add_right_comm,add_assoc]; exact circ)
  rw [add_right_comm] at t
  rw [← add_assoc]; exact k _ t

theorem Patch.trans (h : Patch P Q) (k : Patch Q R) : Patch P R :=
  fun _ c => k _ (h _ c)

theorem Patch.ring (h : Patch P Q) (c : Circuit P) : Circuit Q := by
  simpa only [zero_add] using h 0 (by rw [zero_add]; exact c)

theorem Patch.sum {s : Finset I} {A B : I → Tally V} (h : ∀ i ∈ s, Patch (A i) (B i)) :
    Patch (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact refl _
  | @insert x s hn ih =>
    rw [sum_insert hn,sum_insert hn]
    exact (h x (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

end
end Bermond
end Chapter05

/- 06. Transport along an ordering -/
section Chapter06
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

variable {V W X I J : Type} {a b c : V} {x y : W}
variable {P : Tally V} {Q : Tally W}

theorem Path.agree (p : Path a b P) (f g : V → W)
    (h : ∀ v, 0 < visits v P → f v = g v) : push f P = push g P := by
  induction p with
  | one => rw [push_pt,push_pt,h _ (by simp)]
  | @step u A prior v ih =>
    have small : ∀ t, 0 < visits t A → f t = g t := by
      intro t ht; apply h; simp; omega
    have hu := small u prior.last
    have hv := h v (by simp)
    simp only [map_add,ih small,push_bond,push_pt,hu,hv]

theorem Path.transfer (p : Path a b P) (single : ∀ v, visits v P ≤ 1) (q : Path x y Q)
    (sz : order P = order Q) : ∃ f : V → W, f a = x ∧ f b = y ∧ push f P = Q := by
  induction p generalizing y Q with
  | one =>
    rcases q.peel with ⟨eq,h⟩|⟨u,A,r,e⟩
    · exact ⟨fun _ => x,rfl,eq.symm,by rw [h];rfl⟩
    · have h := r.pos
      simp [e] at sz; omega
  | @step u A prior v ih =>
    rcases q.peel with ⟨_,h⟩|⟨w,B,r,e⟩
    · have h1 := prior.pos
      simp [h] at sz; omega
    have sv : visits v A = 0 := by
      have := single v; simpa using this
    have sa : ∀ t, visits t A ≤ 1 := by
      intro t; have := single t; simp at this; omega
    have eq : order A = order B := by simpa [e] using sz
    obtain ⟨f,fa,fu,map⟩ := ih sa r eq
    let g : V → W := fun z => if z = v then y else f z
    have ok : ∀ t, 0 < visits t A → g t = f t := by
      intro t ht
      have ne : t ≠ v := by intro he; subst v; omega
      exact ite_eq_right ne
    have gv : g v = y := ite_eq_left rfl
    refine ⟨g,(ok a prior.first).trans fa,gv,?_⟩
    rw [map_add,map_add,prior.agree g f ok,map,push_bond,push_pt,ok u prior.last,fu,gv,e]

theorem onto_of_sky [Fintype V] [Fintype W] {f : V → W} (h : push f (sky V) = sky W) :
    Function.Surjective f := by
  intro y
  have t := congrArg (visits y) h
  rw [sky_visits] at t
  simp only [sky,map_sum,push_pt,visit_pt] at t
  by_contra n
  have e : ∀ u, f u ≠ y := fun u eq => n ⟨u,eq⟩
  simp [e] at t

theorem Hamilton.transfer [Fintype V] [Fintype W]
    (p : Hamilton P) (q : Hamilton Q) (eq : Fintype.card V = Fintype.card W) :
    ∃ e : V ≃ W, push e P = Q := by
  obtain ⟨p0,a,b,A,l,el⟩ := p
  obtain ⟨q0,x,y,B,r,er⟩ := q
  have ma : sites A = sky V := by
    have := congrArg sites el
    simpa [p0] using this.symm
  have mb : sites B = sky W := by
    have := congrArg sites er
    simpa [q0] using this.symm
  have single : ∀ v, visits v A ≤ 1 := by
    intro v; rw [← visits_sites,ma,sky_visits]
  have equal : order A = order B := by
    rw [← order_sites A,ma,← order_sites B,mb,sky_order,sky_order,eq]
  obtain ⟨f,fa,fb,move⟩ := l.transfer single r equal
  have tr : push f (sky V) = sky W := by rw [← ma,← sites_push,move,mb]
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto_of_sky tr,eq⟩)
  refine ⟨e,?_⟩
  change push f P = Q
  apply add_left_cancel (a := sky W)
  rw [← tr,← map_add,el,map_add,push_bond,fa,fb,move,tr,er]

theorem Hamilton.map [Fintype V] [Fintype W] (p : Hamilton P) (e : V ≃ W) :
    Hamilton (push e P) := by
  refine ⟨by rw [sites_push,p.1,map_zero],?_⟩
  rw [← sky_equiv e,← map_add]
  exact p.2.map e

def rows (V : Type) [Fintype V] (H : Tally W) : Tally (V × W) :=
  ∑ a : V, push (fun y => (a,y)) H
def cols (W : Type) [Fintype W] (G : Tally V) : Tally (V × W) :=
  ∑ y : W, push (fun a => (a,y)) G
def box [Fintype V] [Fintype W] (G : Tally V) (H : Tally W) : Tally (V × W) :=
  cols W G + rows V H

/-- The order on the vertices of the cycle factor can always be changed. -/
theorem box_equiv [Fintype V] [Fintype W] [Fintype X] (g : Tally V) (h : Tally X)
    (e : V ≃ W) :
    push (e.prodCongr (Equiv.refl X)) (box g h) = box (push e g) h := by
  simp only [box,cols,rows,map_add,map_sum]
  congr 1
  exact e.sum_comp (fun a => push (fun y => (a,y)) h)

def Factorization [Fintype V] [Fintype I] (E : Tally V) (F : I → Tally V) :=
  (∀ i, Hamilton (F i)) ∧ ∑ i, F i = E

def Splits [Fintype V] (E : Tally V) (k : ℕ) :=
  ∃ F : Fin k → Tally V, Factorization E F

theorem Factorization.splits [Fintype V] [Fintype I] {F : I → Tally V}
    (f : Factorization P F) {k : ℕ} (card : Fintype.card I = k) : Splits P k := by
  let e := (Fintype.equivFinOfCardEq card).symm
  exact ⟨F ∘ e,⟨fun i => f.1 (e i),(e.sum_comp F).trans f.2⟩⟩

theorem Splits.map [Fintype V] [Fintype W] {k : ℕ} (h : Splits P k) (e : V ≃ W) :
    Splits (push e P) k := by
  obtain ⟨F,all,total⟩ := h
  exact ⟨fun i => push e (F i),fun i => (all i).map e,by rw [← map_sum,total]⟩

theorem Splits.change [Fintype V] [Fintype W] [Fintype X] {H : Tally X} {k : ℕ}
    (h : Splits (box P H) k) (a : Hamilton P) (b : Hamilton Q)
    (sz : Fintype.card V = Fintype.card W) : Splits (box Q H) k := by
  obtain ⟨e,move⟩ := a.transfer b sz
  simpa only [box_equiv,move] using h.map (e.prodCongr (Equiv.refl X))

end
end Bermond
end Chapter06

/- 07. Inserting two layers -/
section Chapter07
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section
/- The two-row replacement rule, expressed on arbitrary finite sums of
   directed paths. At this stage no disjointness assumptions are needed. -/
variable {M L V W I : Type} {S T P Q A B : Tally V}
variable {a b c d : M} {x y : V}

def layer (a : M) : Tally V →+ Tally (M × V) := push (fun v => (a,v))

def cross (a b : M) : Tally V →+ Tally (M × V) where
  toFun P := (0, fun f => P.1 (fun v => f (a,v) (b,v) + f (b,v) (a,v)))
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem layer_pt (a : M) (x : V) : layer a (pt x) = pt (a,x) := rfl
@[simp] theorem layer_bond (a : M) (x y : V) :
    layer a (bond x y) = bond (a,x) (a,y) := rfl
@[simp] theorem layer_sites (a : M) (P : Tally V) :
    sites (layer a P) = layer a (sites P) := rfl
@[simp] theorem layer_links (a : M) (P : Tally V) :
    links (layer a P) = layer a (links P) := rfl
@[simp] theorem cross_pt (a b : M) (x : V) : cross a b (pt x) = bond (a,x) (b,x) := rfl
@[simp] theorem cross_sites (a b : M) (P : Tally V) : sites (cross a b P) = 0 := rfl
@[simp] theorem cross_links (a b : M) (P : Tally V) : links (cross a b P) = cross a b P := rfl
theorem cross_rev (a b : M) (P : Tally V) : cross a b P = cross b a P := by
  refine Prod.ext rfl ?_
  funext f
  change P.1 _ = P.1 _
  apply congrArg P.1; funext v; exact Nat.add_comm _ _

def widen (f : M → L) : Tally (M × V) →+ Tally (L × V) := push (Prod.map f id)

@[simp] theorem widen_layer (f : M → L) (a : M) (P : Tally V) :
    widen f (layer a P) = layer (f a) P := rfl
@[simp] theorem widen_cross (f : M → L) (a b : M) (P : Tally V) :
    widen f (cross a b P) = cross (f a) (f b) P := rfl
@[simp] theorem sites_widen (f : M → L) (P : Tally (M × V)) :
    sites (widen f P) = widen f (sites P) := rfl

theorem col_bond [Fintype V] (a b : M) :
    cols V (bond a b) = cross a b (sky V) := by
  simp only [cols,sky,map_sum,cross_pt,push_bond]

theorem col_add [Fintype V] (P Q : Tally M) :
    cols V (P+Q) = cols V P + cols V Q := by
  simp only [cols,map_add,sum_add_distrib]
theorem row_add [Fintype M] (P Q : Tally V) :
    rows M (P+Q) = rows M P + rows M Q := by
  simp only [rows,map_add,sum_add_distrib]
theorem widen_cols [Fintype V] (f : M → L) (P : Tally M) :
    cols V (push f P) = widen f (cols V P) := by
  rw [cols,cols,map_sum]; rfl

/-- A family of paths together with the multiplicities of its starts
    and ends. A singleton path contributes at both boundaries. -/
inductive Routes : Tally V → Tally V → Tally V → Prop
  | none : Routes 0 0 0
  | path {x y : V} {P : Tally V} : Path x y P → Routes (pt x) (pt y) P
  | add {A B C D P Q : Tally V} : Routes A B P → Routes C D Q → Routes (A+C) (B+D) (P+Q)

theorem Routes.rev (p : Routes S T P) : Routes T S P := by
  induction p with
  | none => exact .none
  | path q => exact .path q.rev
  | add _ _ i j => exact i.add j

theorem Routes.sum {t : Finset I} {s r b : I → Tally V}
    (h : ∀ i ∈ t, Routes (s i) (r i) (b i)) :
    Routes (∑ i ∈ t, s i) (∑ i ∈ t, r i) (∑ i ∈ t, b i) := by
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .none
  | @insert x t nn ih =>
    rw [sum_insert nn,sum_insert nn,sum_insert nn]
    exact (h x (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem Routes.isolates (t : Finset V) :
    Routes (∑ i ∈ t, pt i) (∑ i ∈ t, pt i) (∑ i ∈ t, pt i) :=
  Routes.sum (fun _ _ => .path .one)

theorem oneDetour (h : Path x y P) (a b c d : M) :
    Wire (a,x) (b,x)
      (cross a c (pt x) + layer c P + cross c d (pt y) + layer d P + cross d b (pt x)) := by
  have p : Path (c,x) (c,y) (layer c P) := h.map (fun v => (c,v))
  have q : Path (d,y) (d,x) (layer d P) := h.rev.map (fun v => (d,v))
  have z := ((Path.one (a := (a,x))).concat p).concat q
  unfold Wire
  simp only [cross_pt]
  convert z.step (b,x) using 1
  ac_rfl

theorem Routes.detour (h : Routes S T P) (a b c d : M) :
    Patch (cross a b S)
      (cross a c S + layer c P + cross c d T + layer d P + cross d b S) := by
  induction h with
  | none => simp only [map_zero,add_zero]; exact Patch.refl _
  | path p => exact (oneDetour p a b c d).patch
  | add _ _ ih jh =>
    simp only [map_add]
    convert ih.add jh using 1
    ac_rfl

/-- The assignments S at a cut suffice for inserting a pair if the
    paths also have a common partition of their ending positions. -/
def Insertion [Fintype V] [Fintype I] (H : Tally V) (S : I → Tally V) :=
  ∃ T E : I → Tally V, (∑ i, S i) = sky V ∧ (∑ i, T i) = sky V ∧
    (∑ i, E i) = H ∧ ∀ i, sites (E i) = 0 ∧ Routes (S i) (T i) (sky V + E i)

/-- A spanning layer path with the closing cut still recorded separately.
    The two ends a,b are the two layers adjacent to the cut. -/
def OpenLayout [Fintype M] [Fintype V] [Fintype I] (a b : M)
    (G : Tally M) (H : Tally V) (S : I → Tally V) :=
  sites G = 0 ∧ Path a b (sky M + G) ∧
    ∃ B : I → Tally (M × V), (∑ i, B i) = box G H ∧
      ∀ i, sites (B i) = 0 ∧ Circuit (sky (M × V) + B i + cross a b (S i))

def Layout [Fintype V] [Fintype I] (m : ℕ) (H : Tally V) (S : I → Tally V) :=
  ∃ (M : Type) (_ : Fintype M), Fintype.card M = m ∧
    ∃ (a b : M) (G : Tally M), OpenLayout a b G H S

variable [Fintype V] [Fintype M] [Fintype I] {H : Tally V} {S : I → Tally V}
  {m : ℕ}

theorem Layout.close (lay : Layout m H S) (total : (∑ i, S i) = sky V)
    {G : Tally M} (ham : Hamilton G) (eq : Fintype.card M = m) :
    Splits (box G H) (Fintype.card I) := by
  obtain ⟨L,fin,sz,a,b,P,bare,path,C,sum,all⟩ := lay
  have hc : Hamilton (P + bond a b) := by
    refine ⟨by rw [map_add,bare,sites_bond,add_zero],?_⟩
    rw [← add_assoc]; exact path.close
  have fac : Factorization (box (P + bond a b) H)
      (fun i => C i + cross a b (S i)) := by
    constructor
    · intro i
      obtain ⟨h,c⟩ := all i
      exact ⟨by rw [map_add,h,cross_sites,add_zero], by rw [← add_assoc]; exact c⟩
    · rw [sum_add_distrib,sum,← map_sum,total,box,box,col_add,col_bond]; ac_rfl
  exact (fac.splits rfl).change hc ham (sz.trans eq.symm)

abbrev Extra (M : Type) := M ⊕ Bool
abbrev old (a : M) : Extra M := Sum.inl a
abbrev leftNew (M : Type) : Extra M := Sum.inr false
abbrev rightNew (M : Type) : Extra M := Sum.inr true

theorem extra_sum {A : Type} [AddCommMonoid A] (f : Extra M → A) :
    ∑ i, f i = (∑ a : M, f (old a)) + f (leftNew M) + f (rightNew M) := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  change ((∑ a : M, f (old a)) + (f (rightNew M) + f (leftNew M))) = _
  ac_rfl

theorem extra_sky (M : Type) [Fintype M] :
    sky (Extra M) = push old (sky M) + pt (leftNew M) + pt (rightNew M) := by
  unfold sky
  rw [extra_sum,map_sum]; rfl

omit [Fintype V] in
theorem extra_rows (H : Tally V) :
    rows (Extra M) H = widen old (rows M H) +
      layer (leftNew M) H + layer (rightNew M) H := by
  unfold rows
  rw [extra_sum,map_sum]; rfl

theorem extra_product (M V : Type) [Fintype M] [Fintype V] :
    sky (Extra M × V) = widen old (sky (M × V)) +
      layer (leftNew M) (sky V) + layer (rightNew M) (sky V) := by
  rw [sky_prod,sky_prod,extra_sum,map_sum]; rfl

def longer (b : M) (G : Tally M) :=
  push old G + bond (old b) (rightNew M) + bond (rightNew M) (leftNew M)

theorem longer_path {a b : M} {G : Tally M} (p : Path a b (sky M + G)) :
    Path (old a) (leftNew M) (sky (Extra M) + longer b G) := by
  have q := ((p.map old).step (rightNew M)).step (leftNew M)
  rw [map_add] at q
  rw [extra_sky,longer]
  convert q using 1
  ac_rfl

def grow (b : M) (R : Tally (M × V)) (E S T : Tally V) :=
  widen old R + layer (leftNew M) E + layer (rightNew M) E +
    cross (leftNew M) (rightNew M) T + cross (rightNew M) (old b) S

theorem grow_circuit {a b : M} {R : Tally (M × V)} {E X Y : Tally V}
    (c : Circuit (sky (M × V) + R + cross a b X))
    (p : Routes X Y (sky V + E)) :
    Circuit (sky (Extra M × V) + grow b R E X Y + cross (old a) (leftNew M) X) := by
  have q : Circuit (widen old (sky (M × V) + R + cross a b X)) :=
    c.map (Prod.map old id)
  rw [map_add,widen_cross,map_add] at q
  have d := p.detour (old a) (old b) (leftNew M) (rightNew M) _ q
  rw [extra_product,grow]
  simp only [map_add] at d
  convert d using 1
  ac_rfl

theorem Layout.addTwo (lay : Layout m H S) (ins : Insertion H S) :
    Layout (m+2) H S := by
  obtain ⟨L,fin,sz,a,b,P,bare,path,C,tot,all⟩ := lay
  obtain ⟨T,E,st,en,part,ok⟩ := ins
  refine ⟨Extra L,inferInstance,?_,old a,leftNew L,longer b P,?_,longer_path path,
    (fun i => grow b (C i) (E i) (S i) (T i)),?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_bool,sz]
  · simp [longer,bare]
  · simp only [grow,sum_add_distrib,← map_sum,tot,part,en,st]
    rw [box,box,longer,col_add,col_add,col_bond,col_bond,widen_cols,extra_rows,map_add,
        cross_rev (leftNew L) (rightNew L),cross_rev (rightNew L) (old b)]
    ac_rfl
  · intro i
    obtain ⟨e0,route⟩ := ok i
    obtain ⟨c0,circ⟩ := all i
    exact ⟨by simp [grow,c0,e0],grow_circuit circ route⟩

theorem Layout.repeatPairs (lay : Layout m H S) (ins : Insertion H S) (t : ℕ) :
    Layout (m+2*t) H S := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [show m + 2*(t+1) = m+2*t+2 by omega]
    exact ih.addTwo ins

theorem Layout.allLengths (lay : Layout m H S) (ins : Insertion H S)
    {G : Tally M} (ham : Hamilton G) (t : ℕ) (sz : Fintype.card M = m+2*t) :
    Splits (box G H) (Fintype.card I) := by
  have every := lay.repeatPairs ins t
  obtain ⟨_,_,st,_⟩ := ins
  exact every.close st ham sz

end
end Bermond
end Chapter07

/- 08. Grouping input cycles -/
section Chapter08
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- Reduction to one cycle in the first factor. -/
variable {V W I : Type} {r s : ℕ}

def Simple (E : Tally V) : Prop :=
  (∀ a, uses a a E = 0) ∧ ∀ a b, uses a b E ≤ 1

variable [Fintype V] [Fintype W] {G A : Tally V} {H B : Tally W}

omit [Fintype V] in
theorem Simple.left (h : Simple (G+A)) : Simple G := by
  constructor
  · intro x
    have := h.1 x; rw [map_add] at this; omega
  · intro x y
    have := h.2 x y; rw [map_add] at this; omega

omit [Fintype V] in
theorem Simple.right (h : Simple (G+A)) : Simple A := by
  rw [add_comm] at h; exact h.left

theorem splitStep (p : Splits G (r+1)) :
    ∃ C R, G = C + R ∧ Hamilton C ∧ Splits R r := by
  obtain ⟨F,all,sum⟩ := p
  let e : Option (Fin r) ≃ Fin (r+1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_option,Fintype.card_fin])
  let D := fun i : Fin r => F (e (some i))
  refine ⟨F (e none),∑ i, D i,?_,all _,D,fun i => all _,rfl⟩
  have t := (e.sum_comp F).trans sum
  rw [Fintype.sum_option] at t
  exact t.symm

theorem oneHamilton (p : Splits G 1) : Hamilton G := by
  obtain ⟨F,all,sum⟩ := p
  rw [Fintype.sum_unique] at sum
  exact sum ▸ all _

theorem Hamilton.single (p : Hamilton G) : Splits G 1 :=
  ⟨fun _ => G,fun _ => p,Fintype.sum_unique _⟩

theorem Splits.join (a : Splits G r) (b : Splits A s) : Splits (G+A) (r+s) := by
  obtain ⟨F,hF,tF⟩ := a
  obtain ⟨B,hB,tB⟩ := b
  let J := Sum.elim F B
  have fac : Factorization (G+A) J := by
    constructor
    · rintro (i|i)
      · exact hF i
      · exact hB i
    · rw [Fintype.sum_sum_type]
      exact congrArg₂ (·+·) tF tB
  exact fac.splits (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin])

theorem box_join (G A : Tally V) (H B : Tally W) :
    box (G+A) (H+B) = box G H + box A B := by
  simp only [box,col_add,row_add]; ac_rfl

theorem box_comm (G : Tally V) (H : Tally W) :
    push (Equiv.prodComm V W) (box G H) = box H G := by
  simp only [box,cols,rows,map_add,map_sum]
  rw [add_comm]; rfl

/-- Ranks k+1 and 1. This is the statement to be discharged by the
    layer constructions. -/
def CycleCase : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W],
    3 ≤ Fintype.card V → 3 ≤ Fintype.card W →
    ∀ (C : Tally V) (H : Tally W) (k : ℕ),
      Hamilton C → Simple H → Splits H (k+1) →
      Splits (box C H) (k+2)

/-- The grouping consists of r-1 singleton groups and one nonempty
    remaining group. Simplicity is inherited by taking summands. -/
theorem smaller_first (base : CycleCase)
    (v : 3 ≤ Fintype.card V) (w : 3 ≤ Fintype.card W)
    (g : Splits G r) (h : Splits H s) (sh : Simple H)
    (pos : 1 ≤ r) (le : r ≤ s) : Splits (box G H) (r+s) := by
  induction r generalizing s G H with
  | zero => omega
  | succ k ih =>
    cases s with
    | zero => omega
    | succ j =>
      by_cases zero : k = 0
      · subst k
        rw [show 0 + 1 + (j+1) = j+2 by omega]
        exact base V W v w G H j (oneHamilton g) sh h
      · obtain ⟨C,R,e1,hc,rest⟩ := splitStep g
        obtain ⟨D,T,e2,hd,last⟩ := splitStep h
        subst H; subst G
        have left := base V W v w C D 0 hc sh.left hd.single
        have right := ih rest last sh.right (by omega) (by omega)
        rw [box_join,show k+1+(j+1) = 2+(k+j) by omega]
        exact left.join right

theorem reduction (base : CycleCase)
    (v : 3 ≤ Fintype.card V) (w : 3 ≤ Fintype.card W)
    (sg : Simple G) (sh : Simple H) (g : Splits G r) (h : Splits H s)
    (pr : 1 ≤ r) (ps : 1 ≤ s) : Splits (box G H) (r+s) := by
  by_cases le : r ≤ s
  · exact smaller_first base v w g h sh pr le
  have switched := (smaller_first base w v h g sg ps (by omega)).map (Equiv.prodComm W V)
  rwa [box_comm,Nat.add_comm] at switched

/-- It suffices to realize ranks k+1 in three and four layers,
    with an insertion at the indicated open cut. The index type
    can differ between the two bases. -/
def BaseCase (m : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V], 3 ≤ Fintype.card V →
    ∀ (H : Tally V) (k : ℕ), Simple H → Splits H (k+1) →
    ∃ (I : Type) (_ : Fintype I) (S : I → Tally V),
       Fintype.card I = k+2 ∧ Layout m H S ∧ Insertion H S

theorem fromBase {m : ℕ} (case : BaseCase m)
    (w : 3 ≤ Fintype.card W) (h : Simple H) (d : Splits H (r+1)) (c : Hamilton G)
    (t : ℕ) (sz : Fintype.card V = m+2*t) : Splits (box G H) (r+2) := by
  obtain ⟨I,fin,S,count,lay,ins⟩ := case W w H r h d
  rw [← count]; exact lay.allLengths ins c t sz

theorem twoBases (three : BaseCase 3) (four : BaseCase 4) : CycleCase := by
  intro V W _ _ v w C H k c h d
  by_cases odd : Fintype.card V % 2 = 1
  · exact fromBase three w h d c ((Fintype.card V - 3) / 2) (by omega)
  · exact fromBase four w h d c ((Fintype.card V - 4) / 2) (by omega)

end
end Bermond
end Chapter08

/- 09. Vertex sets and degree constraints -/
section Chapter09
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section
/- Vertex sets as tallies. These translations are useful when the
   endpoint pairing of a matching is changed. -/
variable {V W I J : Type} {x y : V} {A B C : Finset V} {P Q : Tally V}

def pool (S : Finset V) := ∑ x ∈ S, pt x

@[simp] theorem pool_empty : pool (∅ : Finset V) = 0 := sum_empty
@[simp] theorem pool_single (x : V) : pool {x} = pt x := sum_singleton _ _
@[simp] theorem pool_univ [Fintype V] : pool (univ : Finset V) = sky V := rfl
@[simp] theorem pool_sites (S : Finset V) : sites (pool S) = pool S := by simp [pool,map_sum]
@[simp] theorem pool_links (S : Finset V) : links (pool S) = 0 := by simp [pool,map_sum]
@[simp] theorem pool_order (S : Finset V) : order (pool S) = S.card := by simp [pool,map_sum]
@[simp] theorem pool_visits (x : V) (S : Finset V) :
    visits x (pool S) = if x ∈ S then 1 else 0 := by
  simp only [pool,map_sum,visit_pt]
  exact sum_ite_eq' S x (fun _ => 1)
@[simp] theorem pool_uses (x y : V) (S : Finset V) : uses x y (pool S) = 0 := by
  simp [pool,map_sum]

theorem pool_insert (h : x ∉ A) : pool (insert x A) = pt x + pool A := sum_insert h
theorem pool_erase (h : x ∈ A) : pool (A.erase x) + pt x = pool A := sum_erase_add _ _ h
theorem pool_union (h : Disjoint A B) : pool (A ∪ B) = pool A + pool B := sum_union h
theorem pool_diff (h : A ⊆ B) : pool (B \ A) + pool A = pool B := sum_sdiff h
theorem pool_compl [Fintype V] (S : Finset V) : pool Sᶜ + pool S = sky V :=
  sum_compl_add_sum S pt
theorem pool_image {g : I → V} (s : Finset I) (inj : Set.InjOn g ↑s) :
    pool (s.image g) = ∑ i ∈ s, pt (g i) := by
  apply sum_image
  exact fun _ ha _ hb e => inj ha hb e

theorem pool_inj (h : pool A = pool B) : A = B := by
  ext x
  have t := congrArg (visits x) h
  simp only [pool_visits] at t
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp [a,b] at t ⊢

theorem pool_sum (h : pool A + pool B = pool C) : Disjoint A B ∧ A ∪ B = C := by
  have d : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x ha hb
    have := congrArg (visits x) h
    simp only [map_add,pool_visits,ite_eq_left ha,ite_eq_left hb] at this
    split_ifs at this; omega
  exact ⟨d,pool_inj ((pool_union d).trans h)⟩

theorem part_visits (h : P + Q = pool A) :
    ∀ x, visits x P ≤ 1 ∧ (0 < visits x P → x ∈ A) := by
  intro x
  have := congrArg (visits x) h
  rw [map_add,pool_visits] at this
  by_cases m : x ∈ A
  · rw [ite_eq_left m] at this; exact ⟨by omega,fun _ => m⟩
  · rw [ite_eq_right m] at this; exact ⟨by omega,fun n => False.elim (by omega)⟩

theorem point_in (h : pt x + P = pool A) : x ∈ A :=
  (part_visits h x).2 (by simp)

theorem no_repeat {a b : V} (h : pt a + pt b + P = pool A) : a ≠ b := by
  intro e; subst b
  have t := (part_visits h a).1
  simp at t

/-- A sum of point atoms bounded by a set cannot have duplicates. -/
theorem point_sum_inj {s : Finset I} {f : I → V}
    (h : (∑ i ∈ s, pt (f i)) + P = pool A) : Set.InjOn f ↑s := by
  intro i hi j hj eq
  by_contra n
  have t : pt (f i) + pt (f j) + ((∑ k ∈ (s.erase i).erase j, pt (f k)) + P) = pool A := by
    rw [← h,← add_sum_erase _ _ (show i ∈ s from hi),
      ← add_sum_erase _ _ (show j ∈ s.erase i from mem_erase.mpr ⟨Ne.symm n,hj⟩)]
    ac_rfl
  exact no_repeat t eq

theorem full_inj [Fintype I] [Fintype V] {f : I → V}
    (h : (∑ i, pt (f i)) + P = sky V) : Function.Injective f :=
  fun i j he => point_sum_inj (A := univ) h (mem_univ i) (mem_univ j) he

theorem sum_hit {s : Finset I} {f : I → ℕ} {i : I} (m : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j := by
  rw [← add_sum_erase s f m]
  exact Nat.le_add_right _ _

theorem sum_hit₂ {s : Finset I} {f : I → ℕ} {i j : I} (hi : i ∈ s) (hj : j ∈ s)
    (n : i ≠ j) : f i + f j ≤ ∑ k ∈ s, f k := by
  rw [← add_sum_erase s f hi]
  exact Nat.add_le_add_left (sum_hit (mem_erase.mpr ⟨Ne.symm n,hj⟩)) _

theorem Simple.star {s : Finset I} {d : I → V} {c : V}
    (h : Simple ((∑ i ∈ s, bond c (d i)) + P)) :
    (∀ i ∈ s, d i ≠ c) ∧ Set.InjOn d ↑s := by
  constructor
  · intro i hi e
    have k := h.1 c
    rw [map_add,map_sum] at k
    have p := sum_hit (f := fun j => uses c c (bond c (d j))) hi

    have pos : 0 < uses c c (bond c (d i)) := by rw [e]; exact use_same _ _
    omega
  · intro i hi j hj eq
    by_contra n
    have k := h.2 c (d i)
    rw [map_add,map_sum] at k
    have p := sum_hit₂ (f := fun a => uses c (d i) (bond c (d a))) (s:=s) hi hj n

    have u := use_same c (d i)
    have v : 0 < uses c (d i) (bond c (d j)) := by rw [← eq]; exact u
    omega

theorem Simple.exclusive {x y : V} (h : Simple (P+Q)) (pos : 0 < uses x y P) :
    uses x y Q = 0 := by
  have := h.2 x y; rw [map_add] at this; omega

theorem Simple.edge_off {a b : V} (h : Simple (bond a b + P)) : a ≠ b := by
  intro e; subst b
  have := h.1 a; rw [map_add] at this
  have pos := use_same a a; omega

/-- A nonrepeating vertex tally is a set. -/
theorem Path.finiteSet {a b : V} (p : Path a b P) (single : ∀ x, visits x P ≤ 1) :
    ∃ S : Finset V, sites P = pool S := by
  induction p with
  | one => exact ⟨{_},by rw [sites_pt,pool_single]⟩
  | @step u A _ v ih =>
    obtain ⟨S,h⟩ := ih (fun x => by
      have := single x; rw [map_add,map_add] at this; omega)
    have notin : v ∉ S := by
      intro hv
      have := single v
      have t := congrArg (visits v) h
      simp [hv] at t
      simp [t] at this
    exact ⟨insert v S,by rw [pool_insert notin,map_add,map_add,h,sites_bond,sites_pt,
                              add_zero,add_comm]⟩

theorem Path.endsOff {a b : V} (p : Path a b P) (vs : sites P = pool A)
    (len : 1 < A.card) : a ≠ b := by
  rcases p.peel with ⟨_,e⟩ | ⟨u,Q,q,e⟩
  · have := congrArg order vs
    simp [e] at this; omega
  · intro he; subst b
    have := congrArg (visits a) vs
    simp only [e,visits_sites,map_add,visit_bond,visit_pt,pool_visits] at this
    have v := q.first
    split_ifs at this <;> omega

theorem Path.inPool {a b : V} (p : Path a b P) (vs : sites P = pool A) :
    a ∈ A ∧ b ∈ A := by
  constructor
  · by_contra n
    have := congrArg (visits a) vs
    have pos := p.first
    simp [n] at this; omega
  · by_contra n
    have := congrArg (visits b) vs
    have pos := p.last
    simp [n] at this; omega

/-- Two incident entries of each supplied cycle can be exposed at
    any chosen vertex. -/
theorem Hamilton.expose [Fintype V] (ham : Hamilton P) (n : 3 ≤ Fintype.card V) (x : V) :
    ∃ (d : Bool → V) (R : Tally V), Path (d true) (d false) R ∧
        sky V + P = R + pt x + bond x (d true) + bond x (d false) ∧
        P = (∑ b : Bool, bond x (d b)) + links R := by
  have v : 0 < visits x (sky V + P) := by simp
  have sz : 1 < order (sky V + P) := by rw [map_add,sky_order]; omega
  obtain ⟨a,b,R,r,eq⟩ := ham.2.vertex v sz
  let d : Bool → V := fun t => if t then a else b
  refine ⟨d,R,r,eq,?_⟩
  have h := congrArg links eq
  have e : links P = P := by simpa [ham.1] using split P
  simp only [map_add,sky_links,links_bond,links_pt,e,zero_add,add_zero] at h
  rw [h,Fintype.sum_bool]
  change links R + bond x a + bond x b = (bond x a + bond x b) + links R
  ac_rfl

theorem Hamilton.neighbours [Fintype V] [Fintype I] (x : V) (n : 3 ≤ Fintype.card V)
    {F : I → Tally V} (ham : ∀ i, Hamilton (F i)) (sim : Simple (∑ i, F i)) :
    ∃ d : I × Bool → V, Function.Injective d ∧
       (∀ p, d p ≠ x) ∧ ∀ p, ∃ E, F p.1 = bond x (d p) + E := by
  have each : ∀ i, ∃ (d : Bool → V) (R : Tally V),
      F i = (∑ b, bond x (d b)) + R := by
    intro i
    obtain ⟨d,R,_,_,e⟩ := (ham i).expose n x
    exact ⟨d,_,e⟩
  choose d R h using each
  let f : I × Bool → V := fun p => d p.1 p.2
  have e : ∑ i, F i = (∑ p : I × Bool, bond x (f p)) + ∑ i, R i := by
    rw [Fintype.sum_prod_type,← sum_add_distrib]
    apply sum_congr rfl
    intro i _; exact h i
  rw [e] at sim
  obtain ⟨ne,inj⟩ := sim.star
  refine ⟨f,fun a b eq => inj (mem_univ a) (mem_univ b) eq,fun p => ne p (mem_univ p),?_⟩
  rintro ⟨i,b⟩
  rw [h i,← add_sum_erase _ _ (mem_univ b),add_assoc]
  exact ⟨_,rfl⟩

theorem order_lower [Fintype V] [Fintype I] (n : 3 ≤ Fintype.card V)
    {F : I → Tally V} (ham : ∀ i, Hamilton (F i)) (sim : Simple (∑ i, F i)) :
    2 * Fintype.card I + 1 ≤ Fintype.card V := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < (univ : Finset V).card by rw [card_univ]; omega)
  obtain ⟨d,inj,off,_⟩ := Hamilton.neighbours x n ham sim
  let f : Option (I × Bool) → V := fun a => a.elim x d
  have u : Function.Injective f := by
    rintro (_|a) (_|b) he
    · rfl
    · exact False.elim (off b he.symm)
    · exact False.elim (off a he)
    · exact congrArg some (inj he)
  have := Fintype.card_le_of_injective f u
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool] at this
  omega

end
end Bermond
end Chapter09

/- 10. Cutting a block on a cycle -/
section Chapter10
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section
/- Cutting consecutive columns from one supplied cycle. -/
variable {V A : Type} {k : ℕ}

theorem snoc_sum [AddCommMonoid A] (f : Fin (k+1) → A) :
    ∑ i, f i = f (Fin.last k) + ∑ i : Fin k, f i.castSucc := by
  let g : Option (Fin k) → Fin (k+1) := fun i => i.elim (Fin.last k) Fin.castSucc
  have sur : Function.Surjective g := by
    intro x
    induction x using Fin.lastCases with
    | last => exact ⟨none,rfl⟩
    | cast i => exact ⟨some i,rfl⟩
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨sur,by rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]⟩)
  rw [← e.sum_comp f,Fintype.sum_option]
  rfl

variable [Fintype V] {C : Tally V}

/-- The main cycle is the link uv, a path R from v to w, and a
    return through the reserved columns. The latter is stored from
    u to w in order of increasing row index. -/
structure Block (C : Tally V) (k : ℕ) where
  Y : Finset V
  u : V
  v : V
  w : V
  R : Tally V
  L : Tally V
  tail : Fin k → V
  uIn : u ∈ Y
  length : 3 ≤ Y.card
  size : Y.card + k = Fintype.card V
  path : Path v w R
  pts : sites R = pool (Y.erase u)
  wire : Wire u w L
  inside : sites L = pool Yᶜ
  tails : ∑ i, pt (tail i) = pool Yᶜ
  edges : C = links R + bond u v + links L
  skip : ∀ i, ∃ z ∈ insert u (Cells.earlier tail i), 0 < uses (tail i) z C
  exit : ∃ z ∈ insert u (univ.image tail), 0 < uses w z C
  enter : 0 < k → ∃ z ∈ Yᶜ, 0 < uses u z C

omit [Fintype V] in
theorem bond_symmetry (x y i j : V) : uses x y (bond i j) = uses y x (bond i j) := by
  simp only [use_bond,and_comm]
  exact Nat.add_comm _ _

omit [Fintype V] in
theorem Path.symmetry {a b : V} {P : Tally V} (p : Path a b P) (x y : V) :
    uses x y P = uses y x P := by
  induction p with
  | one => rfl
  | step _ v ih =>
    rw [map_add,map_add,map_add,map_add,ih,bond_symmetry x y,use_pt,use_pt]

omit [Fintype V] in
theorem Circuit.symmetry {P : Tally V} (r : Circuit P) (x y : V) :
    uses x y P = uses y x P := by
  obtain ⟨i,j,Q,p,e⟩ := r
  rw [e,map_add,map_add,bond_symmetry x y,p.symmetry x y]

namespace Block
variable (B : Block C k)

theorem vIn : B.v ∈ B.Y := (mem_erase.mp (B.path.inPool B.pts).1).2
theorem wIn : B.w ∈ B.Y := (mem_erase.mp (B.path.inPool B.pts).2).2
theorem vu : B.v ≠ B.u := (mem_erase.mp (B.path.inPool B.pts).1).1
theorem wu : B.w ≠ B.u := (mem_erase.mp (B.path.inPool B.pts).2).1
theorem vw : B.v ≠ B.w := by
  have len := B.length
  exact B.path.endsOff B.pts (by rw [card_erase_of_mem B.uIn]; omega)

theorem start (p : Hamilton C) (n : 3 ≤ Fintype.card V) : Nonempty (Block C 0) := by
  obtain ⟨u,_⟩ := card_pos.mp (show 0 < (univ : Finset V).card by rw [card_univ]; omega)
  obtain ⟨d,R,r,e,ver⟩ := p.expose n u
  have eq : C = links R + bond u (d true) + bond u (d false) := by
    rw [ver,Fintype.sum_bool]; ac_rfl
  have pts : sites R = pool (univ.erase u) := by
    apply add_right_cancel (b := pt u)
    have h := congrArg sites e
    simp [p.1] at h
    rw [pool_erase (mem_univ _),pool_univ,h]
  refine ⟨⟨univ,u,d true,d false,R,bond u (d false),Fin.elim0,mem_univ _,
    by simpa using n,by simp,r,pts,Wire.bare _ _,by simp,by simp,
    by rw [links_bond];exact eq,fun i => Fin.elim0 i,?_,fun h => by omega⟩⟩
  refine ⟨u,mem_insert_self _ _,?_⟩
  rw [eq,map_add,flip u (d false)]
  have := use_same (d false) u; omega

theorem grow (ham : Hamilton C) (len : 4 ≤ B.Y.card) : Nonempty (Block C (k+1)) := by
  obtain ⟨a,T,p,eq⟩ := B.path.peel.resolve_left (fun h => B.vw h.1.symm)
  let Y' := B.Y.erase B.w
  have wu := B.wu
  have hu : B.u ∈ Y' := mem_erase.mpr ⟨Ne.symm wu,B.uIn⟩
  have pts : sites T = pool (Y'.erase B.u) := by
    have swap : Y'.erase B.u = (B.Y.erase B.u).erase B.w := by
      ext z; simp only [Y',mem_erase]; exact and_left_comm
    apply add_right_cancel (b := pt B.w)
    rw [swap,pool_erase (mem_erase.mpr ⟨wu,B.wIn⟩),← B.pts,eq]
    simp
  let tail : Fin (k+1) → V := Fin.lastCases B.w B.tail
  have left : ∀ i : Fin k, tail i.castSucc = B.tail i := fun i => Fin.lastCases_castSucc i
  have last : tail (Fin.last k) = B.w := Fin.lastCases_last
  have tc : (∑ i, pt (tail i)) = pool Y'ᶜ := by
    rw [snoc_sum,show Y'ᶜ = insert B.w B.Yᶜ from compl_erase,
        pool_insert (by simpa using B.wIn),last]
    simp only [left,B.tails]
  let L' := B.L + pt B.w + bond B.w a
  have ins : sites L' = pool Y'ᶜ := by
    rw [show Y'ᶜ = insert B.w B.Yᶜ from compl_erase,pool_insert (by simpa using B.wIn)]
    simp [L',B.inside,add_comm]
  have sides : C = links T + bond B.u B.v + links L' := by
    refine B.edges.trans ?_
    rw [eq]
    simp only [L',map_add,links_bond,links_pt,add_zero,flip a B.w]
    ac_rfl
  have sz : Y'.card = B.Y.card - 1 := card_erase_of_mem B.wIn
  have old := B.size
  refine ⟨⟨Y',B.u,B.v,a,T,L',tail,hu,by omega,by omega,p,pts,
        B.wire.join (Wire.bare B.w a),ins,tc,sides,?_,?_,?_⟩⟩
  · intro j
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨z,hz,nz⟩ := B.exit
      rw [last]
      refine ⟨z,?_,nz⟩
      rcases mem_insert.mp hz with e|m
      · exact mem_insert.mpr (.inl e)
      obtain ⟨i,_,e⟩ := mem_image.mp m
      exact mem_insert.mpr (.inr (mem_image.mpr
        ⟨i.castSucc,mem_filter.mpr ⟨mem_univ _,i.isLt⟩,(left i).trans e⟩))
    | cast j =>
      obtain ⟨z,hz,nz⟩ := B.skip j
      rw [left]
      refine ⟨z,?_,nz⟩
      rcases mem_insert.mp hz with e|m
      · exact mem_insert.mpr (.inl e)
      obtain ⟨i,mi,e⟩ := mem_image.mp m
      exact mem_insert.mpr (.inr (mem_image.mpr
        ⟨i.castSucc,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mi).2⟩,(left i).trans e⟩))
  · refine ⟨B.w,mem_insert.mpr (.inr (mem_image.mpr
      ⟨Fin.last k,mem_univ _,last⟩)),?_⟩
    have q := congrArg (uses a B.w) B.edges
    rw [eq] at q
    simp only [map_add,uses_links] at q
    have := use_same a B.w; omega
  · intro _
    rw [show Y'ᶜ = insert B.w B.Yᶜ from compl_erase]
    by_cases h : 0 < k
    · obtain ⟨z,m,e⟩ := B.enter h
      exact ⟨z,mem_insert_of_mem m,e⟩
    · obtain ⟨z,m,e⟩ := B.exit
      have ez : z = B.u := by
        rcases mem_insert.mp m with t|t
        · exact t
        obtain ⟨i,_,_⟩ := mem_image.mp t
        have hi := i.isLt
        omega
      refine ⟨B.w,mem_insert_self _ _,?_⟩
      rw [ez] at e
      have t := ham.2.symmetry B.w B.u
      simp only [map_add,sky_uses,zero_add] at t
      rwa [← t]

end Block

namespace Block
theorem exists_block (p : Hamilton C) (len : 3+k ≤ Fintype.card V) :
    Nonempty (Block C k) := by
  induction k with
  | zero => exact start p len
  | succ k ih =>
    obtain ⟨B⟩ := ih (by omega)
    have h := B.size
    exact B.grow p (by omega)
end Block

end
end Bermond
end Chapter10

/- 11. Integrating the ordered selection -/
section Chapter11
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section
/- Integration of the array theorem with a supplied decomposition.
   Non-main cycles can be reindexed by the row choosing them. -/
variable {V : Type} [Fintype V] {k : ℕ} {H : Tally V}

structure Selection (H : Tally V) (k : ℕ) where
  C : Tally V
  main : Hamilton C
  block : Block C k
  dest : Fin k → V
  rest : Fin k → Tally V
  simple : Simple H
  large : 2 * (k+1) + 1 ≤ Fintype.card V
  other : ∀ i, Hamilton (rest i + bond (block.tail i) (dest i))
  total : H = C + ∑ i, (rest i + bond (block.tail i) (dest i))
  inject : Function.Injective dest
  forbid : ∀ i, dest i ≠ block.u ∧ dest i ≠ block.v
  later : ∀ i j, dest i = block.tail j → i.val < j.val

namespace Selection

theorem make (n : 3 ≤ Fintype.card V) (sim : Simple H) (dec : Splits H (k+1)) :
    Nonempty (Selection H k) := by
  have large : 2 * (k+1) + 1 ≤ Fintype.card V := by
    obtain ⟨G,all,e⟩ := dec
    have := order_lower n all (by rwa [e])
    rwa [Fintype.card_fin] at this
  obtain ⟨C,R,eq,main,F,other,sum⟩ := splitStep dec
  have simple : Simple (C + ∑ i, F i) := by rw [sum,← eq]; exact sim
  obtain ⟨B⟩ := Block.exists_block (k := k) main (by omega)
  have each := fun i => Hamilton.neighbours (B.tail i) n other simple.right
  choose nbr inj off edges using each
  have skip : ∀ i, B.u = B.v ∨
      ∃ z ∈ insert B.u (Cells.earlier B.tail i), ∀ p, nbr i p ≠ z := by
    intro i
    obtain ⟨z,m,hit⟩ := B.skip i
    refine .inr ⟨z,m,?_⟩
    intro p he
    have none := simple.exclusive hit
    rw [map_sum] at none
    have low : uses (B.tail i) z (F p.1) ≤ ∑ j, uses (B.tail i) z (F j) :=
      sum_hit (f := fun j => uses (B.tail i) z (F j)) (mem_univ p.1)
    obtain ⟨D,t⟩ := edges i p
    rw [t,he,map_add] at low
    have := use_same (B.tail i) z; omega
  obtain ⟨pick,bij,one,avoid,ord⟩ := Cells.ordered (Fintype.card_fin k) B.tail nbr inj off B.u B.v skip
  let d := fun i => nbr i (pick i)
  let f := fun i => (pick i).1
  have get : ∀ i, ∃ E, F (f i) = E + bond (B.tail i) (d i) := by
    intro i
    obtain ⟨E,h⟩ := edges i (pick i)
    exact ⟨E,h.trans (add_comm _ _)⟩
  choose E showE using get
  refine ⟨⟨C,main,B,d,E,sim,large,?_,?_,one,avoid,ord⟩⟩
  · intro i
    rw [← showE i]
    exact other _
  · rw [eq,← sum]
    congr 1
    have h := (Equiv.ofBijective f bij).sum_comp F
    exact h.symm.trans (sum_congr rfl fun i _ => showE i)

variable (s : Selection H k)

abbrev src := s.block.tail
abbrev Y := s.block.Y
abbrev X := s.Yᶜ
abbrev u := s.block.u
abbrev v := s.block.v
abbrev w := s.block.w
abbrev arc (i : Fin k) := bond (s.src i) (s.dest i)
abbrev cycle (i : Fin k) := s.rest i + s.arc i
def marked := ∑ i, s.arc i

theorem total' : H = s.C + ∑ i, s.cycle i := s.total
theorem total'' : H = s.C + (∑ i, s.rest i) + s.marked := by
  refine s.total.trans ?_
  rw [sum_add_distrib,← add_assoc]
  rfl

theorem path (i : Fin k) : Path (s.src i) (s.dest i) (sky V + s.rest i) := by
  apply Circuit.cut
  rw [add_assoc]
  exact (s.other i).2

theorem bare (i : Fin k) : sites (s.rest i) = 0 := by
  have := (s.other i).1
  rwa [map_add,sites_bond,add_zero] at this

theorem src_sum : ∑ i, pt (s.src i) = pool s.X := s.block.tails
theorem src_inj : Function.Injective s.src := by
  intro i j e
  have h : (∑ t, pt (s.src t)) + 0 = pool s.X := by rw [add_zero,s.src_sum]
  exact point_sum_inj h (mem_univ i) (mem_univ j) e

theorem src_image : univ.image s.src = s.X := by
  apply pool_inj
  exact (pool_image univ (s.src_inj.injOn)).trans s.src_sum

theorem src_in (i : Fin k) : s.src i ∈ s.X := by
  have h : s.src i ∈ univ.image s.src := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  rwa [s.src_image] at h

theorem src_out (i : Fin k) : s.src i ∉ s.Y := mem_compl.mp (s.src_in i)

theorem tail_neq (i : Fin k) : s.src i ≠ s.dest i := by
  intro h; exact Nat.lt_irrefl _ (s.later i i h.symm)

theorem dest_still {i j : Fin k} (h : j.val ≤ i.val) : s.dest i ≠ s.src j := by
  intro e; have := s.later i j e; omega

theorem src_u (i : Fin k) : s.src i ≠ s.u := by
  intro h; exact s.src_out i (h.symm ▸ s.block.uIn)
theorem src_v (i : Fin k) : s.src i ≠ s.v := by
  intro h; exact s.src_out i (h.symm ▸ s.block.vIn)

def heads := univ.image s.dest
theorem heads_sum : ∑ i, pt (s.dest i) = pool s.heads :=
  (pool_image univ (s.inject.injOn)).symm

theorem heads_u : s.u ∉ s.heads := by
  intro h
  obtain ⟨i,_,e⟩ := mem_image.mp h
  exact (s.forbid i).1 e
theorem heads_v : s.v ∉ s.heads := by
  intro h
  obtain ⟨i,_,e⟩ := mem_image.mp h
  exact (s.forbid i).2 e

theorem Xcard : s.X.card = k := by
  have e := congrArg order s.src_sum
  simpa [map_sum] using e.symm

end Selection

end
end Bermond
end Chapter11

/- 12. Endpoint transport on the selected paths -/
section Chapter12
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section
/- The non-main selected edges are inserted in reverse order. A turn
   at an endpoint is moved past the newly appended edge. -/
variable {V M : Type} {S T P Q : Tally V} {x y : V}

theorem Routes.pull (h : Routes S T P) (pos : 0 < visits x T) :
    ∃ a A B U W, Path a x A ∧ Routes U W B ∧
       S = U + pt a ∧ T = W + pt x ∧ P = B + A := by
  induction h with
  | none => simp at pos
  | @path a b P p =>
    by_cases e : b = x
    · subst b
      exact ⟨a,P,0,0,0,p,.none,by simp,by simp,by simp⟩
    · simp [e] at pos
  | @add A B C D L R p q ih jh =>
    by_cases hit : 0 < visits x B
    · obtain ⟨a,F,G,U,W,r,h,u,w,e⟩ := ih hit
      exact ⟨a,F,G+R,U+C,W+D,r,h.add q,by rw [u]; ac_rfl,
        by rw [w]; ac_rfl,by rw [e]; ac_rfl⟩
    · rw [map_add] at pos
      obtain ⟨a,F,G,U,W,r,h,u,w,e⟩ := jh (by omega)
      exact ⟨a,F,L+G,A+U,B+W,r,p.add h,by rw [u]; ac_rfl,
        by rw [w]; ac_rfl,by rw [e]; ac_rfl⟩

theorem Routes.extend (h : Routes S (T + pt x) P) (y : V) :
    Routes S (T + pt y) (P + pt y + bond y x) := by
  obtain ⟨a,A,B,U,W,q,r,e,f,g⟩ := h.pull (x:=x) (by simp)
  have := add_right_cancel f
  subst T; subst S; subst P
  rw [flip y x]
  convert r.add (.path (q.step y)) using 1
  ac_rfl

/-- S is the initial set. The third tally excludes the initial vertices. -/
inductive Grow (S : Tally V) : Tally V → Tally V → Prop
  | start : Grow S S 0
  | move {T P : Tally V} {x : V} (h : Grow S (T + pt x) P) (y : V) :
      Grow S (T + pt y) (P + pt y + bond y x)

theorem Grow.routes (h : Grow S T P) (start : Routes S S S) : Routes S T (S + P) := by
  induction h with
  | start => rwa [add_zero]
  | move _ y ih =>
    rw [← add_assoc,← add_assoc]
    exact ih.extend y

theorem turnStep (a b : M) (x y : V) :
    Patch (cross a b (pt x))
      (layer a (pt y + bond y x) + layer b (pt y + bond y x) + cross a b (pt y)) := by
  have p := ((Wire.bare (a,x) (a,y)).join (Wire.bare (a,y) (b,y))).join
    (Wire.bare (b,y) (b,x))
  simp only [map_add,layer_pt,layer_bond,cross_pt]
  rw [flip (a,y) (a,x)]
  convert p.patch using 1
  ac_rfl

theorem Grow.turn (h : Grow S T P) (a b : M) :
    Patch (cross a b S) (layer a P + layer b P + cross a b T) := by
  induction h with
  | start => simp only [map_zero,add_zero,zero_add]; exact Patch.refl _
  | @move T P x _ y ih =>
    rw [map_add,← add_assoc] at ih
    refine ih.trans ?_
    have next := (Patch.refl (layer a P + layer b P + cross a b T)).add (turnStep a b x y)
    simp only [map_add] at next ⊢
    convert next using 1
    ac_rfl

namespace Selection
variable [Fintype V] {k : ℕ} {H : Tally V} (s : Selection H k)

def regular := (s.Y.erase s.u).erase s.v

theorem regular_total : pool s.regular + pt s.v + pt s.u = pool s.Y := by
  rw [regular,pool_erase (mem_erase.mpr ⟨s.block.vu,s.block.vIn⟩),pool_erase s.block.uIn]

theorem outside (i : Fin k) (h : s.dest i ∈ s.Y) : s.dest i ∈ s.regular :=
  mem_erase.mpr ⟨(s.forbid i).2,mem_erase.mpr ⟨(s.forbid i).1,h⟩⟩

theorem destination {R : Finset (Fin k)} {i : Fin k} (out : i ∉ R)
    (later : ∀ j, i.val < j.val → j ∈ R) {T : Tally V}
    (eq : T + (∑ j ∈ R, pt (s.dest j)) = pool s.regular + ∑ j ∈ R, pt (s.src j)) :
    0 < visits (s.dest i) T := by
  have zero : visits (s.dest i) (∑ j ∈ R, pt (s.dest j)) = 0 := by
    rw [map_sum]; apply sum_eq_zero
    intro j hj
    have ne : s.dest j ≠ s.dest i := fun e => out (s.inject e ▸ hj)
    simp [ne]
  have e := congrArg (visits (s.dest i)) eq
  rw [map_add,zero,add_zero,map_add] at e
  rw [e]
  by_cases y : s.dest i ∈ s.Y
  · rw [pool_visits,ite_eq_left (s.outside i y)]
    omega
  · have x : s.dest i ∈ s.X := mem_compl.mpr y
    rw [← s.src_image] at x
    obtain ⟨j,_,he⟩ := mem_image.mp x
    have m := later j (s.later i j he.symm)
    rw [map_sum,← add_sum_erase _ _ m,he]
    simp

theorem growRows (R : Finset (Fin k)) (upper : ∀ i ∈ R, ∀ j, i.val < j.val → j ∈ R) :
    ∃ T, Grow (pool s.regular) T ((∑ j ∈ R, pt (s.src j)) + ∑ j ∈ R, s.arc j) ∧
      T + (∑ j ∈ R, pt (s.dest j)) = pool s.regular + ∑ j ∈ R, pt (s.src j) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hn : R.Nonempty
    · obtain ⟨i,hi,least⟩ := exists_min_image R Fin.val hn
      let tail := R.erase i
      have all : ∀ j, i.val < j.val → j ∈ tail := fun j h =>
        mem_erase.mpr ⟨fun e => by subst j; omega,upper i hi j h⟩
      have up : ∀ l ∈ tail, ∀ j, l.val < j.val → j ∈ tail := by
        intro l hl j h
        have := least _ (mem_erase.mp hl).2
        exact all j (by omega)
      obtain ⟨T,gr,eq⟩ := ih tail (erase_ssubset hi) up
      have pos := s.destination (notMem_erase i R) all eq
      obtain ⟨_,_,_,_,W,_,_,_,e,_⟩ :=
        (gr.routes (Routes.isolates s.regular)).pull pos
      rw [e] at gr eq
      rw [← add_sum_erase R (fun j => pt (s.src j)) hi,
          ← add_sum_erase R s.arc hi,← add_sum_erase R (fun j => pt (s.dest j)) hi]
      refine ⟨W+pt (s.src i),?_,?_⟩
      · convert gr.move (s.src i) using 1
        unfold arc; ac_rfl
      · change W + pt (s.src i) + (pt (s.dest i) + (∑ j ∈ tail, pt (s.dest j))) =
          pool s.regular + (pt (s.src i) + ∑ j ∈ tail, pt (s.src j))
        calc
          _ = W + pt (s.dest i) + (∑ j ∈ tail, pt (s.dest j)) + pt (s.src i) := by ac_rfl
          _ = _ := by rw [eq]; ac_rfl
    · have e := not_nonempty_iff_eq_empty.mp hn
      subst R
      simp only [sum_empty,add_zero]
      exact ⟨_,Grow.start,rfl⟩

theorem growAll :
    ∃ T, Grow (pool s.regular) T (pool s.X + s.marked) ∧
      T + pool s.heads + pt s.v + pt s.u = sky V := by
  obtain ⟨T,g,e⟩ := s.growRows univ (fun _ _ _ _ => mem_univ _)
  rw [s.src_sum] at g e
  rw [s.heads_sum] at e
  refine ⟨T,g,?_⟩
  rw [e]
  calc
    _ = pool s.X + (pool s.regular + pt s.v + pt s.u) := by ac_rfl
    _ = _ := by rw [s.regular_total]; exact pool_compl s.Y

end Selection

/-- Index the two remaining circuits and the k supplied ones. -/
abbrev Owners (k : ℕ) := Option (Option (Fin k))

def distribute {k : ℕ} {W : Type} (r b : W) (f : Fin k → W) : Owners k → W
  | none => r
  | some none => b
  | some (some i) => f i

theorem distribute_sum {k : ℕ} {W : Type} [AddCommMonoid W] (r b : W) (f : Fin k → W) :
    ∑ i, distribute r b f i = r + (b + ∑ i, f i) := by
  rw [Fintype.sum_option,Fintype.sum_option]; rfl

theorem cardOwners (k : ℕ) : Fintype.card (Owners k) = k+2 := by
  rw [Fintype.card_option,Fintype.card_option,Fintype.card_fin]

namespace Selection
variable [Fintype V] {k : ℕ} {H : Tally V} (s : Selection H k)

def redStarts := pool (s.Y.erase s.u)
def evenSites : Owners k → Tally V :=
  distribute s.redStarts (pt s.u) (fun i => pt (s.src i))

theorem redSites : s.redStarts + pt s.u = pool s.Y := pool_erase s.block.uIn

theorem special : pool s.regular + pt s.v = s.redStarts :=
  pool_erase (mem_erase.mpr ⟨s.block.vu,s.block.vIn⟩)

theorem siteSum : ∑ i, s.evenSites i = sky V := by
  rw [evenSites,distribute_sum,s.src_sum,← add_assoc,s.redSites,add_comm]
  exact pool_compl s.Y

theorem redRoute {T : Tally V}
    (g : Grow (pool s.regular) T (pool s.X + s.marked)) :
    Routes s.redStarts (T + pt s.u) (sky V + (s.marked + bond s.u s.v)) := by
  have p := g.routes (Routes.isolates s.regular)
  have q : Routes (pt s.v) (pt s.u) (pt s.v + bond s.v s.u + pt s.u) :=
    Routes.path (Path.one.step _)
  have eq := pool_compl s.Y
  change pool s.X + pool s.Y = sky V at eq
  have e : pool s.X + (pool s.regular + pt s.v + pt s.u) = sky V := by
    rw [s.regular_total,eq]
  rw [← s.special,← e,flip s.u s.v]
  convert p.add q using 1
  unfold pool
  ac_rfl

theorem marked_bare : sites s.marked = 0 := by simp [marked,arc,map_sum]

def blueRest := links s.block.R + links s.block.L

theorem useMain : s.C = s.blueRest + bond s.u s.v := by
  refine s.block.edges.trans ?_
  unfold blueRest u v; ac_rfl

theorem evenInsert : Insertion H s.evenSites := by
  obtain ⟨T,g,e⟩ := s.growAll
  let R := s.marked + bond s.u s.v
  refine ⟨distribute (T+pt s.u) (pt s.v) (fun i => pt (s.dest i)),
    distribute R s.blueRest s.rest,s.siteSum,?_,?_,?_⟩
  · rw [distribute_sum,s.heads_sum,← e]; ac_rfl
  · rw [distribute_sum]
    refine Eq.trans ?_ s.total''.symm
    have m := s.useMain
    dsimp only [R]
    calc
      _ = (s.blueRest + bond s.u s.v) + (∑ i, s.rest i) + s.marked := by ac_rfl
      _ = _ := congrArg (fun c => c + (∑ i, s.rest i) + s.marked) m.symm
  · rintro (_|(_|i))
    · exact ⟨by change sites R = 0; simp [R,s.marked_bare],s.redRoute g⟩
    · have h : Path s.u s.v (sky V + s.blueRest) := by
        apply Circuit.cut
        rw [add_assoc]
        have c := s.main.2
        rw [s.useMain] at c
        exact c
      exact ⟨by change sites s.blueRest = 0; simp [blueRest],.path h⟩
    · exact ⟨s.bare i,.path (s.path i)⟩

end Selection

end
end Bermond
end Chapter12

/- 13. Four-layer bookkeeping -/
section Chapter13
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section
/- Bookkeeping for a four-layer product. -/
namespace Four
variable {V : Type}
abbrev L := Fin 4
abbrev lift (i : L) : Tally V →+ Tally (L × V) := layer i
abbrev gate (i j : L) : Tally V →+ Tally (L × V) := cross i j
def pair (i j : L) : Tally V →+ Tally (L × V) := lift i + lift j
def quad : Tally V →+ Tally (L × V) := pair 0 1 + pair 2 3

theorem pair_eq (i j : L) (p : Tally V) : pair i j p = lift i p + lift j p := rfl
theorem quad_eq (p : Tally V) : quad p = pair 0 1 p + pair 2 3 p := rfl

theorem fourSum {A : Type} [AddCommMonoid A] (f : L → A) :
    ∑ i, f i = f 0 + f 1 + (f 2 + f 3) := by
  rw [snoc_sum,snoc_sum,snoc_sum,snoc_sum]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change f 3 + (f 2 + (f 1 + f 0)) = _
  ac_rfl

theorem quad_sky [Fintype V] : sky (L × V) = quad (sky V) := by
  rw [sky_prod,fourSum]; rfl

theorem quad_rows (P : Tally V) : rows L P = quad P := by
  rw [rows,fourSum]; rfl

@[simp] theorem pair_sites (i j : L) (P : Tally V) :
    sites (pair i j P) = pair i j (sites P) := by
  rw [pair_eq,map_add,pair_eq,layer_sites,layer_sites]
@[simp] theorem quad_sites (P : Tally V) : sites (quad P) = quad (sites P) := by
  rw [quad_eq,map_add,quad_eq,pair_sites,pair_sites]

/-- The links in the common path after cutting between layers 1 and 2. -/
def layerPath : Tally L := bond 0 1 + bond 2 3 + bond 3 0

theorem layer_path : Path 1 2 (sky L + layerPath) := by
  have p := (((Path.one (a := (1:L))).step 0).step 3).step 2
  rw [sky,fourSum,layerPath,flip (0:L) 1,flip (2:L) 3,flip (3:L) 0]
  convert p using 1
  ac_rfl

theorem product [Fintype V] (H : Tally V) :
    box layerPath H = quad H + gate 0 1 (sky V) + gate 2 3 (sky V) + gate 3 0 (sky V) := by
  rw [box,quad_rows,layerPath,col_add,col_add,col_bond,col_bond,col_bond]
  unfold gate; ac_rfl

/-- R is the path from v through the ordinary columns to w.
    D counts these columns, omitting v. Only the wrap edge wu
    is still to be expanded along the main cycle. -/
def Core (u v w : V) (R D : Tally V) : Prop :=
  ∃ r b : Tally (L × V), sites r = 0 ∧ sites b = 0 ∧
   r+b = quad (bond u v + links R) + gate 3 0 (pt u + sites R) +
        gate 0 1 (pt u + pt v) + gate 2 3 (pt u + pt v) ∧
   Circuit (quad (pt u + sites R) + r + gate 1 2 (sites R) +
     gate 2 3 D + pair 0 1 (bond w u)) ∧
   Circuit (quad (pt u + sites R) + b + gate 1 2 (pt u) +
     gate 0 1 D + pair 2 3 (bond w u))

end Four

end
end Bermond
end Chapter13

/- 14. The four-layer cores -/
section Chapter14
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {V : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
theorem base3 (u v w : V) :
    Core u v w (pt v + bond v w + pt w) (pt w) := by
  let r : Tally (L × V) :=
    gate 0 1 (pt u) +
    gate 2 3 (pt u) +
    pair 2 3 (bond u v) +
    gate 0 1 (pt v) +
    pair 0 3 (bond v w)
  let b : Tally (L × V) :=
    gate 3 0 (pt u) +
    pair 0 1 (bond u v) +
    gate 2 3 (pt v) +
    gate 3 0 (pt v) +
    pair 1 2 (bond v w) +
    gate 3 0 (pt w)
  refine ⟨r,b,by simp [r,gate],by simp [b,gate],?_,?_,?_⟩
  · simp only [r,b,quad_eq,pair_eq,gate,lift,map_add,layer_bond,cross_pt,
      sites_pt,sites_bond,links_pt,links_bond,add_zero,zero_add]
    abel
  · have c := ((((((((((((Path.one (a := ((0 : L), u))).step (1, u)).step (1, w)).step (2, w)).step
        (3, w)).step (3, v)).step (3, u)).step (2, u)).step
        (2, v)).step (1, v)).step (0, v)).step (0, w)).close
    simp only [r,quad_eq,pair_eq,gate,lift,map_add,layer_pt,layer_bond,cross_pt,
      sites_pt,sites_bond,add_zero]
    rw [flip ((1 : L), u) (1, w),
        flip ((3 : L), w) (3, v),
        flip ((3 : L), v) (3, u),
        flip ((3 : L), u) (2, u),
        flip ((2 : L), v) (1, v),
        flip ((1 : L), v) (0, v),
        flip ((0 : L), u) (0, w)] at c
    convert c using 1
    abel
  · have c := ((((((((((((Path.one (a := ((0 : L), u))).step (0, v)).step (3, v)).step (2, v)).step
        (2, w)).step (2, u)).step (1, u)).step (1, v)).step
        (1, w)).step (0, w)).step (3, w)).step (3, u)).close
    simp only [b,quad_eq,pair_eq,gate,lift,map_add,layer_pt,layer_bond,cross_pt,
      sites_pt,sites_bond,add_zero]
    rw [flip ((0 : L), v) (3, v),
        flip ((3 : L), v) (2, v),
        flip ((2 : L), u) (1, u),
        flip ((1 : L), w) (0, w),
        flip ((0 : L), w) (3, w),
        flip ((0 : L), u) (3, u)] at c
    convert c using 1
    abel

theorem base4 (u v p w : V) :
    Core u v w (pt v + bond v p + pt p + bond p w + pt w) (pt p + pt w) := by
  let r : Tally (L × V) :=
    gate 0 1 (pt u) +
    gate 2 3 (pt u) +
    pair 2 3 (bond u v) +
    gate 3 0 (pt v) +
    pair 0 1 (bond v p) +
    pair 0 3 (bond p w)
  let b : Tally (L × V) :=
    gate 3 0 (pt u) +
    pair 0 1 (bond u v) +
    gate 0 1 (pt v) +
    gate 2 3 (pt v) +
    pair 2 3 (bond v p) +
    gate 3 0 (pt p) +
    pair 1 2 (bond p w) +
    gate 3 0 (pt w)
  refine ⟨r,b,by simp [r,gate],by simp [b,gate],?_,?_,?_⟩
  · simp only [r,b,quad_eq,pair_eq,gate,lift,map_add,layer_bond,cross_pt,
      sites_pt,sites_bond,links_pt,links_bond,add_zero,zero_add]
    abel
  · have c := ((((((((((((((((Path.one (a := ((0 : L), u))).step (1, u)).step (1, w)).step (2, w)).step
        (3, w)).step (3, p)).step (2, p)).step (1, p)).step
        (1, v)).step (2, v)).step (2, u)).step (3, u)).step
        (3, v)).step (0, v)).step (0, p)).step (0, w)).close
    simp only [r,quad_eq,pair_eq,gate,lift,map_add,layer_pt,layer_bond,cross_pt,
      sites_pt,sites_bond,add_zero]
    rw [flip ((1 : L), u) (1, w),
        flip ((3 : L), w) (3, p),
        flip ((3 : L), p) (2, p),
        flip ((2 : L), p) (1, p),
        flip ((1 : L), p) (1, v),
        flip ((2 : L), v) (2, u),
        flip ((0 : L), u) (0, w)] at c
    convert c using 1
    abel
  · have c := ((((((((((((((((Path.one (a := ((0 : L), u))).step (0, v)).step (1, v)).step (1, u)).step
        (2, u)).step (2, w)).step (2, p)).step (2, v)).step
        (3, v)).step (3, p)).step (0, p)).step (1, p)).step
        (1, w)).step (0, w)).step (3, w)).step (3, u)).close
    simp only [b,quad_eq,pair_eq,gate,lift,map_add,layer_pt,layer_bond,cross_pt,
      sites_pt,sites_bond,add_zero]
    rw [flip ((1 : L), v) (1, u),
        flip ((2 : L), u) (2, w),
        flip ((2 : L), w) (2, p),
        flip ((2 : L), p) (2, v),
        flip ((1 : L), w) (0, w),
        flip ((0 : L), w) (3, w),
        flip ((0 : L), u) (3, u)] at c
    convert c using 1
    abel

variable {u v w : V} {R D : Tally V}

theorem redTransfer (w u p q : V) :
    Patch (pair 0 1 (bond w u)) (
      quad (pt p + pt q) + pair 0 1 (bond w p) + pair 0 3 (bond p q) +
      gate 1 2 (pt p + pt q) + gate 2 3 (pt p + pt q) + pair 0 1 (bond q u)) := by
  let e (i : L) (a : V) (j : L) (b : V) := Wire.bare (i,a) (j,b)
  have f := ((e 0 w 0 p).join (e 0 p 0 q)).join (e 0 q 0 u)
  have g := ((((((e 1 w 1 p).join (e 1 p 2 p)).join (e 2 p 3 p)).join
    (e 3 p 3 q)).join (e 3 q 2 q)).join (e 2 q 1 q)).join (e 1 q 1 u)
  have patch := f.patch.add g.patch
  rw [flip ((3:L),q) (2,q),flip ((2:L),q) (1,q)] at patch
  simp only [quad_eq,pair_eq,gate,lift,map_add,layer_pt,layer_bond,cross_pt]
  convert patch using 1
  abel

theorem blueTransfer (w u p q : V) :
    Patch (pair 2 3 (bond w u)) (
      quad (pt p + pt q) + pair 2 3 (bond w p) + pair 1 2 (bond p q) +
      gate 3 0 (pt p + pt q) + gate 0 1 (pt p + pt q) + pair 2 3 (bond q u)) := by
  let e (i : L) (a : V) (j : L) (b : V) := Wire.bare (i,a) (j,b)
  have f := ((e 2 w 2 p).join (e 2 p 2 q)).join (e 2 q 2 u)
  have g := ((((((e 3 w 3 p).join (e 3 p 0 p)).join (e 0 p 1 p)).join
    (e 1 p 1 q)).join (e 1 q 0 q)).join (e 0 q 3 q)).join (e 3 q 3 u)
  have patch := f.patch.add g.patch
  rw [flip ((1:L),q) (0,q),flip ((0:L),q) (3,q)] at patch
  simp only [quad_eq,pair_eq,gate,lift,map_add,layer_pt,layer_bond,cross_pt]
  convert patch using 1
  abel

theorem Core.more (h : Core u v w R D) (p q : V) :
    Core u v q (R + bond w p + pt p + bond p q + pt q) (D + pt p + pt q) := by
  obtain ⟨r,b,sr,sb,eq,red,blue⟩ := h
  let r' := pair 0 1 (bond w p) + pair 0 3 (bond p q)
  let b' := pair 2 3 (bond w p) + pair 1 2 (bond p q) + gate 3 0 (pt p + pt q)
  refine ⟨r+r',b+b',by simp [r',sr],by simp [b',sb,gate],?_,?_,?_⟩
  · rw [add_add_add_comm,eq]
    simp only [r',b',map_add,links_bond,links_pt,sites_pt,sites_bond,add_zero,
      quad_eq,pair_eq]
    abel
  · have t := redTransfer w u p q _ red
    dsimp only [r']
    simp only [map_add,sites_bond,sites_pt,add_zero] at t ⊢
    convert t using 1
    abel
  · have t := blueTransfer w u p q _ blue
    dsimp only [b']
    simp only [map_add,sites_bond,sites_pt,add_zero] at t ⊢
    convert t using 1
    abel

theorem core (p : Path v w R) (len : 2 ≤ order R)
    (pts : sites R = pt v + D) (u : V) : Core u v w R D := by
  have aux : ∀ n : ℕ, ∀ {w R D}, Path v w R → 2 ≤ order R → order R ≤ n →
      sites R = pt v + D → Core u v w R D := by
    intro n
    induction n with
    | zero => intro w R D _ l e; omega
    | succ n ih =>
      intro w R D path length h e
      rcases path.peel with ⟨_,eq⟩|⟨b,B,hb,eq⟩
      · simp [eq] at length
      subst R
      rcases hb.peel with ⟨bv,be⟩|⟨a,A,ha,be⟩
      · subst b; subst B
        simp only [map_add,sites_bond,sites_pt,add_zero] at e
        have d := add_left_cancel e
        rw [← d]
        exact base3 u v w
      subst B
      rcases ha.peel with ⟨av,ae⟩|⟨x,X,hx,ae⟩
      · subst a; subst A
        simp only [map_add,sites_bond,sites_pt,zero_add,add_assoc] at e
        rw [← add_left_cancel e]
        exact base4 u v b w
      have small : order A ≤ n := by simp at h; omega
      have lower : 2 ≤ order A := by have := hx.pos; rw [ae];simp;omega
      obtain ⟨D',sites'⟩ : ∃ T, sites A = pt v + T := by
        rcases ha.rev.peel with ⟨q1,q2⟩|⟨t,M,_,tq⟩
        · exact ⟨0,by rw [q2,sites_pt,q1,add_zero]⟩
        · exact ⟨sites M,by rw [tq,map_add,map_add,sites_bond,sites_pt,add_zero,add_comm]⟩
      have shorter := ih ha lower small sites'
      have finish : D = D' + pt b + pt w := by
        simp only [map_add,sites_bond,sites_pt,sites',zero_add,add_assoc] at e
        rw [add_assoc]
        exact (add_left_cancel e).symm
      rw [finish]
      exact shorter.more b w
  exact aux _ p len le_rfl pts

end Four

end
end Bermond
end Chapter14

/- 15. Even cycle factors -/
section Chapter15
set_option maxHeartbeats 1300000
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section
/- Assembly of the four-layer base. -/
variable {V M : Type} {P : Tally V} {x y : V}

theorem Wire.map (p : Wire x y P) (f : V → M) : Wire (f x) (f y) (push f P) := by
  unfold Wire at *
  simpa only [map_add,push_pt] using p.map f

open Four

theorem pairExpand (h : Wire x y P) (i j : L) : Patch (pair i j (bond x y)) (pair i j P) :=
  (h.map (fun v => (i,v))).patch.add (h.map (fun v => (j,v))).patch

theorem pairTurn {S T : Tally V} (h : Grow S T P) (i j : L) :
    Patch (gate i j S) (pair i j P + gate i j T) := h.turn i j

variable [Fintype V] {k : ℕ} {H : Tally V}

namespace Selection
variable (s : Selection H k)

def zig (i : Fin k) := quad (s.rest i) +
    gate 0 1 (pt (s.dest i)) + gate 2 3 (pt (s.dest i)) + gate 3 0 (pt (s.src i))

theorem zig_bare (i : Fin k) : sites (s.zig i) = 0 := by
  simp [zig,gate,s.bare]

theorem zig_total : (∑ i, s.zig i) =
    quad (∑ i, s.rest i) + gate 0 1 (pool s.heads) + gate 2 3 (pool s.heads) +
    gate 3 0 (pool s.X) := by
  simp only [zig,sum_add_distrib,← map_sum,s.src_sum,s.heads_sum]

theorem zig_circuit (i : Fin k) :
    Circuit (sky (L × V) + s.zig i + gate 1 2 (pt (s.src i))) := by
  have p := s.path i
  have q := (p.map (fun v => ((0:L),v))).concat (p.rev.map (fun v => ((1:L),v)))
  have r := (p.map (fun v => ((2:L),v))).concat (p.rev.map (fun v => ((3:L),v)))
  have c := (q.concat r).close
  rw [flip ((0:L),s.src i) (3,s.src i)] at c
  rw [quad_sky,zig]
  simp only [quad_eq,pair_eq,gate,lift,layer,cross_pt,map_add] at c ⊢
  convert c using 1
  abel

theorem wholeY : pt s.u + sites s.block.R = pool s.Y := by
  rw [s.block.pts,add_comm]
  exact s.redSites

theorem frameCore : Core s.u s.v s.w s.block.R (pool s.regular) := by
  have lo : 2 ≤ order s.block.R := by
    have := s.block.length
    rw [← order_sites,s.block.pts,pool_order,card_erase_of_mem s.block.uIn]
    omega
  have pts : sites s.block.R = pt s.v + pool s.regular := by
    rw [add_comm,s.special]; exact s.block.pts
  exact core s.block.path lo pts _

def carrier (i j a b : L) (r : Tally (L × V)) (T : Tally V) :=
  r + pair i j s.marked + gate i j T + pair a b (links s.block.L)

theorem carrier_bare (i j a b : L) (r : Tally (L × V)) (T : Tally V) (hr : sites r = 0) :
    sites (s.carrier i j a b r T) = 0 := by
  simp [carrier,hr,s.marked_bare,gate]

theorem join_carrier (i j a b : L) (r : Tally (L × V)) (T cut : Tally V)
    (turn : Grow (pool s.regular) T (pool s.X + s.marked))
    (pairs : ∀ F : Tally V, pair i j F + pair a b F = quad F)
    (h : Circuit (quad (pt s.u + sites s.block.R) + r + gate 1 2 cut +
      gate i j (pool s.regular) + pair a b (bond s.w s.u))) :
    Circuit (sky (L × V) + s.carrier i j a b r T + gate 1 2 cut) := by
  rw [s.wholeY,add_assoc] at h
  have pat := (pairTurn turn i j).add (pairExpand s.block.wire.rev a b)
  have c := pat _ h
  have splitL : s.block.L = pool s.X + links s.block.L :=
    (split s.block.L).symm.trans (congrArg (· + links s.block.L) s.block.inside)
  rw [splitL,map_add (pair a b),map_add (pair i j)] at c
  have sk : quad (sky V) = pair i j (pool s.X) + pair a b (pool s.X) + quad (pool s.Y) := by
    rw [pairs,← map_add,pool_compl]
  rw [quad_sky,sk,carrier]
  convert c using 1
  abel
end Selection

namespace Selection
variable (s : Selection H k)

theorem combined (r b : Tally (L × V)) (T : Tally V)
    (ends : T + pool s.heads + pt s.v + pt s.u = sky V)
    (total : r+b = quad (bond s.u s.v + links s.block.R) +
       gate 3 0 (pt s.u + sites s.block.R) + gate 0 1 (pt s.u + pt s.v) +
       gate 2 3 (pt s.u + pt s.v)) :
    s.carrier 2 3 0 1 r T + (s.carrier 0 1 2 3 b T + ∑ i, s.zig i) =
      box layerPath H := by
  have edges : (bond s.u s.v + links s.block.R) + links s.block.L +
        s.marked + (∑ i, s.rest i) = H := by
    refine Eq.trans ?_ s.total''.symm
    rw [add_comm (bond s.u s.v),← s.block.edges,add_right_comm]
  have qall : quad H = quad (bond s.u s.v + links s.block.R) +
      quad (links s.block.L) + quad s.marked + quad (∑ i, s.rest i) := by
    rw [← map_add,← map_add,← map_add,edges]
  have overY : gate 3 0 (sky V) = gate 3 0 (pool s.X) + gate 3 0 (pool s.Y) := by
    rw [← map_add,pool_compl]
  have overT : ∀ i j : L, gate i j (sky V) =
      gate i j T + gate i j (pool s.heads) + gate i j (pt s.u + pt s.v) := by
    intro i j
    rw [← map_add,← map_add,add_comm (pt s.u),← add_assoc,ends]
  rw [s.wholeY] at total
  rw [product,qall,overY,overT 0 1,overT 2 3,s.zig_total]
  unfold carrier
  have extra := congrArg (fun z => z + pair 2 3 s.marked + gate 2 3 T +
    pair 0 1 (links s.block.L) + pair 0 1 s.marked + gate 0 1 T +
    pair 2 3 (links s.block.L) + quad (∑ i, s.rest i) + gate 0 1 (pool s.heads) +
    gate 2 3 (pool s.heads) + gate 3 0 (pool s.X)) total
  simp only [quad_eq] at extra ⊢
  exact (by convert extra using 1 <;> abel)

theorem fourLayout : Layout 4 H s.evenSites := by
  obtain ⟨r,b,sr,sb,total,red,blue⟩ := s.frameCore
  obtain ⟨T,turn,ends⟩ := s.growAll
  let R := s.carrier 2 3 0 1 r T
  let B := s.carrier 0 1 2 3 b T
  refine ⟨L,inferInstance,Fintype.card_fin _,1,2,layerPath,
       by simp [layerPath],layer_path,distribute R B s.zig,?_,?_⟩
  · rw [distribute_sum]
    exact s.combined r b T ends total
  · rintro (_|(_|i))
    · refine ⟨s.carrier_bare _ _ _ _ _ _ sr,?_⟩
      have eq : sites s.block.R = s.redStarts := s.block.pts
      have good := s.join_carrier 2 3 0 1 r T (sites s.block.R) turn
        (fun F => by rw [quad_eq,add_comm]) red
      change Circuit (sky (L × V) + R + gate 1 2 s.redStarts)
      rw [← eq]; exact good
    · exact ⟨s.carrier_bare _ _ _ _ _ _ sb,
        s.join_carrier 0 1 2 3 b T (pt s.u) turn (fun _ => rfl) blue⟩
    · exact ⟨s.zig_bare i,s.zig_circuit i⟩
end Selection

theorem evenBase : BaseCase 4 := by
  intro V fin n H k sim dec
  obtain ⟨s⟩ := Selection.make n sim dec
  exact ⟨Owners k,inferInstance,s.evenSites,cardOwners k,s.fourLayout,s.evenInsert⟩

/-- No additional restriction on the rank or order of the second factor. -/
theorem even_cycle {C : Tally M} [Fintype M] (n : 3 ≤ Fintype.card V)
    (len : 3 ≤ Fintype.card M) (parity : Fintype.card M % 2 = 0)
    (cycle : Hamilton C) (simple : Simple H) (dec : Splits H (k+1)) :
    Splits (box C H) (k+2) :=
  fromBase evenBase n simple dec cycle ((Fintype.card M - 4) / 2) (by omega)

end
end Bermond
end Chapter15

/- 16. Routing an opening -/
section Chapter16
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section
/- The incidence lemma is converted to equalities of arbitrary finite
   sums, including the edge and endpoint sums used in the application. -/
variable {V I A : Type}

theorem distinct_of_nodup {l : List I} (h : l.Nodup) : Opening.Distinct l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    exact ⟨u,ih v⟩

theorem sum_trade [AddCommMonoid A] {f g : I → V} {s : Finset I} {x y : V}
    (a : Set.InjOn f ↑s) (b : Set.InjOn g ↑s)
    (out : ∀ i ∈ s, f i ≠ x) (away : ∀ i ∈ s, g i ≠ y)
    (same : ∀ z, (z=x ∨ ∃ i ∈ s, f i = z) ↔ (z=y ∨ ∃ i ∈ s, g i = z))
    (w : V → A) :
    w x + ∑ i ∈ s, w (f i) = w y + ∑ i ∈ s, w (g i) := by
  have nx : x ∉ s.image f := by
    intro h; obtain ⟨i,m,e⟩ := mem_image.mp h; exact out i m e
  have ny : y ∉ s.image g := by
    intro h; obtain ⟨i,m,e⟩ := mem_image.mp h; exact away i m e
  have eq : insert x (s.image f) = insert y (s.image g) := by
    ext z; simp only [mem_insert,mem_image]; exact same z
  have h := congrArg (fun t => ∑ i ∈ t, w i) eq

  rw [sum_insert nx,sum_insert ny,sum_image (fun _ m _ n e => a m n e),
      sum_image (fun _ m _ n e => b m n e)] at h
  exact h

theorem endpointChange [Fintype I] {d : Opening.Data V I} {x y : V}
    (ok : d.Success x y) :
    pt y + (∑ i, pt (d.far i)) = pt x + ∑ i, pt (d.afterFar x i) := by
  apply sum_trade
  · intro i _ j _ e; exact d.farUnique e
  · intro i _ j _ e; exact ok.farDistinct trivial trivial e
  · exact fun i _ => ok.newFree i
  · exact fun i _ => ok.noOldAtStart i
  · intro z; simpa [Opening.Hits] using ok.endpoints z

theorem incidenceChange [Fintype I] {d : Opening.Data V I} {x y : V}
    (ok : d.Success x y) :
    bond d.c x + (∑ i, bond d.c (d.near i)) =
    bond d.c y + ∑ i, bond d.c (d.afterNear x i) := by
  let t := univ.filter d.move
  have eq : bond d.c x + (∑ i ∈ t, bond d.c (d.near i)) =
      bond d.c y + ∑ i ∈ t, bond d.c (d.afterNear x i) := by
    apply sum_trade
    · intro i hi j hj e
      exact d.nearUnique (mem_filter.mp hi).2 (mem_filter.mp hj).2 e
    · intro i hi j hj e
      exact ok.nearDistinct (mem_filter.mp hi).2 (mem_filter.mp hj).2 e
    · exact fun i hi => ok.start.2 i (mem_filter.mp hi).2
    · exact fun i hi => ok.noOldAtLast i (mem_filter.mp hi).2
    · intro z; simpa [Opening.Hits,t] using ok.incidentEdges z
  have res : ∑ i ∈ univ.filter (fun i => ¬ d.move i), bond d.c (d.near i) =
      ∑ i ∈ univ.filter (fun i => ¬ d.move i), bond d.c (d.afterNear x i) := by
    apply sum_congr rfl
    intro i hi; rw [(ok.unchanged i (mem_filter.mp hi).2).1]
  rw [← sum_filter_add_sum_filter_not univ d.move (fun i => bond d.c (d.near i)),
      ← sum_filter_add_sum_filter_not univ d.move (fun i => bond d.c (d.afterNear x i)),
      ← add_assoc,← add_assoc,eq,res]

open scoped Classical in
def swapped (r : Finset I) (f g : I → V) (i : I) := if i ∈ r then g i else f i

structure Board (O A : Finset I) (c : V) (far near : I → V) (mobile : I → Prop) : Prop where
  disjoint : Disjoint O A
  endOn : Set.InjOn far ↑O
  endOff : ∀ i ∈ O, far i ≠ c
  off : ∀ i, near i ≠ c
  distinct : ∀ i j, mobile i → mobile j → near i = near j → i=j

variable {O B : Finset I} {c : V} {far near : I → V} {mobile : I → Prop}
  {x y : V} [Fintype V] [Fintype I]

namespace Board
variable (h : Board O B c far near mobile)

def data (h : Board O B c far near mobile) : Opening.Data V (↥O) where
  c := c
  far := fun i => far i.val
  near := fun i => near i.val
  move := fun i => mobile i.val
  farUnique := fun i j e => Subtype.ext (h.endOn i.property j.property e)
  nearUnique := fun i j m n e => Subtype.ext (h.distinct i j m n e)
  farOff := fun i => h.endOff _ i.property
  nearOff := fun i => h.off i
  finite := ⟨univ.toList,fun v => mem_toList.mpr (mem_univ v)⟩

omit [Fintype I] in
theorem start {i : I} (mi : i ∈ B) (ok : mobile i) : h.data.Source (near i) := by
  refine ⟨h.off _,?_⟩
  intro j mj e
  have hj : j.val = i := h.distinct _ i mj ok e
  exact disjoint_left.mp h.disjoint (hj ▸ j.property) mi

def Result (O : Finset I) (c : V) (far near : I → V) (mobile : I → Prop)
    (start partner : V) (r : Finset I) : Prop :=
  partner ≠ c ∧ (∀ i ∈ O, far i ≠ partner) ∧ (∃ i, mobile i ∧ near i = partner) ∧
  (∀ i ∈ r, i ∈ O ∧ mobile i) ∧
  pt partner + (∑ i ∈ O, pt (far i)) =
      pt start + ∑ i ∈ O, pt (swapped r far near i) ∧
  bond c start + (∑ i ∈ O, bond c (near i)) =
      bond c partner + ∑ i ∈ O, bond c (swapped r near far i)

omit [Fintype I] in
theorem result {i : I} (ok : mobile i) (good : h.data.Success (near i) y) :
    ∃ r, Result O c far near mobile (near i) y r := by
  let d := h.data
  let r := O.filter (fun j => mobile j ∧ d.Reaches (near i) (far j))
  have mem : ∀ j : ↥O, j.val ∈ r ↔ d.Flip (near i) j := by
    intro j
    rw [mem_filter]
    exact ⟨fun a => a.2,fun b => ⟨j.property,b⟩⟩
  have farEq : ∀ j : ↥O, d.afterFar (near i) j = swapped r far near j.val := by
    intro j
    unfold Opening.Data.afterFar Opening.alter swapped
    rw [if_congr (mem j).symm rfl rfl]; rfl
  have nearEq : ∀ j : ↥O, d.afterNear (near i) j = swapped r near far j.val := by
    intro j
    unfold Opening.Data.afterNear Opening.alter swapped
    rw [if_congr (mem j).symm rfl rfl]; rfl
  refine ⟨r,good.different,fun j hj => good.newFree ⟨j,hj⟩,?_,?_,?_,?_⟩
  · rcases d.incoming.mp good.last.1 with eq|⟨j,jm,e⟩
    · exact ⟨i,ok,eq.symm⟩
    · exact ⟨j.val,jm.1,e⟩
  · intro j hj; obtain ⟨m,e,_⟩ := mem_filter.mp hj; exact ⟨m,e⟩
  · rw [← sum_attach O (fun j => pt (far j)),
        ← sum_attach O (fun j => pt (swapped r far near j))]
    have t := endpointChange (d:=d) good
    simp only [farEq] at t
    exact t
  · rw [← sum_attach O (fun j => bond c (near j)),
        ← sum_attach O (fun j => bond c (swapped r near far j))]
    have t := incidenceChange (d:=d) good
    simp only [nearEq] at t
    exact t

omit [Fintype I] in
theorem force (h : Board O B c far near mobile)
    (all : ∀ j, mobile j) {i : I} (mi : i ∈ B) :
    ∃ y r, Result O c far near mobile (near i) y r := by
  obtain ⟨t,tm⟩ := h.data.prescribed (h.start mi (all i)) (fun j => all j.val)
  exact ⟨t,h.result (all i) tm⟩

theorem avoid (h : Board O B c far near mobile) (bad : Finset V)
    (room : bad.card + (univ.filter fun i => ¬ mobile i).card < B.card)
    (q : ℕ) (even : B.card = 2*q) :
    ∃ i ∈ B, mobile i ∧ ∃ y r, y ∉ bad ∧ Result O c far near mobile (near i) y r := by
  let starts := B.filter mobile
  let lost := B.filter (fun i => ¬ mobile i)
  let blocked := O.filter (fun i => ¬ mobile i)
  let XX := starts.image near
  let DD := blocked.image far
  have inj : Set.InjOn near ↑starts := by
    intro i hi j hj
    exact h.distinct _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have nd : Opening.Distinct XX.toList := distinct_of_nodup (nodup_toList _)
  have src : ∀ x ∈ XX.toList, h.data.Source x := by
    intro v hv
    obtain ⟨i,hi,e⟩ := mem_image.mp (mem_toList.mp hv)
    obtain ⟨m,u⟩ := mem_filter.mp hi
    exact e ▸ h.start m u
  have enough : 2*q ≤ XX.toList.length + lost.card := by
    rw [length_toList,card_image_iff.mpr inj,← even]
    exact (card_filter_add_card_filter_not (s:=B) mobile).ge
  have cover : ∀ i, ¬ h.data.move i → h.data.far i ∈ DD.toList := by
    intro i m
    exact mem_toList.mpr (mem_image.mpr ⟨i.val,mem_filter.mpr ⟨i.property,m⟩,rfl⟩)
  have budget : lost.card + DD.toList.length ≤ (univ.filter fun i => ¬ mobile i).card := by
    rw [length_toList]
    have dis : Disjoint lost blocked := by
      exact disjoint_left.mpr fun _ u v =>
        disjoint_left.mp h.disjoint (mem_filter.mp v).1 (mem_filter.mp u).1
    have sub : lost ∪ blocked ⊆ univ.filter (fun i => ¬ mobile i) := by
      intro i hi; refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hi with a|a <;> exact (mem_filter.mp a).2
    have ca := card_le_card sub
    rw [card_union_of_disjoint dis] at ca
    exact le_trans (Nat.add_le_add_left card_image_le _) ca
  obtain ⟨s,t,sm,suc,out⟩ := h.data.avoid XX.toList DD.toList bad.toList nd src enough cover
    budget (by rw [length_toList,← even]; exact room)
  obtain ⟨i,hi,e⟩ := mem_image.mp (mem_toList.mp sm)
  subst s
  obtain ⟨m,u⟩ := mem_filter.mp hi
  obtain ⟨r,w⟩ := h.result u suc
  exact ⟨i,m,u,t,r,fun v => out (mem_toList.mpr v),w⟩

end Board

end
end Bermond
end Chapter16

/- 17. Cutting at a free vertex -/
section Chapter17
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section
/- Cutting every old path and unopened cycle at a free vertex. -/

variable {V I : Type} {a b c x y : V} {P Q : Tally V}

theorem Path.avoids (p : Path a b P) (h : visits c P = 0) (v : V) :
    uses c v P = 0 := by
  induction p with
  | one => rfl
  | @step u A prior w ih =>
    have hv := prior.last
    simp only [map_add,visit_bond,add_zero] at h
    have old : visits c A = 0 := by omega
    have cu : u ≠ c := by intro eq; subst u; omega
    have cw : w ≠ c := by intro eq; subst w; simp at h
    simp [ih old,use_bond,cu,cw]

variable [Fintype V]

/-- At c the edge to direction t has other end nbr t. Core is the
    remainder of the edges. Wings are recorded for open paths only. -/
structure Fan (c : V) (E : Tally V) (active : Prop) (far nbr : Bool → V)
    (core : Tally V) (wing : Bool → Tally V) : Prop where
  split : E = core + ∑ t : Bool, bond c (nbr t)
  clean : ∀ v, uses c v core = 0
  bare : sites core = 0
  off : ∀ t, nbr t ≠ c
  diff : nbr true ≠ nbr false
  arms : active → ∀ t, Path (far t) (nbr t) (wing t)
  full : active → sites (wing true) + sites (wing false) + pt c = sky V
  body : active → links (wing true) + links (wing false) = core

theorem fan_closed (n : 3 ≤ Fintype.card V) (h : Hamilton P) (c : V) (far : Bool → V) :
    ∃ d A B, Fan c P False far d A B := by
  obtain ⟨d,Q,p,e,hq⟩ := h.expose n c
  have t := congrArg sites e
  simp [h.1] at t
  have zero : visits c Q = 0 := by
    have z := congrArg (visits c) t; simp at z; omega
  have sub : sites Q = pool (univ.erase c) := by
    apply add_right_cancel (b := pt c)
    rw [pool_erase (mem_univ _),pool_univ,t]
  obtain ⟨f,g⟩ := p.inPool sub
  refine ⟨d,links Q,fun _ => 0,hq.trans (add_comm _ _),
    fun v => p.avoids zero v,rfl,?_,?_,fun a => a.elim,fun a => a.elim,fun a => a.elim⟩
  · intro j; cases j
    · exact (mem_erase.mp g).1
    · exact (mem_erase.mp f).1
  · exact p.endsOff sub (by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)

theorem fan_open {far : Bool → V} (h : Path (far true) (far false) (sky V + P))
    (bare : sites P = 0) (off : ∀ t, far t ≠ c) :
    ∃ d A B, Fan c P True far d A B := by
  obtain ⟨u,v,L,R,p,q,e⟩ := h.cutInside (by simp) (off true) (off false)
  let d : Bool → V := fun t => if t then u else v
  let B : Bool → Tally V := fun t => if t then L else R
  have t := congrArg sites e
  simp [bare] at t
  have each (z : V) : visits z L + visits z R + (if c=z then 1 else 0) = 1 := by
    have k := congrArg (visits z) t
    simpa using k.symm
  have z := each c
  rw [ite_eq_left rfl] at z
  have lc : visits c L = 0 := by omega
  have rc : visits c R = 0 := by omega
  have lp := p.last
  have rq := q.last
  have eq : P = links L + links R + (∑ t, bond c (d t)) := by
    have k := congrArg links e
    have ep : links P = P := by simpa [bare] using split P
    simp only [map_add,ep,links_bond,links_pt,sky_links,add_zero,zero_add] at k
    rw [k,Fintype.sum_bool,add_assoc (links L + links R)]
    rfl
  refine ⟨d,links L + links R,B,eq,?_,by simp,?_,?_,?_,fun _ => t.symm,fun _ => rfl⟩
  · intro a; rw [map_add,uses_links,uses_links,p.avoids lc,q.avoids rc]
  · intro b; cases b
    · change v ≠ c; intro h; subst v; omega
    · change u ≠ c; intro h; subst u; omega
  · change u ≠ v
    intro he; subst v; have := each u; omega
  · intro _ a; cases a
    · exact q
    · exact p

theorem Path.glueCenter {u v : V} {L R : Tally V}
    (p : Path a u L) (q : Path b v R) (c : V)
    (full : sites L + sites R + pt c = sky V) :
    Path a b (sky V + ((links L + links R) + (bond c u + bond c v))) := by
  have h := (p.step c).concat q.rev
  rw [flip u c] at h
  have e : sky V + ((links L + links R) + (bond c u + bond c v)) =
      L + bond c u + pt c + R + bond c v := by
    rw [← full]
    calc
      _ = (sites L + links L) + bond c u + pt c + (sites R + links R) + bond c v := by abel
      _ = _ := by rw [split,split]
  rw [e]; exact h

def Keeps (tag E : Tally V) : Prop := ∀ x y, 0 < uses x y tag → 0 < uses x y E

/-- Each tag is zero or a distinguished edge with two different ends. -/
def Tag (T : Tally V) : Prop := T = 0 ∨ ∃ a b, a ≠ b ∧ T = bond a b

variable {T A : Tally V} {far nbr : Bool → V} {active : Prop} {W : Bool → Tally V}

omit [Fintype V] in
theorem Tag.symmetry (h : Tag T) (x y : V) : uses x y T = uses y x T := by
  rcases h with e|⟨a,b,_,e⟩
  · rw [e,map_zero,map_zero]
  · rw [e,bond_symmetry]

omit [Fintype V] in
theorem Tag.unit (h : Tag T) (x y : V) : uses x y T ≤ 1 := by
  rcases h with e|⟨a,b,n,e⟩
  · rw [e,map_zero]; decide
  · rw [e,use_bond]
    split_ifs with h k k
    · exact False.elim (n (h.1.trans k.1.symm))
    · decide
    · decide
    · decide

omit [Fintype V] in
theorem singleUse {u : V} (ne : u ≠ c) (x : V) :
    uses c x (bond c u) = if u = x then 1 else 0 := by
  simp [use_bond,ne]

theorem Fan.hit (f : Fan c P active far nbr A W)
    (keep : Keeps T P) (y : V) (pos : 0 < uses c y T) : ∃ t, nbr t = y := by
  have k := keep c y pos
  rw [f.split,Fintype.sum_bool,map_add,map_add,f.clean,
    singleUse (f.off true),singleUse (f.off false)] at k
  by_cases a : nbr true = y
  · exact ⟨true,a⟩
  by_cases b : nbr false = y
  · exact ⟨false,b⟩
  simp [a,b] at k

theorem Fan.pinCharge (f : Fan c P active far nbr A W) (tag : Tag T)
    (keep : Keeps T P) (y : V) :
    (∑ t, if 0 < uses c (nbr t) T then uses c y (bond c (nbr t)) else 0) = uses c y T := by
  rw [Fintype.sum_bool,singleUse (f.off true),singleUse (f.off false)]
  have bound := tag.unit c y
  by_cases a : nbr true = y
  · subst y
    simp only [ite_eq_right (Ne.symm f.diff),ite_self,add_zero]
    split_ifs <;> omega
  by_cases b : nbr false = y
  · subst y
    simp only [ite_eq_right f.diff,ite_self,zero_add]
    split_ifs <;> omega
  · simp only [ite_eq_right a,ite_eq_right b,ite_self,add_zero]
    by_contra n
    obtain ⟨t,h⟩ := f.hit keep y (Nat.pos_of_ne_zero (Ne.symm n))
    cases t
    · exact b h
    · exact a h

/-- A modification at c need only retain the tagged incidences at c. -/
theorem Fan.retain (f : Fan c P active far nbr A W) (tag : Tag T) (keep : Keeps T P)
    (rest : ∃ U, Q = A + U)
    (kept : ∀ t, 0 < uses c (nbr t) T → ∃ E, Q = E + bond c (nbr t)) : Keeps T Q := by
  intro x y pos
  have old := keep x y pos
  rw [f.split,Fintype.sum_bool,map_add,map_add] at old
  by_cases haveA : 0 < uses x y A
  · obtain ⟨U,eq⟩ := rest; rw [eq,map_add]; omega
  have take (t : Bool) (p : 0 < uses x y (bond c (nbr t))) : 0 < uses x y Q := by
    have pin : 0 < uses c (nbr t) T := by
      rcases use_pos.mp p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact pos
      · rwa [tag.symmetry]
    obtain ⟨E,eq⟩ := kept t pin
    rw [eq,map_add]; omega
  by_cases ht : 0 < uses x y (bond c (nbr true))
  · exact take _ ht
  · exact take false (by omega)

theorem Fan.swivel (f : Fan c P active far nbr A W) (ha : active)
    (far' nbr' : Bool → V)
    (alt : ∀ b, (far' b = far b ∧ nbr' b = nbr b) ∨ (far' b = nbr b ∧ nbr' b = far b)) :
    Path (far' true) (far' false) (sky V + (A + ∑ b, bond c (nbr' b))) := by
  have ends : ∀ b, Path (far' b) (nbr' b) (W b) := by
    intro b
    rcases alt b with ⟨p,q⟩|⟨p,q⟩
    · rw [p,q]; exact f.arms ha b
    · rw [p,q]; exact (f.arms ha b).rev
  rw [Fintype.sum_bool,← f.body ha]
  exact (ends true).glueCenter (ends false) c (f.full ha)

end
end Bermond
end Chapter17

/- 18. Protected and ordinary incidences -/
section Chapter18
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section
/- The ordinary edge set can have protected parallel copies laid over
   it. One protected edge at most per named cycle is needed here. -/
variable {V I : Type} {P Q : Tally V}

inductive Pairs : Tally V → Tally V → Prop
  | none : Pairs 0 0
  | edge (u v : V) : Pairs (pt u + pt v) (bond u v)
  | add {A B P Q} : Pairs A P → Pairs B Q → Pairs (A+B) (P+Q)

def deg [Fintype V] (c : V) (E : Tally V) := ∑ x, uses c x E
@[simp] theorem deg_add [Fintype V] (c : V) (P Q : Tally V) :
    deg c (P+Q) = deg c P + deg c Q := by simp [deg,sum_add_distrib]
@[simp] theorem deg_zero [Fintype V] (c : V) : deg c 0 = 0 := by simp [deg]
@[simp] theorem deg_bond [Fintype V] (c x y : V) :
    deg c (bond x y) = visits c (pt x) + visits c (pt y) := by
  by_cases a : x = c <;> by_cases b : y = c <;> simp [deg,use_bond,a,b,sum_add_distrib]

theorem Pairs.degrees [Fintype V] (h : Pairs P Q) (c : V) :
    deg c Q = visits c P := by
  induction h with
  | none => simp
  | edge => simp
  | add _ _ p q => rw [map_add,deg_add,p,q]

theorem Pairs.bare (h : Pairs P Q) : sites Q = 0 := by
  induction h with
  | none => simp
  | edge => simp
  | add _ _ p q => simp [p,q]

variable [Fintype V] [Fintype I]

structure Stock (V I : Type) [Fintype V] [Fintype I] where
  cycle : I → Tally V
  tag : I → Tally V
  ord : Tally V
  ham : ∀ i, Hamilton (cycle i)
  pinned : ∀ i, Tag (tag i)
  owned : ∀ i, Keeps (tag i) (cycle i)
  simple : Simple ord
  total : ∑ i, cycle i = ord + ∑ i, tag i
  size : 3 ≤ Fintype.card V

abbrev slots (S : Finset I) := S ×ˢ (univ : Finset Bool)

structure State (D : Stock V I) where
  O : Finset I
  U : Finset V
  M : Tally V
  P : I → Tally V
  far : I × Bool → V
  bare : ∀ i, sites (P i) = 0
  retained : ∀ i, Keeps (D.tag i) (P i)
  closed : ∀ i ∉ O, P i = D.cycle i
  paths : ∀ i ∈ O, Path (far (i,true)) (far (i,false)) (sky V + P i)
  total : (∑ i, P i) + M = ∑ i, D.cycle i
  pairs : Pairs (pool U) M
  ends : (∑ j ∈ slots O, pt (far j)) = pool U

namespace Stock
variable (D : Stock V I)
def pins (c : V) := deg c (∑ i, D.tag i)
theorem initial (D : Stock V I) : ∃ s : State D, s.O = ∅ ∧ s.U = ∅ ∧ s.M = 0 := by
  obtain ⟨v,_⟩ := card_pos.mp
    (show 0 < (univ : Finset V).card by rw [card_univ]; have := D.size; omega)
  exact ⟨⟨∅,∅,0,D.cycle,fun _ => v,fun i => (D.ham i).1,D.owned,fun _ _ => rfl,
    fun _ h => False.elim (notMem_empty _ h),add_zero _,by rw [pool_empty]; exact .none,
    by rw [slots,empty_product,sum_empty,pool_empty]⟩,rfl,rfl,rfl⟩
end Stock

namespace State
variable {D : Stock V I} (s : State D) {c : V}

theorem end_inj : Set.InjOn s.far ↑(slots s.O) :=
  point_sum_inj (P:=0) (A:=s.U) (by rw [s.ends,add_zero])

theorem image : (slots s.O).image s.far = s.U :=
  pool_inj ((pool_image _ s.end_inj).trans s.ends)

theorem covered (i : I) (h : i ∈ s.O) (b : Bool) : s.far (i,b) ∈ s.U := by
  rw [← s.image]
  exact mem_image.mpr ⟨(i,b),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩

theorem sizeUsed : s.U.card = 2*s.O.card := by
  have := congrArg order s.ends
  simp [map_sum,slots,card_product] at this
  omega

theorem off (hc : c ∉ s.U) {i : I} (hi : i ∈ s.O) (t : Bool) : s.far (i,t) ≠ c :=
  fun e => hc (e ▸ s.covered i hi t)

def fan (s : State D) (c : V) (near : I × Bool → V)
    (base : I → Tally V) (wing : I → Bool → Tally V) : Prop :=
  ∀ i, Fan c (s.P i) (i ∈ s.O) (fun b => s.far (i,b)) (fun b => near (i,b)) (base i) (wing i)

theorem expose (hc : c ∉ s.U) : ∃ near base wing, s.fan c near base wing := by
  have all : ∀ i, ∃ d A B, Fan c (s.P i) (i ∈ s.O) (fun b => s.far (i,b)) d A B := by
    intro i
    by_cases h : i ∈ s.O
    · rw [eq_true h]; exact fan_open (s.paths i h) (s.bare i) (s.off hc h)
    · rw [eq_false h,s.closed i h]
      exact fan_closed D.size (D.ham i) c _
  choose d A B f using all
  exact ⟨fun p => d p.1 p.2,A,B,f⟩

end State

variable {c : V} {D : Stock V I} {s : State D} {near : I × Bool → V}
  {base : I → Tally V} {wing : I → Bool → Tally V}

abbrev pinnedAt (D : Stock V I) (c : V) (near : I × Bool → V) (p : I × Bool) :=
  0 < uses c (near p) (D.tag p.1)
abbrev live (D : Stock V I) (c : V) (near : I × Bool → V) (p : I × Bool) :=
  ¬ pinnedAt D c near p

namespace State.fan

theorem unmoved (f : s.fan c near base wing) (v : V) :
    (∑ p ∈ univ.filter (pinnedAt D c near), uses c v (bond c (near p))) =
    uses c v (∑ i, D.tag i) := by
  rw [map_sum,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  exact (f i).pinCharge (D.pinned i) (s.retained i) v

theorem blocked (f : s.fan c near base wing) :
    (univ.filter (fun p => ¬ live D c near p)).card = D.pins c := by
  have eq : univ.filter (fun p => ¬ live D c near p) =
      univ.filter (pinnedAt D c near) := by ext; simp [live]
  rw [eq,Stock.pins,deg]
  simp only [← f.unmoved]
  rw [sum_comm]
  have each : ∀ p : I × Bool, (∑ v, uses c v (bond c (near p))) = 1 := by
    rintro ⟨i,t⟩
    change deg c (bond c (near (i,t))) = 1
    have ne : near (i,t) ≠ c := (f i).off t
    simp [ne]
  simp [each]

theorem ordinary (f : s.fan c near base wing) (v : V) :
    (∑ p ∈ univ.filter (live D c near), uses c v (bond c (near p))) ≤ uses c v D.ord := by
  let L := fun p : I × Bool => uses c v (bond c (near p))
  have raw : (∑ p, L p) ≤ uses c v (∑ i, D.cycle i) := by
    rw [← s.total,map_add,map_sum,Fintype.sum_prod_type]
    have eq : (∑ i, uses c v (s.P i)) = ∑ i, ∑ b, L (i,b) := by
      apply sum_congr rfl
      intro i _
      rw [(f i).split,map_add,(f i).clean,zero_add,map_sum]
    rw [eq]; exact Nat.le_add_right _ _
  have split := sum_filter_add_sum_filter_not univ (pinnedAt D c near) L
  rw [D.total,map_add,← split] at raw
  have blocked : (∑ p ∈ univ.filter (pinnedAt D c near), L p) =
      uses c v (∑ i, D.tag i) := f.unmoved v
  rw [blocked,add_comm (uses c v D.ord)] at raw
  exact Nat.le_of_add_le_add_left raw

theorem genuine (f : s.fan c near base wing) (p : I × Bool) (m : live D c near p) :
    0 < uses c (near p) D.ord := by
  refine lt_of_lt_of_le (use_same c (near p)) ?_
  exact le_trans (sum_hit (f := fun q => uses c (near p) (bond c (near q)))
    (mem_filter.mpr ⟨mem_univ p,m⟩)) (f.ordinary _)

theorem unique (f : s.fan c near base wing) (p q : I × Bool)
    (mp : live D c near p) (mq : live D c near q) (e : near p = near q) : p = q := by
  by_contra n
  have b := le_trans (f.ordinary (near p)) (D.simple.2 c (near p))
  have a := sum_hit₂ (s := univ.filter (live D c near))
    (f:=fun a => uses c (near p) (bond c (near a)))
    (mem_filter.mpr ⟨mem_univ p,mp⟩) (mem_filter.mpr ⟨mem_univ q,mq⟩) n
  have t := a.trans b
  simp only [← e] at t
  have h := use_same c (near p)
  omega

theorem board (f : s.fan c near base wing) (hc : c ∉ s.U)
    {A : Finset I} (dis : Disjoint s.O A) :
    Board (slots s.O) (slots A) c s.far near (live D c near) where
  disjoint := disjoint_left.mpr fun _ x y =>
    disjoint_left.mp dis (mem_product.mp x).1 (mem_product.mp y).1
  endOn := s.end_inj
  endOff := by
    rintro ⟨i,b⟩ m
    exact s.off hc (mem_product.mp m).1 b
  off := by rintro ⟨i,b⟩; exact (f i).off b
  distinct := f.unique

end State.fan

end
end Bermond
end Chapter18

/- 19. Opening a cycle -/
section Chapter19
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {D : Stock V I}
  {s z : State D} {near : I × Bool → V} {base : I → Tally V}
  {wing : I → Bool → Tally V} {r : Finset (I × Bool)} {i : I} {t : Bool} {c x y : V}

namespace State

/-- Bookkeeping for a single opening. x is where the first cycle
    is cut. y is the final new partner of c in the matching. -/
structure Step (s z : State D) (i : I) (c x y : V) : Prop where
  unopened : i ∉ s.O
  free : c ∉ s.U
  fresh : y ∉ s.U
  off : y ≠ c
  eligible : 0 < uses c y D.ord
  opened : z.O = insert i s.O
  covered : z.U = insert c (insert y s.U)
  matching : z.M = s.M + bond c y
  first : z.P i + bond c x = D.cycle i
  start : 0 < uses c x D.ord

private theorem sum_reset {P Q : I → Tally V} (h : ∀ j ∉ s.O, P j = Q j)
    (e : bond c x + (∑ j ∈ s.O, P j) = bond c y + (∑ j ∈ s.O, Q j)) :
    bond c x + (∑ j, P j) = bond c y + (∑ j, Q j) := by
  have a : ∑ j ∈ s.Oᶜ, P j = ∑ j ∈ s.Oᶜ, Q j := by
    exact sum_congr rfl fun j m => h j (mem_compl.mp m)
  rw [← sum_add_sum_compl s.O P,← sum_add_sum_compl s.O Q,
      ← add_assoc,← add_assoc,e,a]

private theorem sums (f : s.fan c near base wing)
    (subset : ∀ p ∈ r, p ∈ slots s.O ∧ live D c near p)
    (change : bond c x + (∑ p ∈ slots s.O, bond c (near p)) =
      bond c y + ∑ p ∈ slots s.O, bond c (swapped r near s.far p)) :
    bond c x + (∑ j, s.P j) =
    bond c y + ∑ j, (base j + ∑ b, bond c (swapped r near s.far (j,b))) := by
  apply sum_reset (s:=s)
  · intro j hj
    rw [(f j).split]
    congr 1
    apply sum_congr rfl
    intro b _
    have n : (j,b) ∉ r := fun m => hj (mem_product.mp (subset _ m).1).1
    rw [swapped,ite_eq_right n]
  · have eq : ∑ j ∈ s.O, s.P j = ∑ j ∈ s.O, (base j + ∑ b, bond c (near (j,b))) :=
      sum_congr rfl fun j _ => (f j).split
    rw [eq,sum_add_distrib,sum_add_distrib]
    rw [slots,sum_product,sum_product] at change
    rw [add_left_comm,add_left_comm (bond c y),change]

omit [Fintype V] in
private theorem remove_one {A B : I → Tally V}
    (cut : B i + bond c x = A i) (other : ∀ j, j ≠ i → B j = A j) :
    (∑ j, B j) + bond c x = ∑ j, A j := by
  have h : ∑ j ∈ univ.erase i, B j = ∑ j ∈ univ.erase i, A j :=
    sum_congr rfl fun j m => other j (mem_erase.mp m).1
  rw [← sum_erase_add univ B (mem_univ i),← sum_erase_add univ A (mem_univ i),
    add_assoc,cut,h]

theorem finish (f : s.fan c near base wing)
    (hc : c ∉ s.U) (hi : i ∉ s.O) (mobile : live D c near (i,t))
    (ok : Board.Result (slots s.O) c s.far near (live D c near) (near (i,t)) y r) :
    ∃ z, Step s z i c (near (i,t)) y := by
  obtain ⟨neq,old,⟨a,ma,ea⟩,sub,ep,eg⟩ := ok
  have fresh : y ∉ s.U := by
    rw [← s.image]
    intro h; obtain ⟨p,hp,e⟩ := mem_image.mp h; exact old p hp e
  have coveredEq : pool (insert c (insert y s.U)) = pt c + (pt y + pool s.U) := by
    rw [pool_insert (show c ∉ insert y s.U by simp [hc,Ne.symm neq]),pool_insert fresh]
  let d := swapped r near s.far
  let g := swapped r s.far near
  let L : I → Tally V := fun j => base j + ∑ b, bond c (d (j,b))
  let Q : I → Tally V := fun j => if j = i then base i + bond c (near (i,!t)) else L j
  let G : I × Bool → V := fun p => if p.1 = i then (if p.2 then c else near (i,t)) else g p
  have outside : ∀ j ∉ s.O, s.P j = L j := by
    intro j hj
    rw [(f j).split]
    dsimp only [L]
    congr 1
    apply sum_congr rfl
    intro b _
    have n : (j,b) ∉ r := fun m => hj (mem_product.mp (sub _ m).1).1
    rw [show d (j,b) = near (j,b) by simp [d,swapped,n]]
  have chosen : Q i = base i + bond c (near (i,!t)) := by simp [Q]
  have cut : Q i + bond c (near (i,t)) = D.cycle i := by
    rw [chosen,← s.closed i hi,(f i).split,Fintype.sum_bool]
    cases t <;> simp only [Bool.not_true,Bool.not_false] <;> ac_rfl
  have untouched (j : I) (h : j ≠ i) : Q j = L j := ite_eq_right h

  have bare : ∀ j, sites (Q j) = 0 := by
    intro j
    by_cases h : j=i
    · subst j; rw [chosen,map_add,(f i).bare,sites_bond,add_zero]
    · simp [untouched _ h,L,(f j).bare]
  have keep : ∀ j, Keeps (D.tag j) (Q j) := by
    intro j
    by_cases h : j=i
    · subst j
      apply (f i).retain (D.pinned i) (s.retained i) ⟨_,chosen⟩
      intro b pb
      have neq : b ≠ t := by intro e; subst b; exact mobile pb
      have e : b = !t := by cases b <;> cases t <;> simp_all only [ne_eq,not_true_eq_false,
        Bool.not_true,Bool.not_false]
      exact ⟨_,by rw [e,chosen]⟩
    · rw [untouched j h]
      apply (f j).retain (D.pinned j) (s.retained j) ⟨_,rfl⟩
      intro b pb
      have no : (j,b) ∉ r := fun m => (sub _ m).2 pb
      rw [← sum_erase_add _ _ (mem_univ b),← add_assoc]
      rw [show d (j,b) = near (j,b) by simp [d,swapped,no]]
      exact ⟨_,rfl⟩
  have closed : ∀ j ∉ insert i s.O, Q j = D.cycle j := by
    intro j hj
    rw [mem_insert,not_or] at hj
    rw [untouched _ hj.1,← outside _ hj.2,s.closed j hj.2]
  have paths : ∀ j ∈ insert i s.O, Path (G (j,true)) (G (j,false)) (sky V + Q j) := by
    intro j hj
    by_cases h : j=i
    · subst j
      have p := (D.ham i).2
      rw [← cut,← add_assoc] at p
      simpa only [G,ite_true,Bool.false_eq_true,ite_false] using p.cut
    · have hJ := (mem_insert.mp hj).resolve_left h
      rw [untouched j h]
      have path := (f j).swivel hJ (fun b => g (j,b)) (fun b => d (j,b)) (by
        intro b
        by_cases m : (j,b) ∈ r <;> simp [g,d,swapped,m])
      simpa only [G,h,ite_false,L] using path

  have total : (∑ j, Q j) + (s.M + bond c y) = ∑ j, D.cycle j := by
    have combined : (∑ j, Q j) + bond c (near (i,t)) = ∑ j, L j :=
      remove_one (cut.trans ((s.closed i hi).symm.trans (outside i hi))) untouched
    have eq : bond c (near (i,t)) + (∑ j, s.P j) = bond c y + ∑ j, L j := sums f sub eg
    apply add_left_cancel (a := bond c (near (i,t)))
    rw [← s.total,← add_assoc _ (∑ j, s.P j),eq,← combined]
    ac_rfl
  have pairs : Pairs (pool (insert c (insert y s.U))) (s.M + bond c y) := by
    rw [coveredEq,← add_assoc,add_comm _ (pool s.U)]
    exact .add s.pairs (.edge c y)
  have ends : ∑ p ∈ slots (insert i s.O), pt (G p) = pool (insert c (insert y s.U)) := by
    have same : ∑ j ∈ s.O, ∑ b, pt (G (j,b)) = ∑ j ∈ s.O, ∑ b, pt (g (j,b)) := by
      apply sum_congr rfl
      intro j hj
      have n : j ≠ i := fun e => hi (e ▸ hj)
      simp [G,n]
    have new : ∑ b, pt (G (i,b)) = pt c + pt (near (i,t)) := by simp [G]
    rw [slots,sum_product,sum_insert hi,same,new,coveredEq,← s.ends,ep]
    rw [slots,sum_product]
    exact add_assoc _ _ _
  let z : State D := ⟨insert i s.O,insert c (insert y s.U),s.M + bond c y,Q,G,bare,keep,
    closed,paths,total,pairs,ends⟩
  exact ⟨z,hi,hc,fresh,neq,ea ▸ f.genuine _ ma,rfl,rfl,rfl,cut,f.genuine _ mobile⟩

theorem avoid (s : State D) (A : Finset I) (bad : Finset V)
    (dis : Disjoint s.O A) (hc : c ∉ s.U)
    (room : bad.card + D.pins c < 2 * A.card) :
    ∃ (i : I), i ∈ A ∧ ∃ x y z, y ∉ bad ∧ Step s z i c x y := by
  obtain ⟨near,base,wing,f⟩ := s.expose hc
  have n : (slots A).card = 2 * A.card := by rw [slots,card_product,card_univ,
    Fintype.card_bool,Nat.mul_comm]
  let failures := fun (P : I × Bool → Prop) => univ.filter (fun p => ¬ P p)
  have cost : (failures (live D c near)).card = D.pins c := by
    rw [← f.blocked]; congr 1; ext p; simp [failures]
  obtain ⟨⟨i,t⟩,mi,m,y,r,out,ok⟩ := (f.board hc dis).avoid bad
    (by rw [n,cost]; exact room) A.card n
  have hi := (mem_product.mp mi).1
  obtain ⟨z,e⟩ := finish f hc (fun h => disjoint_left.mp dis h hi) m ok
  exact ⟨i,hi,_,_,_,out,e⟩

theorem force (s : State D) (hi : i ∉ s.O) (hc : c ∉ s.U)
    (no : D.pins c = 0) (e : 0 < uses c x (D.cycle i)) :
    ∃ y z, Step s z i c x y := by
  obtain ⟨near,base,wing,f⟩ := s.expose hc
  have good : ∀ p, live D c near p := by
    intro p; by_contra n
    have m := card_pos.mpr (show (univ.filter fun p => ¬ live D c near p).Nonempty from
      ⟨p,mem_filter.mpr ⟨mem_univ _,fun h => h n⟩⟩)
    rw [f.blocked,no] at m; omega
  have cut : 0 < uses c x (s.P i) := by rw [s.closed i hi]; exact e
  obtain ⟨t,eq⟩ := (f i).hit (T:=s.P i) (fun _ _ h => h) x cut
  have dis : Disjoint s.O {i} := disjoint_singleton_right.mpr hi
  obtain ⟨y,r,ok⟩ := (f.board hc dis).force good
    (show (i,t) ∈ slots {i} from mem_product.mpr ⟨mem_singleton_self _,mem_univ _⟩)
  obtain ⟨z,w⟩ := finish f hc hi (good _) ok
  exact ⟨y,z,eq ▸ w⟩

end State

end
end Bermond
end Chapter19

/- 20. Reopening paths for insertion -/
section Chapter20
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- A second opening, with virtual tags. The two endpoints of a
   pending pair are introduced at the free end of an existing route. -/
variable {V I : Type} {S T P Q H E : Tally V} {x y : V}

theorem Pairs.view (h : Pairs S P) :
    (S = 0 ∧ P = 0) ∨ ∃ c d U W, Pairs U W ∧
      S = pt c + pt d + U ∧ P = bond c d + W := by
  induction h with
  | none => exact .inl ⟨rfl,rfl⟩
  | edge c d => exact .inr ⟨c,d,0,0,.none,by simp,by simp⟩
  | add _ b ih jh =>
    rcases ih with ⟨rfl,rfl⟩ | ⟨c,d,A,B,p,e,f⟩
    · simp only [zero_add]; exact jh
    · exact .inr ⟨c,d,_,_,p.add b,by rw [e,add_assoc],by rw [f,add_assoc]⟩

theorem Pairs.sum {s : Finset I} {f g : I → Tally V}
    (h : ∀ i ∈ s, Pairs (f i) (g i)) : Pairs (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .none
  | @insert i s n ih =>
    rw [sum_insert n,sum_insert n]
    exact .add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Pairs.take {W : Finset V} (h : Pairs (pool W) P) (pos : 0 < W.card) :
    ∃ (c d : V) (R : Finset V) (B : Tally V), Pairs (pool R) B ∧
      c ≠ d ∧ c ∉ R ∧ d ∉ R ∧ W = insert c (insert d R) ∧ P = bond c d + B := by
  rcases h.view with ⟨z,_⟩|⟨c,d,U,B,p,e,f⟩
  · have := congrArg order z; rw [pool_order,map_zero] at this; omega
  have n := no_repeat e.symm
  have cc : c ∈ W := point_in (by rw [e,add_assoc])
  have dd : d ∈ W.erase c := mem_erase.mpr ⟨Ne.symm n,point_in (by
    rw [e,add_comm (pt c),add_assoc])⟩
  let R := (W.erase c).erase d
  have cd : c ∉ R := fun t => notMem_erase c W (mem_erase.mp t).2
  have dz : d ∉ R := notMem_erase _ _
  have ins : W = insert c (insert d R) := by
    dsimp only [R]; rw [insert_erase dd,insert_erase cc]
  have equal : U = pool R := by
    apply add_left_cancel (a := pt c + pt d)
    rw [← e,ins,pool_insert (by simp [n,cd]),pool_insert dz,add_assoc]
  exact ⟨c,d,R,B,equal ▸ p,n,cd,dz,ins,f⟩

variable [Fintype V] [Fintype I] {D : Stock V I}

namespace State

/-- W carries the pending pairs, B the edges already processed.
    The second matching and the processed pairs form directed paths
    on the complement of W. -/
def Ready (S E : Tally V) (s : State D) (W : Finset V) (P B T : Tally V) : Prop :=
  Pairs (pool W) P ∧ E = P + B ∧
  W.card = 2 * s.Oᶜ.card ∧ T + pool W + pool s.U = sky V ∧
  Routes S T (pool Wᶜ + B + s.M)

theorem advance (pins : ∀ c, D.pins c ≤ 1) (simple : Simple (E + D.ord))
    (s : State D) {W : Finset V} {B : Tally V}
    (ready : Ready S E s W P B T) (pos : 0 < s.Oᶜ.card) :
    ∃ z : State D, ∃ R P' B' T', Ready S E z R P' B' T' ∧ z.Oᶜ.card + 1 = s.Oᶜ.card := by
  obtain ⟨p,hE,sz,cover,path⟩ := ready
  obtain ⟨c,d,R,J,pairs,ne,nc,nd,hW,hP⟩ := p.take (by omega)
  have out : c ∉ insert d R := by simp [ne,nc]
  have pc : pool W = pt c + (pt d + pool R) := by
    rw [hW,pool_insert out,pool_insert nd]
  have count : W.card = R.card + 1 + 1 := by rw [hW,card_insert_of_notMem out,
    card_insert_of_notMem nd]
  have atW (x : V) : visits x T + (if x ∈ W then 1 else 0) +
      (if x ∈ s.U then 1 else 0) = 1 := by
    simpa only [map_add,pool_visits,sky_visits] using congrArg (visits x) cover
  have hc : c ∉ s.U := by
    intro m; have h := atW c
    rw [ite_eq_left m,ite_eq_left (show c ∈ W by rw [hW]; exact mem_insert_self _ _)] at h
    omega
  obtain ⟨i,_,x,y,z,yr,step⟩ :=
    s.avoid s.Oᶜ R disjoint_compl_right hc (by have := pins c; omega)
  have yd : y ≠ d := by
    intro e
    have pe : 0 < uses c d E := by
      rw [hE,hP,map_add,map_add]
      have := use_same c d; omega
    have no := simple.exclusive pe
    have h := step.eligible; rw [e,no] at h; omega
  have yw : y ∉ W := by rw [hW]; simp [step.off,yd,yr]
  have endy : 0 < visits y T := by
    have h := atW y; rw [ite_eq_right yw,ite_eq_right step.fresh] at h; omega
  obtain ⟨_,_,_,_,L,_,_,_,eq,_⟩ := path.pull endy
  rw [eq] at path cover
  have size : z.Oᶜ.card + 1 = s.Oᶜ.card := by
    have := step.unopened
    rw [step.opened,card_compl,card_compl,card_insert_of_notMem this]
    have := card_le_univ (insert i s.O)
    rw [card_insert_of_notMem step.unopened] at this
    omega
  refine ⟨z,R,J,B+bond c d,L+pt d,⟨pairs,?_,by omega,?_,?_⟩,size⟩
  · rw [hE,hP]; ac_rfl
  · rw [step.covered,pool_insert (by simp [hc,Ne.symm step.off]),pool_insert step.fresh]
    rw [pc] at cover
    exact Eq.trans (by ac_rfl) cover
  · have bigger : pool Rᶜ = pool Wᶜ + pt c + pt d := by
      apply add_right_cancel (b:=pool R)
      rw [pool_compl,add_assoc,add_assoc,← pc,pool_compl]
    rw [bigger,step.matching,flip c d]
    convert (path.extend c).extend d using 1
    ac_rfl

theorem finishSecond (pins : ∀ c, D.pins c ≤ 1) (simple : Simple (E + D.ord))
    (n : ℕ) {s : State D} {W : Finset V} {B : Tally V}
    (ready : Ready S E s W P B T) (sz : s.Oᶜ.card = n) :
    ∃ z : State D, z.O = univ ∧ Routes S (pool z.Uᶜ) (sky V + (E+z.M)) := by
  induction n generalizing s W P B T with
  | zero =>
    obtain ⟨p,hE,count,cover,path⟩ := ready
    have e : W = ∅ := card_eq_zero.mp (by omega)
    rw [e,pool_empty] at p cover
    have no : P = 0 := by
      rcases p.view with ⟨_,h⟩|⟨c,d,X,Y,_,h,_⟩
      · exact h
      · have := congrArg order h; simp at this; omega
    rw [no,zero_add] at hE
    have tt : T = pool s.Uᶜ := by
      apply add_right_cancel (b:=pool s.U)
      rw [pool_compl]; simpa only [add_zero] using cover
    refine ⟨s,?_,?_⟩
    · have h := card_eq_zero.mp sz
      ext i
      have m := notMem_empty i
      rw [← h,mem_compl] at m
      simp [not_not.mp m]
    · rw [tt,e,compl_empty,pool_univ,add_assoc] at path
      rw [hE]; exact path
  | succ n ih =>
    obtain ⟨z,R,J,A,L,next,len⟩ := advance pins simple s ready (by omega)
    exact ih next (by omega)

theorem second (pins : ∀ c, D.pins c ≤ 1) (simple : Simple (E + D.ord))
    {U : Finset V} (pairs : Pairs (pool U) E) (sz : U.card = 2 * Fintype.card I) :
    ∃ z : State D, z.O = univ ∧ Routes (pool Uᶜ) (pool z.Uᶜ) (sky V + (E+z.M)) := by
  obtain ⟨s,o,u,m⟩ := D.initial
  refine finishSecond pins simple _ (s:=s) (W:=U) (P:=E) (B:=0) (T:=pool Uᶜ)
    ⟨pairs,(add_zero _).symm,?_,?_,?_⟩ rfl
  · rw [o,compl_empty,card_univ,sz]
  · rw [u,pool_empty,add_zero,pool_compl]
  · rw [m,add_zero,add_zero]; exact Routes.isolates _

end State

theorem Path.unmark {a b : V} (h : Path a b (sky V + P)) (bare : sites P = 0)
    (pos : 0 < uses x y P) :
    ∃ B, P = B + bond x y ∧ sites B = 0 ∧
      Routes (pt x + pt y) (pt a + pt b) (sky V + B) := by
  obtain ⟨L,R,way,e⟩ := h.edgeCut (x:=x) (y:=y) (by rw [map_add,sky_uses,zero_add]; exact pos)
  have ep : links P = P := by simpa only [bare,zero_add] using split P
  have eq := congrArg links e
  rw [map_add,sky_links,zero_add,ep,map_add,map_add,links_bond] at eq
  have cov : sky V + (links L + links R) = L + R := by
    apply add_right_cancel (b:=bond x y)
    rw [add_assoc,← eq,e]
  refine ⟨_,eq,by simp,?_⟩
  rw [cov]
  rcases way with ⟨l,r⟩ | ⟨l,r⟩
  · exact .add (.path l.rev) (.path r)
  · rw [add_comm (pt x)]
    exact .add (.path l.rev) (.path r)

namespace State
variable (s : State D)

abbrev left (i : I) := s.far (i,true)
abbrev right (i : I) := s.far (i,false)
abbrev ports (i : I) := pt (s.left i) + pt (s.right i)
abbrev clasp (i : I) := bond (s.left i) (s.right i)
def boundary : Option I → Tally V
  | none => pool s.Uᶜ
  | some i => s.ports i

theorem portSum (full : s.O = univ) : ∑ i, s.ports i = pool s.U := by
  have := s.ends
  rw [slots,full,sum_product] at this
  simpa only [ports,left,right,Fintype.sum_bool] using this

theorem complete (full : s.O = univ) : ∑ i, s.boundary i = sky V := by
  rw [Fintype.sum_option]
  change pool s.Uᶜ + (∑ i, s.ports i) = _
  rw [s.portSum full,pool_compl]

theorem halves (full : s.O = univ) (i : I) :
    Path (s.left i) (s.right i) (sky V + s.P i) := s.paths i (by rw [full]; exact mem_univ _)

theorem noLoop (full : s.O = univ) (i : I) : s.left i ≠ s.right i := by
  apply (s.halves full i).endsOff (A:=univ)
  · rw [map_add,sky_sites,s.bare,add_zero,pool_univ]
  · rw [card_univ]; have := D.size; omega

theorem reclosing (full : s.O = univ) (simple : Simple (∑ i, D.cycle i)) :
    ∃ A : Stock V I, A.tag = s.clasp ∧ A.ord = (∑ i, s.P i) ∧ ∀ c, A.pins c ≤ 1 := by
  have total : ∑ i, (s.P i + s.clasp i) = (∑ i, s.P i) + ∑ i, s.clasp i :=
    sum_add_distrib
  have sim := simple
  rw [← s.total] at sim
  let A : Stock V I := ⟨fun i => s.P i + s.clasp i,s.clasp,∑ i, s.P i,
    fun i => ⟨by simp [s.bare,clasp],by rw [← add_assoc]; exact (s.halves full i).close⟩,
    fun i => Or.inr ⟨_,_,s.noLoop full i,rfl⟩,fun i x y h => by rw [map_add]; omega,
    sim.left,total,D.size⟩
  have pairs : Pairs (∑ i, s.ports i) (∑ i, s.clasp i) :=
    Pairs.sum fun i _ => .edge _ _
  refine ⟨A,rfl,rfl,?_⟩
  intro c
  change deg c (∑ i, s.clasp i) ≤ 1
  rw [pairs.degrees,s.portSum full,pool_visits]
  split <;> decide

end State

/-- Any completed first opening admits an insertion. The new virtual
    matching can pair the old endpoints differently from the matching M. -/
theorem State.insertion (s : State D) (full : s.O = univ)
    (e : ∑ i, D.cycle i = H) (sim : Simple H) : Insertion H s.boundary := by
  obtain ⟨A,t,o,p⟩ := s.reclosing full (by rw [e]; exact sim)
  have simple : Simple (s.M + A.ord) := by rw [o,add_comm,s.total,e]; exact sim
  obtain ⟨z,u,h⟩ := State.second p simple s.pairs (by rw [s.sizeUsed,full,card_univ])
  have edges (i : I) : ∃ B, z.P i = B + s.clasp i ∧ sites B = 0 ∧
      Routes (s.ports i) (z.ports i) (sky V + B) := by
    apply (z.halves u i).unmark (z.bare i)
    apply z.retained i
    rw [t]; exact use_same _ _
  choose B eB bB hB using edges
  let L : Option I → Tally V := fun i => i.elim (s.M + z.M) B
  refine ⟨z.boundary,L,s.complete full,z.complete u,?_,?_⟩
  · have eq := z.total.trans A.total
    rw [o,t] at eq
    have split : (∑ i, z.P i) = (∑ i, B i) + ∑ i, s.clasp i := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => eB i
    have leftover : z.M + ∑ i, B i = ∑ i, s.P i := by
      apply add_right_cancel (b:=∑ i, s.clasp i)
      rw [add_assoc,← split,add_comm,eq]
    rw [Fintype.sum_option]
    change s.M + z.M + (∑ i, B i) = H
    rw [add_assoc,leftover,add_comm,s.total,e]
  · rintro (_|i)
    · exact ⟨show sites (s.M+z.M) = 0 by rw [map_add,s.pairs.bare,z.pairs.bare,add_zero],h⟩
    · exact ⟨bB i,hB i⟩

end
end Bermond
end Chapter20

/- 21. Trees and disjoint components -/
section Chapter21
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- Edge-labelled trees represented by binary joins of vertex-disjoint
   trees. A forest records just its parts and the total edge tally. -/
variable {V : Type} {S T R : Finset V} {P Q W : Tally V} {x y : V}

inductive Tree : Finset V → Tally V → Prop
  | one (x : V) : Tree {x} 0
  | join {S T : Finset V} {P Q : Tally V} {x y : V} (l : Tree S P) (r : Tree T Q)
      (hx : x ∈ S) (hy : y ∈ T) (dis : Disjoint S T) :
      Tree (S ∪ T) (P + Q + bond x y)

theorem Tree.nonempty (t : Tree S P) : S.Nonempty := by
  cases t with
  | one x => exact singleton_nonempty x
  | join _ _ hx _ _ => exact ⟨_,mem_union_left _ hx⟩

theorem Path.tree (q : Path x y P) (eq : sites P = pool S) : Tree S (links P) := by
  induction q generalizing S with
  | one =>
    rw [sites_pt] at eq
    rw [pool_inj (eq.symm.trans (pool_single _).symm),links_pt]
    exact .one _
  | @step u A p v ih =>
    rw [map_add,map_add,sites_bond,add_zero,sites_pt] at eq
    have m : v ∈ S := point_in ((add_comm _ _).trans eq)
    have h : sites A = pool (S.erase v) := by
      exact add_right_cancel (eq.trans (pool_erase m).symm)
    have t := (ih h).join (.one v) (p.inPool h).2 (mem_singleton_self _)
      (disjoint_singleton_right.mpr (notMem_erase _ _))
    rw [show S.erase v ∪ {v} = S by ext i; simp; by_cases e : i = v <;> simp [e,m],add_zero] at t
    rw [map_add,map_add,links_pt,links_bond,add_zero]
    exact t

abbrev Parts (V : Type) := Finset (Finset V)
def mass (A : Parts V) := ∑ R ∈ A, pool R
def Grove (A : Parts V) (P : Tally V) :=
  ∃ L : Finset V → Tally V, (∑ R ∈ A, L R) = P ∧ ∀ R ∈ A, Tree R (L R)

variable {A B C : Parts V}

theorem mass_visit (A : Parts V) (x : V) :
    visits x (mass A) = ∑ S ∈ A, if x ∈ S then 1 else 0 := by
  simp only [mass,map_sum,pool_visits]
theorem mass_hit (m : S ∈ A) (hx : x ∈ S) : 0 < visits x (mass A) := by
  rw [mass_visit]
  have h := sum_hit (f:=fun T => if x ∈ T then 1 else 0) m
  simp only [ite_eq_left hx] at h; exact h
theorem mass_find (h : 0 < visits x (mass A)) : ∃ S ∈ A, x ∈ S := by
  by_contra n
  have e : visits x (mass A) = 0 := by
    rw [mass_visit]; apply sum_eq_zero
    intro R m; exact ite_eq_right fun a => n ⟨R,m,a⟩
  omega

theorem Grove.nonempty (h : Grove A P) (m : S ∈ A) : S.Nonempty := by
  obtain ⟨_,_,p⟩ := h; exact (p S m).nonempty

theorem Grove.union (a : Grove A P) (b : Grove B Q) (d : Disjoint A B) :
    Grove (A ∪ B) (P + Q) := by
  obtain ⟨L,sl,l⟩ := a; obtain ⟨K,sk,k⟩ := b
  let f := fun T => if T ∈ A then L T else K T
  have eq (R : Finset V) (m : R ∈ B) : f R = K R := ite_eq_right (disjoint_right.mp d m)
  refine ⟨f,?_,?_⟩
  · rw [sum_union d,← sl,← sk]
    exact congrArg₂ (·+·) (sum_congr rfl fun _ m => ite_eq_left m) (sum_congr rfl eq)
  · intro R m
    rcases mem_union.mp m with t|t
    · rw [show f R = L R from ite_eq_left t]; exact l R t
    · rw [eq R t]; exact k R t

theorem Grove.single (t : Tree S P) : Grove {S} P :=
  ⟨fun _ => P,sum_singleton _ _,fun _ m => (mem_singleton.mp m).symm ▸ t⟩

variable [Fintype V]

structure Forest (A : Parts V) (P : Tally V) : Prop where
  trees : Grove A P
  total : mass A = sky V

namespace Forest

variable (f : Forest A P)

theorem locate (f : Forest A P) (x : V) : ∃ S ∈ A, x ∈ S := mass_find (by simp [f.total])

theorem dis (f : Forest A P) (m : S ∈ A) (n : T ∈ A) (ne : S ≠ T) :
    Disjoint S T := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  have t := sum_hit₂ (f:=fun R => visits x (pool R)) m n ne
  have eq := congrArg (visits x) f.total
  rw [mass,map_sum,sky_visits] at eq
  simp only [pool_visits,hx,hy,ite_true] at t eq
  omega

theorem unique (f : Forest A P) (m : S ∈ A) (n : T ∈ A) (hx : x ∈ S) (hy : x ∈ T) :
    S = T := by
  by_contra e
  exact disjoint_left.mp (f.dis m n e) hx hy

def merge (A : Parts V) (S T : Finset V) := insert (S ∪ T) ((A.erase S).erase T)

omit [Fintype V] in
theorem mem_merge : R ∈ merge A S T ↔ R = S ∪ T ∨ (R ∈ A ∧ R ≠ S ∧ R ≠ T) := by
  simp only [merge,mem_insert,mem_erase]
  exact or_congr_right ⟨fun h => ⟨h.2.2,h.2.1,h.1⟩,fun h => ⟨h.2.2,h.2.1,h.1⟩⟩

omit [Fintype V] in
theorem into (A : Parts V) (S T : Finset V) : S ∪ T ∈ merge A S T := mem_insert_self _ _

theorem new (f : Forest A P) (m : S ∈ A) (T : Finset V) :
    S ∪ T ∉ (A.erase S).erase T := by
  intro t
  have n := mem_erase.mp (mem_erase.mp t).2
  obtain ⟨a,ma⟩ := f.trees.nonempty m
  exact n.1 (f.unique n.2 m (mem_union_left T ma) ma)

theorem merge_card (f : Forest A P) (m : S ∈ A) (n : T ∈ A) (ne : S ≠ T) :
    (merge A S T).card + 1 = A.card := by
  have mt := mem_erase.mpr ⟨Ne.symm ne,n⟩
  rw [merge,card_insert_of_notMem (f.new m T),card_erase_add_one mt,card_erase_add_one m]

theorem join (f : Forest A P) (m : S ∈ A) (n : T ∈ A) (ne : S ≠ T)
    (hx : x ∈ S) (hy : y ∈ T) :
    Forest (merge A S T) (P + bond x y) := by
  let R := (A.erase S).erase T
  have mt := mem_erase.mpr ⟨Ne.symm ne,n⟩
  have d := f.dis m n ne
  have disj : Disjoint {S ∪ T} R := disjoint_singleton_left.mpr (f.new m T)
  have both : {S ∪ T} ∪ R = merge A S T := by ext; simp [merge,R]
  constructor
  · obtain ⟨L,sl,h⟩ := f.trees
    have rest : Grove R (∑ U ∈ R, L U) :=
      ⟨L,rfl,fun _ e => h _ (mem_erase.mp (mem_erase.mp e).2).2⟩
    have t := Grove.single ((h S m).join (h T n) hx hy d)
    rw [← both,← sl,← add_sum_erase _ _ m,← add_sum_erase _ _ mt]
    convert t.union rest disj using 1
    dsimp only [R]; ac_rfl
  · rw [← f.total,mass,merge,sum_insert (f.new m T),pool_union d,mass,
        ← add_sum_erase _ _ m,← add_sum_erase _ _ mt]
    ac_rfl

end Forest

omit [Fintype V] in
/-- Decompose a disjoint spanning path system into trees. Each part
    retains a witness path with its ends in the given endpoint tallies. -/
theorem Routes.parts {L D : Tally V} (h : Routes L D P)
    (bound : ∀ x, visits x P ≤ 1) :
    ∃ A : Parts V, Grove A (links P) ∧ mass A = sites P ∧ A.card = order L ∧
      ∀ R ∈ A, ∃ a b K W, Path a b K ∧ sites K = pool R ∧
        0 < visits a L ∧ 0 < visits b D ∧ links K + W = links P := by
  induction h with
  | none =>
    exact ⟨∅,⟨fun _ => 0,by simp,fun _ n => False.elim (notMem_empty _ n)⟩,
      by simp [mass],by simp,fun _ n => False.elim (notMem_empty _ n)⟩
  | @path a b P p =>
    obtain ⟨R,e⟩ := p.finiteSet bound
    refine ⟨{R},Grove.single (p.tree e),by simp [mass,e],by simp,?_⟩
    intro S m; rw [mem_singleton.mp m]
    exact ⟨_,_,_,0,p,e,by simp,by simp,add_zero _⟩
  | @add L D M N P Q _ _ ih jh =>
    obtain ⟨A,t,e,ca,pa⟩ := ih (fun x => by
      have := bound x; rw [map_add] at this; omega)
    obtain ⟨B,u,f,cb,pb⟩ := jh (fun x => by
      have := bound x; rw [map_add] at this; omega)
    have dis : Disjoint A B := by
      intro C ma mb R hR
      have a : R ∈ A := ma hR
      have b : R ∈ B := mb hR
      obtain ⟨x,m⟩ := t.nonempty a
      have l := mass_hit a m; have r := mass_hit b m
      rw [e,visits_sites] at l; rw [f,visits_sites] at r
      have := bound x; rw [map_add] at this; omega
    refine ⟨A ∪ B,by rw [map_add]; exact t.union u dis,
      by rw [mass,sum_union dis,map_add,← e,← f]; rfl,
      by rw [card_union_of_disjoint dis,ca,cb,map_add],?_⟩
    intro R m
    rcases mem_union.mp m with a | b
    · obtain ⟨x,y,K,W,p,c,d,r,j⟩ := pa R a
      exact ⟨_,_,_,W+links Q,p,c,by rw [map_add]; omega,by rw [map_add]; omega,
        by rw [← add_assoc,j,map_add]⟩
    · obtain ⟨x,y,K,W,p,c,d,r,j⟩ := pb R b
      exact ⟨_,_,_,W+links P,p,c,by rw [map_add]; omega,by rw [map_add]; omega,
        by rw [← add_assoc,j,map_add,add_comm]⟩

theorem sum_mono_nat {I : Type} {A : Finset I} {f g : I → ℕ}
    (h : ∀ i ∈ A, f i ≤ g i) : ∑ i ∈ A, f i ≤ ∑ i ∈ A, g i := by
  induction A using Finset.induction_on with
  | empty => exact le_rfl
  | @insert i A n ih =>
    rw [sum_insert n,sum_insert n]
    exact Nat.add_le_add (h _ (mem_insert_self _ _)) (ih fun _ m => h _ (mem_insert_of_mem m))

theorem sum_floor {I : Type} {A : Finset I} {f : I → ℕ} {n : ℕ}
    (h : ∀ i ∈ A, n ≤ f i) : A.card * n ≤ ∑ i ∈ A, f i := by
  rw [← sum_const_nat (f:=fun _ => n) (s:=A) fun _ _ => rfl]
  exact sum_mono_nat h

omit [Fintype V] in
theorem mass_order (A : Parts V) : order (mass A) = ∑ S ∈ A, S.card := by
  simp only [mass,map_sum,pool_order]

def loadAt (A : Parts V) (U : Finset V) := ∑ R ∈ A, (R \ U).card

omit [Fintype V] in
theorem outside_count (U S : Finset V) :
    (pool S).1 (fun x => if x ∈ U then 0 else 1) = (S \ U).card := by
  let f := fun x => if x ∈ U then 0 else 1
  let eval : Tally V →+ ℕ := ⟨⟨fun P => P.1 f,rfl⟩,fun _ _ => rfl⟩
  change eval (pool S) = _
  rw [pool,map_sum]
  have e : S \ U = S.filter (fun x => x ∉ U) := by ext; simp
  rw [e,← sum_const_nat (f:=fun _ => 1) (m:=1) (s:=S.filter (fun x => x ∉ U))
    (fun _ _ => rfl) |>.trans (Nat.mul_one _),sum_filter]
  apply sum_congr rfl
  intro x _
  change (if x ∈ U then 0 else 1) = _
  by_cases m : x ∈ U <;> simp [m]

theorem Forest.load (f : Forest A P) (U : Finset V) :
    loadAt A U + U.card = Fintype.card V := by
  let e : Tally V →+ ℕ := ⟨⟨fun P => P.1 (fun x => if x ∈ U then 0 else 1),rfl⟩,
    fun _ _ => rfl⟩
  have eval (R : Finset V) : e (pool R) = (R \ U).card := outside_count U R
  have h := congrArg e (show mass A = pool univ from f.total)
  rw [mass,map_sum,eval] at h
  simp only [eval] at h
  rw [loadAt,h,card_sdiff_add_card_eq_card (subset_univ _),card_univ]

end
end Bermond
end Chapter21

/- 22. Initializing the protected forest -/
section Chapter22
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- Use the selected links as the locked tags of the non-main
   cycles. The main cycle is kept closed until the very last move. -/
variable {V : Type} [Fintype V] {k : ℕ} {H : Tally V}

namespace Selection
variable (s : Selection H k)

def source : Stock V (Option (Fin k)) where
  cycle := fun j => j.elim s.C s.cycle
  tag := fun j => j.elim 0 s.arc
  ord := s.C + ∑ i, s.rest i
  ham := by rintro (_|i); exact s.main; exact s.other i
  pinned := by
    rintro (_|i)
    · exact .inl rfl
    · exact .inr ⟨_,_,s.tail_neq i,rfl⟩
  owned := by
    rintro (_|i) x y e
    · change 0 < uses x y 0 at e; simp at e
    · change 0 < uses x y (s.rest i + s.arc i)
      change 0 < uses x y (s.arc i) at e
      rw [map_add]; omega
  simple := by
    have := s.simple; rw [s.total''] at this; exact this.left
  total := by
    rw [Fintype.sum_option,Fintype.sum_option]
    change s.C + (∑ i, s.cycle i) = s.C + (∑ i, s.rest i) + (0 + s.marked)
    rw [← s.total',zero_add,← s.total'']
  size := by have := s.large; omega

theorem allLinks : (∑ i, s.source.cycle i) = H := by
  rw [Fintype.sum_option]; exact s.total'.symm

theorem locked : (∑ i, s.source.tag i) = s.marked := by
  rw [Fintype.sum_option]
  exact zero_add s.marked

theorem apart : Simple (s.marked + s.source.ord) := by
  rw [add_comm,← s.locked,← s.source.total,s.allLinks]
  exact s.simple

theorem tips : Pairs (pool s.X + pool s.heads) s.marked := by
  rw [← s.src_sum,← s.heads_sum,← sum_add_distrib]
  exact Pairs.sum fun _ _ => .edge _ _

theorem pins (c : V) :
    s.source.pins c = (if c ∈ s.Y then 0 else 1) + (if c ∈ s.heads then 1 else 0) := by
  rw [Stock.pins,s.locked,s.tips.degrees,map_add,pool_visits,pool_visits]
  simp [X]

def root (c : V) : Prop := c ∈ s.Y ∧ c ∉ s.heads
def leaf (c : V) : Prop := c ∈ s.X ∧ c ∉ s.heads
def rooted (R : Finset V) : Prop := ∃ c ∈ R, s.root c

theorem freeRoot {c : V} (h : s.root c) : s.source.pins c = 0 := by
  rw [s.pins,ite_eq_left h.1,ite_eq_right h.2]
theorem freeLeaf {c : V} (h : s.leaf c) : s.source.pins c = 1 := by
  rw [s.pins,ite_eq_right (mem_compl.mp h.1),ite_eq_right h.2]
theorem rootU : s.root s.u := by
  refine ⟨s.block.uIn,?_⟩
  intro m; obtain ⟨i,_,e⟩ := mem_image.mp m
  exact (s.forbid i).1 e

theorem linear : Routes (pool s.Y) (pool s.headsᶜ) (sky V + s.marked) := by
  obtain ⟨T,g,e⟩ := s.growAll
  have ends : pool s.headsᶜ = T + pt s.v + pt s.u := by
    apply add_right_cancel (b:=pool s.heads)
    rw [pool_compl,← e]
    ac_rfl
  have r := ((g.routes (Routes.isolates s.regular)).add
    (.path (Path.one (a:=s.v)))).add (.path (Path.one (a:=s.u)))
  rw [ends,← s.regular_total]
  have z : sky V = pool s.X + (pool s.regular + pt s.v + pt s.u) := by
    rw [s.regular_total]; exact (pool_compl s.Y).symm
  rw [z]
  convert r using 1
  unfold pool
  ac_rfl

end Selection

omit [Fintype V] in
theorem Path.neighbour {a b : V} {K : Tally V} {R : Finset V}
    (p : Path a b K) (e : sites K = pool R) (n : 2 ≤ R.card) :
    ∃ d ∈ R, d ≠ b ∧ 0 < uses b d (links K) := by
  obtain ⟨d,P,h,t⟩ := p.peel.resolve_left (by
    rintro ⟨_,q⟩; rw [q,sites_pt] at e
    have := congrArg order e; simp at this; omega)
  rw [t,map_add,map_add,sites_bond,add_zero,sites_pt] at e
  have m : b ∈ R := point_in ((add_comm _ _).trans e)
  have f : sites P = pool (R.erase b) := add_right_cancel (e.trans (pool_erase m).symm)
  obtain ⟨ne,j⟩ := mem_erase.mp (h.inPool f).2
  refine ⟨d,j,ne,?_⟩
  rw [t,uses_links,map_add,map_add,flip d b]
  have := use_same b d; omega

namespace Selection

variable (s : Selection H k)

def lone (S : Finset V) := ∃ x, S = {x} ∧ s.root x

def pending (S : Finset V) := 2 ≤ S.card ∧
  ∃ c ∈ S, ∃ d ∈ S, ∃ b ∈ S, c ≠ d ∧ c ≠ b ∧ s.leaf b ∧
    s.source.pins c = 1 ∧ 0 < uses c d s.marked

theorem touched {a b : V} (h : 0 < uses a b s.marked) : 0 < s.source.pins a := by
  rw [Stock.pins,s.locked,deg]
  exact lt_of_lt_of_le h (sum_hit (f:=fun v => uses a v s.marked) (mem_univ b))

theorem trail {a b : V} {K W : Tally V} {R : Finset V}
    (p : Path a b K) (e : sites K = pool R) (ha : a ∈ s.Y) (hb : b ∉ s.heads)
    (edges : links K + W = s.marked) : s.lone R ∨ s.pending R := by
  obtain ⟨ma,mb⟩ := p.inPool e
  by_cases len : 2 ≤ R.card
  · have ne := p.endsOff e len
    obtain ⟨d,m,dn,ud⟩ := p.rev.neighbour e len
    have ge : 0 < uses a d s.marked := by rw [← edges,map_add]; omega
    obtain ⟨z,_,_,uz⟩ := p.neighbour e len
    have ze : 0 < uses b z s.marked := by rw [← edges,map_add]; omega
    have pa := s.touched ge
    have pb := s.touched ze
    rw [s.pins,ite_eq_left ha] at pa
    rw [s.pins,ite_eq_right hb] at pb
    refine .inr ⟨len,a,ma,d,m,b,mb,Ne.symm dn,ne,⟨mem_compl.mpr ?_,hb⟩,?_,ge⟩
    · intro t; rw [ite_eq_left t] at pb; omega
    · rw [s.pins,ite_eq_left ha]; split_ifs at pa ⊢ <;> omega
  · have le : R.card ≤ 1 := by omega
    have ab := card_le_one.mp le a ma b mb
    refine .inl ⟨a,?_,ha,ab.symm ▸ hb⟩
    ext x; exact ⟨fun m => mem_singleton.mpr (card_le_one.mp le _ m _ ma),
      fun m => (mem_singleton.mp m).symm ▸ ma⟩

theorem firstForest :
    ∃ A : Parts V, Forest A s.marked ∧ A.card = s.Y.card ∧
      ∀ R ∈ A, s.lone R ∨ s.pending R := by
  obtain ⟨A,t,e,n,w⟩ := s.linear.parts (by
    intro x; have := congrArg (visits x) s.marked_bare
    simp at this
    simp [this])
  have linksF : links (sky V + s.marked) = s.marked := by
    rw [map_add,sky_links,zero_add]; simpa [s.marked_bare] using split s.marked
  rw [linksF] at t w
  rw [map_add,sky_sites,s.marked_bare,add_zero] at e
  rw [pool_order] at n
  refine ⟨A,⟨t,e⟩,n,?_⟩
  intro R m
  obtain ⟨a,b,K,W,p,h,ha,hb,eg⟩ := w _ m
  rw [pool_visits] at ha hb
  exact s.trail p h (by split_ifs at ha; assumption; omega)
    (by split_ifs at hb with t; exact mem_compl.mp t; omega) eg

end Selection

omit [Fintype V] in
theorem Tree.alone {R : Finset V} {P : Tally V} {x : V} (t : Tree R P)
    (m : x ∈ R) (n : ∀ y, uses x y P = 0) : R = {x} := by
  induction t with
  | one => rw [mem_singleton.mp m]
  | @join S T P Q a b _ _ ha hb _ i j =>
    rcases mem_union.mp m with h|h
    · have eq := i h (fun y => by have := n y; rw [map_add,map_add] at this; omega)
      have ex : a = x := mem_singleton.mp (eq ▸ ha)
      have := n b; rw [map_add,ex] at this
      have := use_same x b; omega
    · have eq := j h (fun y => by have := n y; rw [map_add,map_add] at this; omega)
      have ex : b = x := mem_singleton.mp (eq ▸ hb)
      have := n a; rw [map_add,ex,flip a x] at this
      have := use_same x a; omega

theorem Selection.isolated (s : Selection H k) {A : Parts V} (f : Forest A s.marked) :
    {s.u} ∈ A := by
  obtain ⟨R,m,h⟩ := f.locate s.u
  obtain ⟨L,sl,t⟩ := f.trees
  have eq := (t _ m).alone h (by
    intro y
    have low := sum_hit (f:=fun T => uses s.u y (L T)) m
    rw [← map_sum,sl] at low
    by_contra n
    have a := s.touched (a:=s.u) (b:=y) (by omega)
    rw [s.freeRoot s.rootU] at a; omega)
  rwa [← eq]

theorem choose_part {I : Type} {A : Finset I} {m : ℕ} (h : m ≤ A.card) :
    ∃ B ⊆ A, B.card = m := by
  induction m generalizing A with
  | zero => exact ⟨∅,empty_subset _,card_empty⟩
  | succ m ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨B,hB,z⟩ := ih (A:=A.erase i) (by rw [card_erase_of_mem hi]; omega)
    exact ⟨insert i B,insert_subset hi (hB.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem (fun n => notMem_erase _ _ (hB n)),z]⟩

theorem reserve_part {I : Type} {A : Finset I} {i : I} (u : i ∈ A)
    {m : ℕ} (h : m ≤ A.card) :
    ∃ B ⊆ A, B.card = m ∧ (0 < m → i ∈ B) := by
  cases m with
  | zero => exact ⟨∅,empty_subset _,card_empty,fun n => False.elim (by omega)⟩
  | succ m =>
    obtain ⟨B,hB,z⟩ := choose_part (m:=m) (A:=A.erase i) (by rw [card_erase_of_mem u]; omega)
    exact ⟨insert i B,insert_subset u (hB.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem (fun n => notMem_erase _ _ (hB n)),z],
      fun _ => mem_insert_self _ _⟩

theorem State.Step.mem {I : Type} [Fintype I] {D : Stock V I} {p z : State D}
    {i j : I} {c x y : V} (h : State.Step p z i c x y) :
    j ∈ z.O ↔ j = i ∨ j ∈ p.O := by rw [h.opened,mem_insert]

theorem State.Step.card {I : Type} [Fintype I] {D : Stock V I} {p z : State D}
    {i : I} {c x y : V} (h : State.Step p z i c x y) :
    z.O.card = p.O.card + 1 := by rw [h.opened,card_insert_of_notMem h.unopened]

namespace Selection
variable {s : Selection H k}

abbrev Play (s : Selection H k) := State s.source

def available (p : State s.source) := p.Oᶜ.erase none

/-- q counts the eligible non-main cycles. The second equation tracks
    the size of the forest without a truncated subtraction. -/
structure Stage (s : Selection H k) (p : State s.source) (A : Parts V) (q : ℕ) : Prop where
  forest : Forest A (s.marked + p.M)
  main : none ∉ p.O
  count : p.O.card + q = k
  parts : A.card + 2*k = Fintype.card V + q

namespace Stage
variable {p z : State s.source} {A : Parts V} {q : ℕ} {S T : Finset V}
  {i : Option (Fin k)} {c x y : V}

theorem size (h : Stage s p A q) : (available p).card = q := by
  rw [available,card_erase_of_mem (mem_compl.mpr h.main),card_compl,
    Fintype.card_option,Fintype.card_fin]
  have := h.count; omega

theorem avoid (h : Stage s p A q) (bad : Finset V)
    (hc : c ∉ p.U) (room : bad.card + s.source.pins c < 2*q) :
    ∃ i x y z, i ≠ none ∧ y ∉ bad ∧ State.Step p z i c x y := by
  have dis : Disjoint p.O (available p) := disjoint_left.mpr
    fun _ m n => mem_compl.mp (mem_erase.mp n).2 m
  obtain ⟨i,hi,x,y,z,n,w⟩ := p.avoid (available p) bad dis hc (by rw [h.size]; exact room)
  exact ⟨i,x,y,z,(mem_erase.mp hi).1,n,w⟩

theorem step (h : Stage s p A (q+1)) (move : State.Step p z i c x y)
    (ni : i ≠ none) (m : S ∈ A) (n : T ∈ A) (ne : S ≠ T)
    (hc : c ∈ S) (hy : y ∈ T) :
    Stage s z (Forest.merge A S T) q := by
  have := h.count; have := h.parts; have := h.forest.merge_card m n ne
  refine ⟨?_,?_,?_,by omega⟩
  · rw [move.matching,← add_assoc]; exact h.forest.join m n ne hc hy
  · rw [move.mem]; exact not_or.mpr ⟨Ne.symm ni,h.main⟩
  · rw [move.card]; omega

theorem lower (h : Stage s p A q) : 3 + q ≤ A.card := by
  have := s.large; have := h.parts; omega

theorem load (h : Stage s p A q) : loadAt A p.U = A.card + q := by
  have := h.forest.load p.U; have := p.sizeUsed; have := h.count; have := h.parts; omega

end Stage
end Selection

end
end Bermond
end Chapter22

/- 23. Attaching positive paths -/
section Chapter23
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- Attach the positive-length paths to rooted trees, keeping a
   prescribed collection of isolated roots in reserve. -/
variable {V : Type} [Fintype V] {k : ℕ} {H : Tally V}
namespace Selection
variable (s : Selection H k)

def fresh (p : State s.source) (S : Finset V) := ∀ x ∈ S, x ∉ p.U
def single (p : State s.source) (S : Finset V) := s.lone S ∧ s.fresh p S
def spare (p : State s.source) (S : Finset V) := ∃ x ∈ S \ p.U, s.leaf x
def good (p : State s.source) (S : Finset V) :=
  s.rooted S ∧ (s.single p S ∨ s.spare p S)

structure Reserve (s : Selection H k) (p : State s.source) (A W : Parts V) : Prop where
  subset : W ⊆ A
  alone : ∀ S ∈ W, s.single p S
  keep : 0 < W.card → {s.u} ∈ W

structure Graft (s : Selection H k) (p : State s.source) (A B W : Parts V) : Prop where
  stage : s.Stage p A (B.card + W.card)
  reserve : s.Reserve p A W
  subset : B ⊆ A
  unopened : ∀ S ∈ B, s.pending S ∧ s.fresh p S
  done : ∀ S ∈ A, S ∉ B → s.good p S
  count : (∑ S ∈ B, S.card) + W.card ≤ 2 * (B.card + W.card)

variable {s : Selection H k} {p z : State s.source} {A B W : Parts V}
   {S T R : Finset V} {i : Option (Fin k)} {c x y : V}

theorem single.card (h : s.single p S) : S.card = 1 := by
  obtain ⟨x,e,_⟩ := h.1; rw [e,card_singleton]

theorem single.goodKey (h : s.single p S) : s.good p S := by
  obtain ⟨x,e,u⟩ := h.1
  exact ⟨⟨x,by rw [e]; exact mem_singleton_self _,u⟩,.inl h⟩

theorem single.kept (h : s.single p S) (step : State.Step p z i c x y)
    (a : c ∉ S) (b : y ∉ S) : s.single z S := by
  refine ⟨h.1,?_⟩
  intro u m
  rw [step.covered,mem_insert,mem_insert]
  exact not_or.mpr ⟨fun e => a (e ▸ m),not_or.mpr ⟨fun e => b (e ▸ m),h.2 _ m⟩⟩

theorem good.kept (h : s.good p S) (step : State.Step p z i c x y)
    (a : c ∉ S) (b : y ∉ S) : s.good z S := by
  refine ⟨h.1,?_⟩
  rcases h.2 with l|⟨v,m,e⟩
  · exact .inl (l.kept step a b)
  obtain ⟨inS,out⟩ := mem_sdiff.mp m
  refine .inr ⟨v,mem_sdiff.mpr ⟨inS,?_⟩,e⟩
  rw [step.covered,mem_insert,mem_insert]
  exact not_or.mpr ⟨fun t => a (t ▸ inS),not_or.mpr ⟨fun t => b (t ▸ inS),out⟩⟩

theorem Reserve.limit (h : s.Reserve p A W) : (W.biUnion id).card ≤ W.card := by
  refine (card_biUnion_le (s:=W) (t:=id)).trans ?_
  simp only [id]
  rw [sum_const_nat (m:=1) (fun S m => (h.alone S m).card),Nat.mul_one]

theorem Reserve.avoid (_h : s.Reserve p A W) (m : y ∈ T) (n : y ∉ W.biUnion id) :
    T ∉ W := fun t => n (mem_biUnion.mpr ⟨_,t,m⟩)

theorem Reserve.pass {D : Parts V} {P : Tally V}
    (h : s.Reserve p A W) (f : Forest A P)
    (step : State.Step p z i c x y) (m : S ∈ A) (n : T ∈ A) (hc : c ∈ S) (hy : y ∈ T)
    (sub : D ⊆ W) (a : S ∉ D) (b : T ∉ D) (keep : 0 < D.card → {s.u} ∈ D) :
    s.Reserve z (Forest.merge A S T) D := by
  have inv (R : Finset V) (r : R ∈ D) : R ∈ A ∧ R ≠ S ∧ R ≠ T :=
    ⟨h.subset (sub r),fun e => a (e ▸ r),fun e => b (e ▸ r)⟩
  refine ⟨fun R r => Forest.mem_merge.mpr (.inr (inv R r)),?_,keep⟩
  intro R r
  obtain ⟨u,v,w⟩ := inv R r
  exact (h.alone _ (sub r)).kept step (fun t => v (f.unique u m t hc))
    (fun t => w (f.unique u n t hy))

theorem startGrafting (s : Selection H k) :
    ∃ (p : State s.source), ∃ A B W, s.Graft p A B W := by
  obtain ⟨A,f,size,parts⟩ := s.firstForest
  obtain ⟨p,o,u,m⟩ := s.source.initial
  let B := A.filter s.pending
  have sub : B ⊆ A := filter_subset _ _
  have one (R : Finset V) (r : R ∈ A \ B) : s.single p R := by
    obtain ⟨ma,n⟩ := mem_sdiff.mp r
    exact ⟨(parts R ma).resolve_right (fun t => n (mem_filter.mpr ⟨ma,t⟩)),
      by intro x _; rw [u]; exact notMem_empty _⟩
  have sum : (A \ B).card + (∑ R ∈ B, R.card) = Fintype.card V := by
    have e : ∑ R ∈ A \ B, R.card = (A \ B).card :=
      (sum_const_nat fun R h => (one R h).card).trans (Nat.mul_one _)
    rw [← e,sum_sdiff sub,← mass_order,f.total,sky_order]
  have sz := card_sdiff_add_card_eq_card sub
  have lower : B.card * 2 ≤ ∑ R ∈ B, R.card := sum_floor fun _ a => (mem_filter.mp a).2.1
  have len : A.card + k = Fintype.card V := size ▸ s.block.size
  have free : {s.u} ∈ A \ B := by
    refine mem_sdiff.mpr ⟨s.isolated f,fun r => ?_⟩
    have h := (mem_filter.mp r).2.1; simp at h
  have large := s.large
  obtain ⟨W,w,card,keep⟩ := reserve_part (m:=k-B.card) free (by omega)
  refine ⟨p,A,B,W,⟨?_,?_,?_,?_⟩,⟨fun _ a => (mem_sdiff.mp (w a)).1,
    fun _ a => one _ (w a),?_⟩,sub,?_,?_,by omega⟩
  · rw [m,add_zero]; exact f
  · rw [o]; exact notMem_empty _
  · rw [o,card_empty]; omega
  · omega
  · rw [card]; exact keep
  · intro R r; exact ⟨(mem_filter.mp r).2,by intro x _; rw [u]; exact notMem_empty _⟩
  · intro R r t; exact (one R (mem_sdiff.mpr ⟨r,t⟩)).goodKey

theorem Graft.advance (g : s.Graft p A B W) (m : S ∈ B) :
    ∃ (z : State s.source), ∃ L, s.Graft z L (B.erase S) W := by
  obtain ⟨⟨size,c,hc,d,hd,b,hb,cd,cb,leaf,pin,edge⟩,free⟩ := g.unopened S m
  let U := B.biUnion id
  have cu : c ∈ U := mem_biUnion.mpr ⟨_,m,hc⟩
  have du : d ∈ U.erase c := mem_erase.mpr ⟨Ne.symm cd,mem_biUnion.mpr ⟨_,m,hd⟩⟩
  let bad := ((U.erase c).erase d) ∪ W.biUnion id
  have room : bad.card + s.source.pins c < 2*(B.card + W.card) := by
    have low : U.card ≤ ∑ R ∈ B, R.card := card_biUnion_le
    have cap : bad.card ≤ ((U.erase c).erase d).card + (W.biUnion id).card := card_union_le _ _
    have := g.reserve.limit; have := g.count
    have := card_erase_add_one cu; have := card_erase_add_one du
    omega
  obtain ⟨i,x,y,z,ni,out,step⟩ := g.stage.avoid bad (free c hc) room
  have yd : y ≠ d := by
    intro e
    have := s.apart.exclusive edge
    have a := step.eligible; rw [e,this] at a; omega
  have ny : y ∉ U := fun t => out (mem_union_left _
    (mem_erase.mpr ⟨yd,mem_erase.mpr ⟨step.off,t⟩⟩))
  have nw : y ∉ W.biUnion id := fun t => out (mem_union_right _ t)
  have f := g.stage.forest
  obtain ⟨T,n,hy⟩ := f.locate y
  have un : T ∉ B := fun a => ny (mem_biUnion.mpr ⟨_,a,hy⟩)
  have ne : S ≠ T := fun e => un (e ▸ m)
  have sm := g.subset m
  have ns : S ∉ W := by
    intro t; have := (g.reserve.alone _ t).card; omega
  have st : s.Stage p A ((B.erase S).card + W.card + 1) := by
    rw [add_right_comm,card_erase_add_one m]; exact g.stage
  refine ⟨z,_,st.step step ni sm n ne hc hy,
    g.reserve.pass f step sm n hc hy (Subset.refl _) ns (g.reserve.avoid hy nw)
      g.reserve.keep,?_,?_,?_,?_⟩
  · intro R r
    obtain ⟨e,a⟩ := mem_erase.mp r
    exact Forest.mem_merge.mpr (.inr ⟨g.subset a,e,fun t => un (t ▸ a)⟩)
  · intro R r
    obtain ⟨e,a⟩ := mem_erase.mp r
    obtain ⟨q,h⟩ := g.unopened R a
    refine ⟨q,?_⟩
    intro v hv
    have nc : v ≠ c := fun j => e (f.unique (g.subset a) sm hv (j.symm ▸ hc))
    have no : v ≠ y := fun j => ny (mem_biUnion.mpr ⟨_,a,j ▸ hv⟩)
    rw [step.covered]; simp [nc,no,h v hv]
  · intro R r no
    rcases Forest.mem_merge.mp r with j|⟨a,e,t⟩
    · subst R
      obtain ⟨root,mr,ok⟩ := (g.done T n un).1
      have nb : b ≠ y := fun h => ny (mem_biUnion.mpr ⟨_,m,h ▸ hb⟩)
      exact ⟨⟨root,mem_union_right _ mr,ok⟩,
        .inr ⟨b,mem_sdiff.mpr ⟨mem_union_left _ hb,by
          rw [step.covered]; simp [Ne.symm cb,nb,free _ hb]⟩,leaf⟩⟩
    · exact (g.done R a (fun b => no (mem_erase.mpr ⟨e,b⟩))).kept step
        (fun h => e (f.unique a sm h hc)) (fun h => t (f.unique a n h hy))
  · have hn := g.count
    rw [← add_sum_erase _ _ m] at hn
    have := card_erase_add_one m
    omega

theorem Graft.all (g : s.Graft p A B W) :
    ∃ (z : State s.source), ∃ L, s.Stage z L W.card ∧ s.Reserve z L W ∧
      ∀ S ∈ L, s.good z S := by
  induction B using Finset.induction_on generalizing p A with
  | empty =>
    exact ⟨p,A,by simpa only [card_empty,zero_add] using g.stage,g.reserve,
      fun S m => g.done S m (notMem_empty _)⟩
  | @insert S B ns ih =>
    obtain ⟨z,L,h⟩ := g.advance (mem_insert_self _ _)
    rw [erase_insert ns] at h
    exact ih h

theorem rootedStage (s : Selection H k) :
    ∃ (z : State s.source), ∃ L W : Parts V,
      s.Stage z L W.card ∧ s.Reserve z L W ∧ ∀ S ∈ L, s.good z S := by
  obtain ⟨p,A,B,W,g⟩ := s.startGrafting
  obtain ⟨z,L,w⟩ := g.all
  exact ⟨z,L,W,w⟩

theorem rooted.join (h : ∀ R ∈ A, s.rooted R) (n : S ∈ A) (T : Finset V) :
    ∀ R ∈ Forest.merge A S T, s.rooted R := by
  intro R m
  rcases Forest.mem_merge.mp m with e|⟨a,_⟩
  · obtain ⟨x,b,c⟩ := h _ n
    exact ⟨x,by rw [e]; exact mem_union_left _ b,c⟩
  · exact h R a

theorem single.load (h : s.single p S) : (S \ p.U).card = 1 := by
  have e : S \ p.U = S := by
    ext x; exact ⟨fun m => (mem_sdiff.mp m).1,fun m => mem_sdiff.mpr ⟨m,h.2 _ m⟩⟩
  rw [e,h.card]

theorem good.key (h : s.good p S) : ∃ c ∈ S \ p.U, s.source.pins c ≤ 1 := by
  rcases h.2 with m|⟨c,a,b⟩
  · obtain ⟨c,t,r⟩ := h.1
    exact ⟨c,mem_sdiff.mpr ⟨t,m.2 _ t⟩,by rw [s.freeRoot r]; decide⟩
  · exact ⟨c,a,(s.freeLeaf b).le⟩

theorem good.positive (h : s.good p S) : 1 ≤ (S \ p.U).card := by
  obtain ⟨c,m,_⟩ := h.key; exact card_pos.mpr ⟨c,m⟩

theorem Reserve.outside (h : s.Reserve p A W) (st : s.Stage p A W.card) :
    3 ≤ (A \ W).card ∧ loadAt (A \ W) p.U = (A \ W).card + W.card := by
  have n := card_sdiff_add_card_eq_card h.subset
  have := st.lower
  refine ⟨by omega,?_⟩
  have each : loadAt W p.U = W.card :=
    (sum_const_nat fun R m => (h.alone R m).load).trans (Nat.mul_one _)
  have both : loadAt (A \ W) p.U + loadAt W p.U = loadAt A p.U := sum_sdiff h.subset
  rw [st.load] at both; omega

end Selection

end
end Bermond
end Chapter23

/- 24. Saving the last opening -/
section Chapter24
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- Saving the main cut. Large reserve sets, the one-reserve case,
   and no reserves are treated separately. -/
variable {V : Type} [Fintype V] {k : ℕ} {H : Tally V}
namespace Selection
variable (s : Selection H k)

def finalForest :=
  ∃ (z : State s.source), ∃ (A : Parts V) (a b : V),
    z.O = univ ∧ Forest A (s.marked + z.M) ∧ (∀ R ∈ A, s.rooted R) ∧
    2 ≤ A.card ∧ z.P none + bond a b = s.C ∧ 0 < uses a b s.block.L

variable {s : Selection H k} {p z : State s.source} {A B W : Parts V}
   {S T R : Finset V} {c x y : V} {q : ℕ}

theorem finish (h : s.Stage p A 0) (roots : ∀ R ∈ A, s.rooted R)
    (step : State.Step p z none c x y) (cut : 0 < uses c x s.block.L)
    (m : S ∈ A) (hc : c ∈ S) (out : y ∉ S) : s.finalForest := by
  obtain ⟨T,n,hy⟩ := h.forest.locate y
  have ne : S ≠ T := fun e => out (e.symm ▸ hy)
  have size := h.forest.merge_card m n ne
  have nc := h.count
  have full : z.O = univ := eq_univ_of_card z.O (by
    rw [step.card,Fintype.card_option,Fintype.card_fin]; omega)
  refine ⟨z,Forest.merge A S T,c,x,full,?_,rooted.join roots m T,?_,step.first,cut⟩
  · rw [step.matching,← add_assoc]; exact h.forest.join m n ne hc hy
  · have := h.lower; omega

theorem finishRoot (h : s.Stage p A 0) (roots : ∀ R ∈ A, s.rooted R)
    (m : {s.u} ∈ A) (fresh : s.u ∉ p.U) : s.finalForest := by
  have q : Path s.w s.u (s.block.L + pt s.u + pt s.w) := Path.rev s.block.wire
  obtain ⟨x,P,_,e⟩ := q.peel.resolve_left (fun f => s.block.wu f.1.symm)
  have hit : 0 < uses s.u x s.block.L := by
    have := congrArg (uses s.u x) e
    rw [flip x s.u] at this
    simp only [map_add,use_pt,add_zero] at this
    have := use_same s.u x; omega
  have main : 0 < uses s.u x s.C := by
    rw [s.block.edges,map_add,uses_links]; omega
  obtain ⟨y,z,t⟩ := p.force h.main fresh (s.freeRoot s.rootU) main
  exact finish h roots t hit m (mem_singleton_self _) (fun n => t.off (mem_singleton.mp n))

theorem alongX (s : Selection H k) (v : c ∈ s.X)
    (e : 0 < uses c x s.C) : 0 < uses c x s.block.L := by
  have clean : visits c s.block.R = 0 := by
    rw [← visits_sites,s.block.pts,pool_visits]
    exact ite_eq_right (fun m => mem_compl.mp v (mem_erase.mp m).2)
  have a : uses c x (bond s.u s.v) = 0 := by
    have t : s.u ≠ c := fun j => mem_compl.mp v (j ▸ s.block.uIn)
    have w : s.v ≠ c := fun j => mem_compl.mp v (j ▸ s.block.vIn)
    simp [use_bond,t,w]
  rw [s.block.edges,map_add,map_add,uses_links,uses_links,s.block.path.avoids clean] at e
  change 0 < 0 + uses c x (bond s.u s.v) + uses c x s.block.L at e
  omega

theorem finishLeaf (h : s.Stage p A 0) (roots : ∀ R ∈ A, s.rooted R)
    (m : S ∈ A) (v : s.spare p S) (size : (S \ p.U).card = 1) : s.finalForest := by
  obtain ⟨c,mc,l⟩ := v
  obtain ⟨hc,free⟩ := mem_sdiff.mp mc
  have room : (∅ : Finset V).card + s.source.pins c < 2*({none} : Finset (Option (Fin k))).card :=
    by rw [card_empty,s.freeLeaf l,card_singleton]; decide
  obtain ⟨i,hi,x,y,z,_,step⟩ := p.avoid {none} ∅ (disjoint_singleton_right.mpr h.main) free room
  have e := mem_singleton.mp hi
  subst i
  have hit : 0 < uses c x s.C := by
    change 0 < uses c x (s.source.cycle none)
    rw [← step.first,map_add]; have := use_same c x; omega
  refine finish h roots step (s.alongX l.1 hit) m hc ?_
  intro ny
  exact step.off (card_le_one.mp size.le _ (mem_sdiff.mpr ⟨ny,step.fresh⟩) _ mc)

theorem finishZero (h : s.Stage p A 0) (good : ∀ R ∈ A, s.good p R) : s.finalForest := by
  obtain ⟨S,m,hc⟩ := h.forest.locate s.u
  have roots : ∀ R ∈ A, s.rooted R := fun _ a => (good _ a).1
  rcases (good _ m).2 with one | leaf
  · obtain ⟨v,e,_⟩ := one.1
    have uv : s.u = v := mem_singleton.mp (e ▸ hc)
    have eq : S = {s.u} := by rw [e,uv]
    exact finishRoot h roots (eq ▸ m) (one.2 _ hc)
  · apply finishLeaf h roots m leaf
    have le : (A.erase S).card * 1 ≤ loadAt (A.erase S) p.U :=
      sum_floor (fun _ n => (good _ (mem_erase.mp n).2).positive)
    have cover : (S \ p.U).card + loadAt (A.erase S) p.U = A.card := by
      rw [loadAt,← add_zero A.card,← h.load,loadAt]
      exact add_sum_erase _ (fun R => (R \ p.U).card) m
    have := card_erase_add_one m; have := (good _ m).positive; omega

theorem spend (h : s.Stage p A q) (roots : ∀ R ∈ A, s.rooted R)
    (w : s.Reserve p A W) (size : W.card = q+1) : s.finalForest := by
  induction q generalizing p A W with
  | zero =>
    have m := w.keep (by omega)
    exact finishRoot h roots (w.subset m) ((w.alone _ m).2 _ (mem_singleton_self _))
  | succ q ih =>
    have u := w.keep (by omega)
    obtain ⟨S,m⟩ := card_pos.mp
      (show 0 < (W.erase {s.u}).card by rw [card_erase_of_mem u]; omega)
    obtain ⟨ne,a⟩ := mem_erase.mp m
    have n := w.subset a
    have single := w.alone _ a
    obtain ⟨c,e,r⟩ := single.1
    have hc : c ∈ S := by rw [e]; exact mem_singleton_self _
    let D := W.erase S
    have sz : D.card = q + 1 := by dsimp [D]; rw [card_erase_of_mem a]; omega
    have new : 0 < D.card → {s.u} ∈ D := fun _ => mem_erase.mpr ⟨Ne.symm ne,u⟩
    have wr : s.Reserve p A D := ⟨fun _ t => w.subset (mem_erase.mp t).2,
      fun _ t => w.alone _ (mem_erase.mp t).2,new⟩
    obtain ⟨i,x,y,z,ni,out,step⟩ := h.avoid (D.biUnion id) (single.2 _ hc)
      (by rw [s.freeRoot r]; have := wr.limit; omega)
    obtain ⟨T,mt,hy⟩ := h.forest.locate y
    have diff : S ≠ T := by
      intro t; exact step.off (mem_singleton.mp ((t.symm.trans e) ▸ hy))
    exact ih (h.step step ni n mt diff hc hy) (rooted.join roots n T)
      (w.pass h.forest step n mt hc hy (erase_subset _ _) (notMem_erase _ _)
        (wr.avoid hy out) new) sz

theorem finishMany (h : s.Stage p A W.card) (w : s.Reserve p A W)
    (good : ∀ R ∈ A, s.good p R) (size : 2 ≤ W.card) : s.finalForest := by
  obtain ⟨len,load⟩ := w.outside h
  have small : ∃ S ∈ A \ W, (S \ p.U).card < W.card := by
    by_contra n
    have low : (A \ W).card * W.card ≤ loadAt (A \ W) p.U := by
      exact sum_floor fun S m => Nat.le_of_not_gt (fun t => n ⟨S,m,t⟩)
    have bound := Nat.mul_le_mul_right (W.card - 1) len
    have eq : (A \ W).card * W.card =
        (A \ W).card * (W.card-1) + (A \ W).card := by
      rw [← Nat.mul_succ,show (W.card-1).succ = W.card by omega]
    omega
  obtain ⟨S,m,sz⟩ := small
  obtain ⟨a,no⟩ := mem_sdiff.mp m
  obtain ⟨c,mc,deg⟩ := (good S a).key
  obtain ⟨hc,free⟩ := mem_sdiff.mp mc
  let bad := ((S \ p.U).erase c) ∪ W.biUnion id
  have room : bad.card + s.source.pins c < 2 * W.card := by
    have cap : bad.card ≤ ((S \ p.U).erase c).card + (W.biUnion id).card :=
      card_union_le _ _
    have := w.limit; have := card_erase_add_one mc; omega
  obtain ⟨i,x,y,z,ni,out,step⟩ := h.avoid bad free room
  have ny : y ∉ S := fun t => out (mem_union_left _
    (mem_erase.mpr ⟨step.off,mem_sdiff.mpr ⟨t,step.fresh⟩⟩))
  obtain ⟨T,n,hy⟩ := h.forest.locate y
  have ne : S ≠ T := fun e => ny (e.symm ▸ hy)
  have un := w.avoid hy (fun t => out (mem_union_right _ t))
  have shrunk : s.Stage p A ((W.card-1)+1) := by rw [Nat.sub_add_cancel (by omega)]; exact h
  exact spend (shrunk.step step ni a n ne hc hy)
    (rooted.join (fun _ m => (good _ m).1) a T)
    (w.pass h.forest step a n hc hy (Subset.refl _) no un w.keep) (by omega)

theorem finishAtOne (h : s.Stage p A 1) (good : ∀ R ∈ A, s.good p R)
    (u : {s.u} ∈ A) (freeU : s.u ∉ p.U)
    (m : S ∈ A) (su : S ≠ {s.u}) (a : (S \ p.U).card = 1)
    (n : T ∈ A) (tu : T ≠ {s.u}) (b : (T \ p.U).card = 1)
    (ne : S ≠ T) (alt : s.single p S ∨ s.spare p T) : s.finalForest := by
  obtain ⟨c,mC,pin⟩ := (good S m).key
  obtain ⟨hc,free⟩ := mem_sdiff.mp mC
  have off : s.u ∉ S := fun e => su (h.forest.unique m u e (mem_singleton_self _))
  have cu : c ≠ s.u := fun e => off (e ▸ hc)
  let bad : Finset V := if s.single p S then {s.u} else ∅
  have room : bad.card + s.source.pins c < 2 * 1 := by
    by_cases one : s.single p S
    · obtain ⟨v,e,r⟩ := one.1
      have cv : c = v := mem_singleton.mp (e ▸ hc)
      rw [show bad = {s.u} from ite_eq_left one,cv,s.freeRoot r,card_singleton]; decide
    · rw [show bad = ∅ from ite_eq_right one,card_empty]; omega
  obtain ⟨i,x,y,z,ni,no,step⟩ := h.avoid bad free room
  have ny : y ∉ S :=
    fun m => step.off (card_le_one.mp a.le _ (mem_sdiff.mpr ⟨m,step.fresh⟩) _ mC)
  obtain ⟨D,d,hy⟩ := h.forest.locate y
  have st := h.step step ni m d (fun e => ny (e.symm ▸ hy)) hc hy
  have roots : ∀ R ∈ Forest.merge A S D, s.rooted R :=
    rooted.join (fun _ t => (good _ t).1) m D
  by_cases e : y = s.u
  · have spare := alt.resolve_left (by
      intro one; apply no
      rw [show bad = {s.u} from ite_eq_left one,e]; exact mem_singleton_self _)
    have du : D = {s.u} := h.forest.unique d u hy (mem_singleton.mpr e)
    have keep : T ∈ Forest.merge A S D :=
      Forest.mem_merge.mpr (.inr ⟨n,Ne.symm ne,fun j => tu (j.trans du)⟩)
    have clean : T \ z.U = T \ p.U := by
      have ct : c ∉ T := fun m' => ne (h.forest.unique m n hc m')
      have yt : y ∉ T := fun m' => tu ((h.forest.unique n d m' hy).trans du)
      ext v
      by_cases vv : v ∈ T
      · have vc : v ≠ c := fun j => ct (j ▸ vv)
        have vy : v ≠ y := fun j => yt (j ▸ vv)
        simp [step.covered,vv,vc,vy]
      · simp [vv]
    apply finishLeaf st roots keep
    · rw [Selection.spare,clean]; exact spare
    · rw [clean,b]
  · have keep : {s.u} ∈ Forest.merge A S D := Forest.mem_merge.mpr
      (.inr ⟨u,Ne.symm su,fun j => e (mem_singleton.mp (j.symm ▸ hy))⟩)
    exact finishRoot st roots keep (by rw [step.covered]; simp [Ne.symm e,Ne.symm cu,freeU])

private theorem oneSlot (len : 2 ≤ B.card) (pos : ∀ R ∈ B, 1 ≤ (R \ p.U).card)
    (n : loadAt B p.U = B.card + 1) : ∃ S ∈ B, (S \ p.U).card = 1 := by
  by_contra no
  have m : B.card * 2 ≤ loadAt B p.U := by
    refine sum_floor (fun R h => ?_)
    have := pos R h
    have ne : (R \ p.U).card ≠ 1 := fun e => no ⟨_,h,e⟩
    omega
  omega

theorem finishOne (h : s.Stage p A W.card) (w : s.Reserve p A W)
    (good : ∀ R ∈ A, s.good p R) (size : W.card = 1) : s.finalForest := by
  obtain ⟨len,load⟩ := w.outside h
  let D := A \ W
  have pos : ∀ R ∈ D, 1 ≤ (R \ p.U).card := fun _ m => (good _ (mem_sdiff.mp m).1).positive
  have aux : 3 ≤ D.card := len
  rw [size] at h load
  obtain ⟨S,m,ms⟩ := oneSlot (p:=p) (by omega) pos load
  have card : (D.erase S).card + 1 = D.card := card_erase_add_one m
  have small : loadAt (D.erase S) p.U = (D.erase S).card + 1 := by
    have e : (S \ p.U).card + loadAt (D.erase S) p.U = loadAt D p.U :=
      add_sum_erase _ (fun R => (R \ p.U).card) m
    change loadAt D p.U = D.card + 1 at load
    omega
  obtain ⟨T,n,mt⟩ := oneSlot (p:=p) (by omega)
    (fun R r => pos R (mem_erase.mp r).2) small
  have mu := w.keep (by omega)
  have u := w.subset mu
  have free := (w.alone _ mu).2 _ (mem_singleton_self _)
  obtain ⟨ma,mw⟩ := mem_sdiff.mp m
  obtain ⟨ne,t⟩ := mem_erase.mp n
  obtain ⟨na,nw⟩ := mem_sdiff.mp t
  have su : S ≠ {s.u} := fun e => mw (e.symm ▸ mu)
  have tu : T ≠ {s.u} := fun e => nw (e.symm ▸ mu)
  rcases (good _ na).2 with one | leaf
  · exact finishAtOne h good u free na tu mt ma su ms ne (.inl one)
  · exact finishAtOne h good u free ma su ms na tu mt (Ne.symm ne) (.inr leaf)

theorem construct (s : Selection H k) : s.finalForest := by
  obtain ⟨p,A,W,h,w,good⟩ := s.rootedStage
  by_cases z : W.card = 0
  · rw [z] at h; exact finishZero h good
  by_cases u : W.card = 1
  · exact finishOne h w good u
  exact finishMany h w good (by omega)

end Selection

end
end Bermond
end Chapter24

/- 25. The linear scan for main marks -/
section Chapter25
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- A striped path is given as a sequence of nonempty unmarked
   sections. The separating edges are marked with alternating labels. -/
variable {V : Type} {a b c d x y z : V} {P Q E : Tally V}

abbrev Paint (V : Type) := Bool → Tally V
def pile (F : Paint V) := F true + F false
def dab (t : Bool) (P : Tally V) (F : Paint V) : Paint V :=
  fun l => if l = t then P + F l else F l

@[simp] theorem pile_dab (t : Bool) (P : Tally V) (F : Paint V) :
    pile (dab t P F) = P + pile F := by
  cases t <;> simp [pile,dab] <;> ac_rfl
@[simp] theorem pile_zero : pile (0 : Paint V) = 0 := by simp [pile]

inductive Stripe : V → V → Tally V → Bool → Paint V → Prop
  | plain {a b : V} {P : Tally V} (t : Bool) : Path a b P → Stripe a b P t 0
  | mark {a b x y : V} {P Q : Tally V} {t : Bool} {F : Paint V} (p : Path a x P) (q : Stripe y b Q (!t) F) :
      Stripe a b (P + Q + bond x y) t (dab t (bond x y) F)

namespace Stripe
variable {F : Paint V} {t : Bool}

theorem path (h : Stripe a b P t F) : Path a b P := by
  induction h with
  | plain _ p => exact p
  | mark p _ i => exact p.concat i

theorem before (h : Stripe c d Q t F) (p : Path a b P) :
    Stripe a d (P + Q + bond b c) t F := by
  cases h with
  | plain _ q => exact .plain _ (p.concat q)
  | mark l r =>
    convert (p.concat l |> fun z => Stripe.mark z r) using 1
    ac_rfl

theorem after (h : Stripe a b P t F) (q : Path c d Q) :
    Stripe a d (P + Q + bond b c) t F := by
  induction h with
  | plain _ p => exact .plain _ (p.concat q)
  | mark l _ ih =>
    convert Stripe.mark l ih using 1
    ac_rfl

theorem bare (h : Stripe a b P t F) (l : Bool) : sites (F l) = 0 := by
  induction h with
  | plain => simp
  | @mark _ _ _ _ _ _ t F _ _ ih =>
    by_cases z : l=t
    · rw [dab,ite_eq_left z,map_add,sites_bond,zero_add,ih]
    · rw [dab,ite_eq_right z,ih]

theorem budget [Fintype V] (h : Stripe a b P t F) (l : Bool) (c : V) :
    deg c (F l) + (if l = t then 0 else visits c (pt a)) ≤ visits c P := by
  induction h with
  | @plain a b P t p =>
    have h : visits c (pt a) ≤ visits c P := by
      by_cases n : a = c
      · subst a; simpa using (Nat.succ_le_of_lt p.first)
      · simp [n]
    simp only [Pi.zero_apply,deg_zero,zero_add]; split <;> omega
  | @mark a b x y P Q t F p q ih =>
    have hx : visits c (pt x) ≤ visits c P := by
      by_cases n : x = c
      · subst x; simpa using (Nat.succ_le_of_lt p.last)
      · simp [n]
    have ha : visits c (pt a) ≤ visits c P := by
      by_cases n : a = c
      · subst a; simpa using (Nat.succ_le_of_lt p.first)
      · simp [n]
    rw [map_add,map_add,visit_bond,add_zero]
    by_cases e : l=t
    · have n : l ≠ !t := by rw [e]; cases t <;> decide
      rw [ite_eq_right n] at ih
      rw [ite_eq_left e,dab,ite_eq_left e,deg_add,deg_bond]; omega
    · rw [ite_eq_right e,dab,ite_eq_right e]; omega

end Stripe

variable [Fintype V] {A : Parts V}

theorem Forest.lastPart (f : Forest A E) (x : V)
    (all : ∀ R ∈ A, x ∈ R) : A.card = 1 ∧ Tree univ E := by
  obtain ⟨S,m,h⟩ := f.locate x
  have full : S = univ := by
    ext y
    obtain ⟨T,n,j⟩ := f.locate y
    rw [f.unique m n h (all T n)]
    exact iff_of_true j (mem_univ _)
  have one : A = {S} := by
    ext R
    exact ⟨fun n => mem_singleton.mpr (f.unique n m (all R n) h),
      fun e => (mem_singleton.mp e).symm ▸ m⟩
  obtain ⟨L,sl,t⟩ := f.trees
  have g := t S m
  rw [one,sum_singleton] at sl
  rw [one,card_singleton,← sl,← full]
  exact ⟨rfl,g⟩

/-- If tight, each part must have a root on the remaining path P.
    Otherwise the part containing the current vertex a is exempt. -/
def Ahead (A : Parts V) (root : V → Prop) (a : V) (P : Tally V) (tight : Bool) :=
  ∀ R ∈ A, (tight = false ∧ a ∈ R) ∨ ∃ x ∈ R, root x ∧ 0 < visits x P

def LoadOK (root : V → Prop) (a : V) (P : Tally V) (tight : Bool) (F : Paint V) :=
  ∀ c, ¬ root c → deg c (pile F) + (if tight then visits c (pt a) else 0) ≤ visits c P

theorem load_skip (root : V → Prop) {tight : Bool} {F : Paint V}
    (ok : LoadOK root y Q false F) (x : V) :
    LoadOK root x (pt x + Q + bond x y) tight F := by
  intro c n; have := ok c n
  simp only [map_add,visit_bond,Bool.false_eq_true,ite_false] at this ⊢
  split_ifs <;> omega

theorem load_mark (root : V → Prop) {tight : Bool} {F : Paint V}
    (ok : LoadOK root y Q true F) (x : V) (must : tight = true → root x) (t : Bool) :
    LoadOK root x (pt x + Q + bond x y) tight (dab t (bond x y) F) := by
  intro c n; have h := ok c n
  rw [ite_eq_left rfl] at h
  rw [pile_dab,deg_add,deg_bond,map_add,map_add,visit_bond]
  by_cases e : tight = true
  · have ne : x ≠ c := fun j => n (j ▸ must e)
    rw [ite_eq_left e,visit_pt,ite_eq_right ne]; omega
  · rw [ite_eq_right e]; omega

omit [Fintype V] in
theorem aheadTail {root : V → Prop} {tight : Bool} {R : Finset V}
    (init : Ahead A root x (pt x + Q + bond x y) tight) (m : R ∈ A)
    (away : x ∉ R) : ∃ c ∈ R, root c ∧ 0 < visits c Q := by
  obtain ⟨c,n,k,h⟩ := (init R m).resolve_left (fun t => away t.2)
  have ne : x ≠ c := fun e => away (e.symm ▸ n)
  rw [map_add,map_add,visit_bond,visit_pt,ite_eq_right ne] at h
  exact ⟨c,n,k,by omega⟩

/-- Scan from x towards z. Mark the exit from the current part when
    that part would otherwise lose its last representative. -/
theorem scan (root : V → Prop) (q : Path z x P) (f : Forest A E)
    (tight t : Bool) (init : Ahead A root x P tight) :
    ∃ F, Stripe x z P t F ∧ Tree univ (E + pile F) ∧
      (2 ≤ A.card → pile F ≠ 0) ∧ LoadOK root x P tight F := by
  induction q generalizing A E tight t with
  | one =>
    have all : ∀ R ∈ A, z ∈ R := by
      intro R m
      rcases init R m with h | ⟨v,a,_,b⟩
      · exact h.2
      · by_cases e : z=v
        · exact e.symm ▸ a
        · simp [e] at b
    obtain ⟨size,tree⟩ := f.lastPart z all
    exact ⟨0,.plain _ .one,by rw [pile_zero,add_zero]; exact tree,by omega,by
      intro c _; rw [pile_zero,deg_zero,zero_add]; split_ifs <;> omega⟩
  | @step y Q _ x ih =>
    have rev : Q + bond y x + pt x = pt x + Q + bond x y := by rw [flip y x]; ac_rfl
    rw [rev] at init ⊢
    obtain ⟨S,m,hx⟩ := f.locate x
    by_cases skip : y ∈ S ∨ ∃ c ∈ S, root c ∧ 0 < visits c Q
    · have ahead : Ahead A root y Q false := by
        intro R n
        by_cases a : x ∈ R
        · rw [f.unique n m a hx]
          exact skip.imp_left fun v => ⟨rfl,v⟩
        · exact .inr (aheadTail init n a)
      obtain ⟨F,u,v,w,l⟩ := ih f false t ahead
      exact ⟨F,u.before .one,v,w,load_skip root l x⟩
    · obtain ⟨ys,miss⟩ := not_or.mp skip
      obtain ⟨T,n,hy⟩ := f.locate y
      have ne : S ≠ T := fun e => ys (e.symm ▸ hy)
      have next := f.join m n ne hx hy
      have ahead : Ahead (Forest.merge A S T) root y Q true := by
        intro R r
        right
        rcases Forest.mem_merge.mp r with eq|⟨a,b,_⟩
        · obtain ⟨c,u,v,l⟩ := aheadTail init n (fun j => ne (f.unique m n hx j))
          exact ⟨c,by rw [eq]; exact mem_union_right _ u,v,l⟩
        · exact aheadTail init a (fun j => b (f.unique a m j hx))
      have must : tight = true → root x := by
        intro a
        obtain ⟨c,u,v,l⟩ := (init S m).resolve_left (fun h => by rw [a] at h; simp at h)
        by_cases e : x = c
        · exact e.symm ▸ v
        · rw [map_add,map_add,visit_bond,visit_pt,ite_eq_right e] at l
          exact False.elim (miss ⟨c,u,v,by omega⟩)
      obtain ⟨F,u,v,_,l⟩ := ih next true (!t) ahead
      refine ⟨_,Stripe.mark .one u,?_,?_,load_mark root l x must t⟩
      · rw [pile_dab,← add_assoc]; exact v
      · intro _ zero
        have := congrArg (uses x y) zero
        rw [pile_dab,map_add,map_zero] at this
        have := use_same x y; omega

namespace Selection
variable {k : ℕ} {H : Tally V} (s : Selection H k)

def front := pt s.u + s.block.R + bond s.u s.v
theorem frontPath : Path s.u s.w s.front := Path.one.concat s.block.path
theorem frontPts : sites s.front = pool s.Y := by
  rw [front,map_add,map_add,sites_pt,s.block.pts,sites_bond,add_zero,add_comm]
  exact pool_erase s.block.uIn
theorem frontLinks : s.C = links s.front + links s.block.L := by
  rw [front,map_add,map_add,links_pt,zero_add,links_bond]; exact s.block.edges

def Room (F : Paint V) : Prop :=
  (∀ c l, deg c (F l) ≤ 1) ∧ (∀ c ∈ s.X, deg c (pile F) = 0) ∧
  ∀ c ∈ s.heads, deg c (pile F) ≤ 1

theorem ribbon (f : Forest A E) (roots : ∀ R ∈ A, s.rooted R) (size : 2 ≤ A.card) :
    ∃ F, Stripe s.u s.w s.front true F ∧ Tree univ (E + pile F) ∧
      pile F ≠ 0 ∧ s.Room F := by
  have visit (c : V) : visits c s.front = if c ∈ s.Y then 1 else 0 := by
    rw [← visits_sites,s.frontPts,pool_visits]
  have init : Ahead A s.root s.u s.front true := by
    intro R m
    obtain ⟨x,n,l⟩ := roots _ m
    exact .inr ⟨x,n,l,by rw [visit,ite_eq_left l.1]; decide⟩
  obtain ⟨F,z,h,more,w⟩ := scan s.root s.frontPath.rev f true true init
  refine ⟨F,z,h,more size,?_,?_,?_⟩
  · intro c l
    have := z.budget l c
    rw [visit] at this
    split_ifs at this <;> omega
  · intro c m
    have v := mem_compl.mp m
    have := w c (fun j => v j.1)
    rw [visit,ite_eq_right v] at this; omega
  · intro c m
    have := w c (fun j => j.2 m)
    rw [visit] at this; split_ifs at this <;> omega

end Selection

end
end Bermond
end Chapter25

/- 26. Two labels and a spanning tree -/
section Chapter26
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- Label the selected paths from the heads back towards the tails.
   Each new tail is untouched and at most one label is used at its
   head. The equations retain the index of the cycle being served. -/
variable {V : Type} [Fintype V] {k : ℕ} {H : Tally V}
  {F G : Paint V} {x y : V}

def Light (F : Paint V) := ∀ c l, deg c (F l) ≤ 1

theorem Light.add (h : Light G) (unused : deg x (pile G) = 0)
    (room : deg y (pile G) ≤ 1) (ne : x ≠ y) : ∃ t, Light (dab t (bond x y) G) := by
  rw [pile,deg_add] at unused room
  have avail : ∃ t, deg y (G t) = 0 := by
    by_cases b : deg y (G true) = 0
    · exact ⟨true,b⟩
    · exact ⟨false,by omega⟩
  obtain ⟨t,a⟩ := avail
  refine ⟨t,?_⟩
  intro c l
  by_cases e : l=t
  · subst l
    rw [dab,ite_eq_left rfl,deg_add,deg_bond]
    by_cases u : x=c
    · subst c; cases t <;> simp only [visit_pt,ite_true,ite_eq_right (Ne.symm ne)] <;> omega
    by_cases v : y=c
    · subst c; simp [a,ne]
    · simp [u,v,h c t]
  · rw [dab,ite_eq_right e]; exact h c l

def tint (t : Bool) (P : Tally V) : Paint V := dab t P 0
omit [Fintype V] in
theorem dab_eq (t : Bool) (P : Tally V) (G : Paint V) : dab t P G = tint t P + G := by
  funext l; by_cases eq : l=t <;> simp [eq,dab,tint]

def atLabel (l : Bool) : Paint V →+ Tally V :=
  ⟨⟨fun F => F l,rfl⟩,fun _ _ => rfl⟩
omit [Fintype V] in
theorem ink_eval {I : Type} (R : Finset I) (F : I → Paint V) (t : Bool) :
    (∑ i ∈ R, F i) t = ∑ i ∈ R, F i t := map_sum (atLabel t) F R

namespace Selection
variable (s : Selection H k)

def ink (R : Finset (Fin k)) (f : Fin k → Bool) : Paint V :=
  ∑ i ∈ R, tint (f i) (s.arc i)

theorem inkPile (R : Finset (Fin k)) (f : Fin k → Bool) :
    pile (s.ink R f) = ∑ i ∈ R, s.arc i := by
  rw [ink,pile,ink_eval,ink_eval,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change pile (dab (f i) (s.arc i) 0) = _
  rw [pile_dab,pile_zero,add_zero]

theorem coloredPins (R : Finset (Fin k)) (f : Fin k → Bool) (x : V) :
    deg x (pile (F + s.ink R f)) = deg x (pile F) +
      (if x ∈ R.image s.src then 1 else 0) + (if x ∈ R.image s.dest then 1 else 0) := by
  have pair : Pairs (pool (R.image s.src) + pool (R.image s.dest)) (∑ i ∈ R, s.arc i) := by
    rw [pool_image R (s.src_inj.injOn),pool_image R (s.inject.injOn),← sum_add_distrib]
    exact Pairs.sum fun _ _ => .edge _ _
  have split : pile (F + s.ink R f) = pile F + pile (s.ink R f) := by
    simp only [pile,Pi.add_apply]; ac_rfl
  rw [split,s.inkPile,deg_add,pair.degrees,map_add,pool_visits,pool_visits,add_assoc]

theorem colored (room : s.Room F) (R : Finset (Fin k)) :
    ∃ f, Light (F + s.ink R f) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hn : R.Nonempty
    · obtain ⟨i,m,low⟩ := exists_min_image R Fin.val hn
      let S := R.erase i
      obtain ⟨f,ok⟩ := ih S (erase_ssubset m)
      have xs : s.src i ∉ S.image s.src := by
        intro h; obtain ⟨j,a,e⟩ := mem_image.mp h
        exact (mem_erase.mp a).1 (s.src_inj e)
      have xd : s.src i ∉ S.image s.dest := by
        intro h; obtain ⟨j,a,e⟩ := mem_image.mp h
        exact s.dest_still (low _ (mem_erase.mp a).2) e
      have yd : s.dest i ∉ S.image s.dest := by
        intro h; obtain ⟨j,a,e⟩ := mem_image.mp h
        exact (mem_erase.mp a).1 (s.inject e)
      have v : deg (s.src i) (pile (F + s.ink S f)) = 0 := by
        rw [s.coloredPins,ite_eq_right xs,ite_eq_right xd,room.2.1 _ (s.src_in i)]
      have u : deg (s.dest i) (pile (F + s.ink S f)) ≤ 1 := by
        rw [s.coloredPins,ite_eq_right yd,add_zero]
        by_cases hit : s.dest i ∈ S.image s.src
        · obtain ⟨j,_,e⟩ := mem_image.mp hit
          rw [ite_eq_left hit,room.2.1 _ (e ▸ s.src_in j)]
        · rw [ite_eq_right hit,add_zero]
          exact room.2.2 _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      obtain ⟨t,a⟩ := ok.add v u (s.tail_neq i)
      let g := fun j => if j=i then t else f j
      refine ⟨g,?_⟩
      have e : s.ink R g = tint t (s.arc i) + s.ink S f := by
        rw [ink,← add_sum_erase _ _ m,show g i = t from ite_eq_left rfl]
        congr 1
        exact sum_congr rfl fun j mj =>
          congrArg (fun l => tint l (s.arc j)) (show g j = f j from ite_eq_right (mem_erase.mp mj).1)
      rw [e,add_left_comm,← dab_eq]; exact a
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => false,by rw [ink,sum_empty,add_zero]; exact room.1⟩

end Selection

variable {a b c d : V} {P Q W : Tally V} {t : Bool}

omit [Fintype V] in
theorem Stripe.head (h : Stripe b c Q t F) (q : Path a b P) :
    ∃ B, Stripe a c B t F ∧ B + pt b = P + Q := by
  rcases q.peel with ⟨rfl,rfl⟩|⟨u,T,p,rfl⟩
  · exact ⟨_,h,add_comm _ _⟩
  · exact ⟨_,h.before p,by ac_rfl⟩

omit [Fintype V] in
theorem Stripe.tail (h : Stripe a b P t F) (q : Path b c Q) :
    ∃ B, Stripe a c B t F ∧ B + pt b = P + Q := by
  rcases q.rev.peel with ⟨rfl,rfl⟩|⟨u,T,p,rfl⟩
  · exact ⟨_,h,rfl⟩
  · exact ⟨_,h.after p.rev,by rw [flip u b]; ac_rfl⟩

omit [Fintype V] in
theorem Stripe.complement (h : Stripe c d P t F)
    (wire : Wire c d Q) (hit : 0 < uses a b Q) (eq : W + bond a b = P + Q) :
    ∃ x y, bond x y = bond a b ∧ Stripe x y W t F := by
  obtain ⟨L,R,p,e⟩ := Path.edgeCut (x:=a) (y:=b) wire (by simpa using hit)
  have both : P + L + R = W + pt c + pt d := by
    apply add_right_cancel (b:=bond a b)
    calc
      _ = P + (L + R + bond a b) := by ac_rfl
      _ = W + bond a b + pt c + pt d := by rw [← e,← add_assoc,← add_assoc,← eq]
      _ = _ := by ac_rfl
  have build (x y : V) (l : Path c x L) (r : Path y d R) : Stripe x y W t F := by
    obtain ⟨A,u,ea⟩ := h.head l.rev
    obtain ⟨B,v,eb⟩ := u.tail r.rev
    have same : B = W := by
      apply add_right_cancel (b:=pt d + pt c)
      rw [← add_assoc,eb,add_right_comm,ea,add_comm L,both]; ac_rfl
    rwa [← same]
  rcases p with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨a,b,rfl,build _ _ l r⟩
  · exact ⟨b,a,flip b a,build _ _ l r⟩

namespace Selection
variable (s : Selection H k)

structure Plan (p : State s.source) (a b : V) (F : Paint V) (f : Fin k → Bool) : Prop where
  full : p.O = univ
  cut : p.P none + bond a b = s.C
  stripe : Stripe a b (sky V + p.P none) true F
  someMark : pile F ≠ 0
  tree : Tree univ (p.M + pile (F + s.ink univ f))
  light : Light (F + s.ink univ f)

theorem plan : ∃ p a b F f, s.Plan p a b F f := by
  obtain ⟨p,A,c,d,full,g,roots,n,cut,hit⟩ := s.construct
  obtain ⟨F,u,v,e,room⟩ := s.ribbon g roots n
  obtain ⟨f,l⟩ := s.colored room univ
  have eq : sky V + p.P none + bond c d = s.front + s.block.L := by
    have all : sites s.front + sites s.block.L = sky V := by
      rw [s.frontPts,s.block.inside,add_comm,pool_compl]
    rw [add_assoc,cut]
    refine (congrArg (fun E => sky V + E) s.frontLinks).trans ?_
    rw [← all]
    calc
      _ = (sites s.front + links s.front) + (sites s.block.L + links s.block.L) := by ac_rfl
      _ = _ := by rw [split,split]
  obtain ⟨x,y,h,r⟩ := u.complement s.block.wire hit eq
  refine ⟨p,x,y,F,f,full,by rw [h,cut],r,e,?_,l⟩
  have t : pile (F + s.ink univ f) = pile F + s.marked := by
    change pile (F + s.ink univ f) = pile F + ∑ i, s.arc i
    rw [← s.inkPile _ f]
    simp only [pile,Pi.add_apply]; ac_rfl
  rw [t]
  convert v using 1; ac_rfl

end Selection

end
end Bermond
end Chapter26

/- 27. Incidences and edge support -/
section Chapter27
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- Collect both ends of each undirected edge. A tally satisfying
   Atoms is a finite sum of edges with no formal extra terms. -/
variable {V I : Type} {x y a b : V} {P Q S T E : Tally V}

def ends : Tally V →+ Tally V where
  toFun P := (fun f => P.2 (fun a _ => f a),0)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem ends_bond (x y : V) : ends (bond x y) = pt x + pt y := rfl
@[simp] theorem ends_pt (x : V) : ends (pt x) = 0 := rfl
@[simp] theorem ends_links (P : Tally V) : ends (links P) = ends P := rfl
@[simp] theorem ends_sites (P : Tally V) : ends (sites P) = 0 := rfl

theorem Pairs.ends (p : Pairs S P) : Bermond.ends P = S := by
  induction p with
  | none => exact map_zero _
  | edge => exact ends_bond _ _
  | add _ _ h g => rw [map_add,h,g]

def Atoms (P : Tally V) := Pairs (ends P) P
theorem Pairs.atoms (h : Pairs S P) : Atoms P := by unfold Atoms; rw [h.ends]; exact h
theorem Atoms.zero : Atoms (0 : Tally V) := Pairs.none.atoms
theorem Atoms.atom (x y : V) : Atoms (bond x y) := (Pairs.edge x y).atoms
theorem Atoms.add (p : Atoms P) (q : Atoms Q) : Atoms (P+Q) :=
  (Pairs.add p q).atoms
theorem Atoms.bare (p : Atoms P) : sites P = 0 := Pairs.bare p
theorem Atoms.sum {R : Finset I} {f : I → Tally V}
    (h : ∀ i ∈ R, Atoms (f i)) : Atoms (∑ i ∈ R, f i) :=
  (Pairs.sum (f:=fun i => ends (f i)) (g:=f) h).atoms

theorem Path.countEnds (p : Path a b P) :
    ends P + (pt a + pt b) = sites P + sites P := by
  induction p with
  | one => simp
  | @step u A _ v ih =>
    simp only [map_add,ends_bond,ends_pt,sites_pt,sites_bond,add_zero]
    calc
      _ = ends A + (pt a + pt u) + pt v + pt v := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl

theorem Circuit.countEnds (q : Circuit P) : ends P = sites P + sites P := by
  obtain ⟨a,b,Q,q,rfl⟩ := q
  rw [map_add,ends_bond,q.countEnds,map_add,sites_bond,add_zero]

theorem Pairs.symmetry (h : Pairs S P) (x y : V) : uses x y P = uses y x P := by
  induction h with
  | none => simp
  | edge => exact bond_symmetry _ _ _ _
  | add _ _ p q => rw [map_add,map_add,p,q]

theorem Atoms.symmetry (h : Atoms P) (x y : V) : uses x y P = uses y x P :=
  Pairs.symmetry h x y

theorem Pairs.lift {J : Type} [AddCommMonoid J] (h : Pairs S P) (f g : Tally V →+ J)
    (eq : ∀ x y, 0 < uses x y P → f (bond x y) = g (bond x y)) : f P = g P := by
  induction h with
  | none => rw [map_zero,map_zero]
  | edge a b => exact eq _ _ (use_same a b)
  | add _ _ i j =>
    rw [map_add,map_add,i (fun x y p => eq x y (by rw [map_add]; omega)),
      j (fun x y p => eq x y (by rw [map_add]; omega))]

theorem Atoms.lift {J : Type} [AddCommMonoid J] (h : Atoms P) (f g : Tally V →+ J)
    (eq : ∀ x y, 0 < uses x y P → f (bond x y) = g (bond x y)) : f P = g P :=
  Pairs.lift h f g eq

theorem Path.factor (p : Path a b P) (use : 0 < uses x y P) :
    ∃ B, P = B + bond x y := by
  obtain ⟨L,R,_,t⟩ := p.edgeCut use
  exact ⟨L+R,t⟩

theorem Circuit.factor (h : Circuit P) (use : 0 < uses x y P) :
    ∃ B, P = B + bond x y := by
  obtain ⟨a,b,Q,q,rfl⟩ := h
  by_cases hit : 0 < uses x y Q
  · obtain ⟨B,e⟩ := q.factor hit
    exact ⟨B + bond a b,by rw [e]; ac_rfl⟩
  rw [map_add] at use
  rcases use_pos.mp (show 0 < uses x y (bond a b) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Q,rfl⟩
  · exact ⟨Q,by rw [flip]⟩

variable {R : Finset V}

theorem Tree.inside (h : Tree R P) (e : 0 < uses x y P) : x ∈ R ∧ y ∈ R := by
  induction h with
  | one => simp at e
  | @join S T P Q a b _ _ ha hb _ i j =>
    rw [map_add,map_add] at e
    by_cases p : 0 < uses x y P
    · exact ⟨mem_union_left _ (i p).1,mem_union_left _ (i p).2⟩
    by_cases q : 0 < uses x y Q
    · exact ⟨mem_union_right _ (j q).1,mem_union_right _ (j q).2⟩
    rcases use_pos.mp (show 0 < uses x y (bond a b) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨mem_union_left _ ha,mem_union_right _ hb⟩
    · exact ⟨mem_union_right _ hb,mem_union_left _ ha⟩

theorem Tree.simple (h : Tree R P) : Simple P := by
  induction h with
  | one => constructor <;> simp
  | @join S T P Q a b l r ha hb d i j =>
    have n : a ≠ b := fun e => disjoint_left.mp d (e ▸ ha) hb
    have tag : Tag (bond a b) := .inr ⟨a,b,n,rfl⟩
    constructor
    · intro x
      rw [map_add,map_add,i.1,j.1,zero_add,zero_add]
      by_cases e : a=x
      · subst x; simp [use_bond,Ne.symm n]
      · simp [use_bond,e]
    · intro x y
      have g := tag.unit x y
      have lp := i.2 x y; have rp := j.2 x y
      rw [map_add,map_add]
      by_cases hit : 0 < uses x y (bond a b)
      · have na : b ∉ S := fun m => disjoint_left.mp d m hb
        have nb : a ∉ T := fun m => disjoint_left.mp d ha m
        have z : ¬ 0 < uses x y P := by
          intro v
          obtain ⟨hx,hy⟩ := l.inside v
          rcases use_pos.mp hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
        have w : ¬ 0 < uses x y Q := by
          intro v
          obtain ⟨hx,hy⟩ := r.inside v
          rcases use_pos.mp hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
        omega
      · by_cases use : 0 < uses x y P
        · have nq : ¬ 0 < uses x y Q :=
            fun v => disjoint_left.mp d (l.inside use).1 (r.inside v).1
          omega
        · omega

theorem Pairs.points (h : Pairs S P) (bound : ∀ c, visits c S ≤ 1) :
    ∃ U : Finset V, S = pool U := by
  induction h with
  | none => exact ⟨∅,pool_empty.symm⟩
  | edge x y =>
    have n : x ≠ y := by
      intro e; subst y
      have := bound x; simp at this
    exact ⟨insert x {y},by rw [pool_insert (by simpa using n),pool_single]⟩
  | @add A B _ _ _ _ i j =>
    obtain ⟨U,a⟩ := i (fun x => by have := bound x; rw [map_add] at this; omega)
    obtain ⟨W,b⟩ := j (fun x => by have := bound x; rw [map_add] at this; omega)
    have d : Disjoint U W := by
      apply disjoint_left.mpr
      intro x m n
      have := bound x; simp [a,b,m,n] at this
    exact ⟨U ∪ W,by rw [a,b,pool_union d]⟩

theorem Atoms.misses [Fintype V] (h : Atoms P) (bound : ∀ c, deg c P ≤ 1) :
    ∃ B, ends P + B = sky V ∧ sites B = B := by
  obtain ⟨U,e⟩ := Pairs.points h (by
    intro c; rw [← Pairs.degrees h]; exact bound _)
  exact ⟨pool Uᶜ,by rw [e,add_comm,pool_compl],pool_sites _⟩

theorem Stripe.atoms {t : Bool} {F : Paint V} (h : Stripe a b P t F) (l : Bool) :
    Atoms (F l) := by
  induction h with
  | plain => exact .zero
  | @mark _ _ x y _ _ t F _ _ ih =>
    by_cases z : l=t
    · rw [dab,ite_eq_left z]; exact (Atoms.atom x y).add ih
    · rw [dab,ite_eq_right z]; exact ih

theorem Selection.inks {k : ℕ} [Fintype V] {H : Tally V} (s : Selection H k)
    (R : Finset (Fin k)) (f : Fin k → Bool) (l : Bool) : Atoms (s.ink R f l) := by
  rw [Selection.ink,ink_eval]
  apply Atoms.sum
  intro i _
  by_cases e : l = f i
  · rw [tint,dab,ite_eq_left e,Pi.zero_apply,add_zero]; exact .atom _ _
  · rw [tint,dab,ite_eq_right e]; exact .zero

theorem parallelEnds {a b x y : V} (p : Path a b P)
    (c : Circuit (P + bond x y)) : pt a + pt b = pt x + pt y := by
  apply add_left_cancel (a:=ends P)
  have := c.countEnds
  rw [map_add,ends_bond,map_add,sites_bond,add_zero] at this
  rw [p.countEnds,← this]

end
end Bermond
end Chapter27

/- 28. Three-layer bookkeeping -/
section Chapter28
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- Three-layer accounting. For a cut i the maps rail i and
   post i are respectively the pair of layers and the verticals.
   pass i is the third layer. -/
namespace Three
variable {V : Type}
abbrev L := Fin 3
abbrev lift (i : L) : Tally V →+ Tally (L × V) := layer i
abbrev gate (i j : L) : Tally V →+ Tally (L × V) := cross i j

inductive Cut where
  | A | B | D
  deriving DecidableEq
open Cut
def color (t : Bool) : Cut := if t then B else D
def low : Cut → L | A => 0 | B => 1 | D => 0
def high : Cut → L | A => 1 | B => 2 | D => 2
def other : Cut → L | A => 2 | B => 0 | D => 1

def rail (i : Cut) : Tally V →+ Tally (L × V) := lift (low i) + lift (high i)
abbrev post (i : Cut) : Tally V →+ Tally (L × V) := gate (low i) (high i)
abbrev pass (i : Cut) : Tally V →+ Tally (L × V) := lift (other i)
def triple : Tally V →+ Tally (L × V) := rail A + lift 2
def wall : Tally V →+ Tally (L × V) := post A + post B + post D
def column : Tally V →+ Tally (L × V) := triple + wall

theorem rail_eq (i : Cut) (P : Tally V) :
    rail i P = lift (low i) P + lift (high i) P := rfl
theorem triple_eq (P : Tally V) : triple P = rail A P + lift 2 P := rfl
theorem triple_split (i : Cut) (P : Tally V) :
    triple P = rail i P + pass i P := by
  cases i <;> simp only [triple_eq,rail_eq,low,high,pass,other] <;> ac_rfl
theorem wall_eq (P : Tally V) : wall P = post A P + post B P + post D P := rfl
theorem column_eq (P : Tally V) : column P = triple P + wall P := rfl
theorem post_pt (i : Cut) (x : V) :
    post i (pt x) = bond (low i,x) (high i,x) := rfl
theorem rail_bond (i : Cut) (x y : V) :
    rail i (bond x y) = bond (low i,x) (low i,y) + bond (high i,x) (high i,y) := rfl

@[simp] theorem rail_sites (i : Cut) (P : Tally V) :
    sites (rail i P) = rail i (sites P) := by
  rw [rail_eq,rail_eq,map_add]; rfl
@[simp] theorem triple_sites (P : Tally V) : sites (triple P) = triple (sites P) := by
  rw [triple_eq,triple_eq,map_add,rail_sites]; rfl
@[simp] theorem post_sites (i : Cut) (P : Tally V) : sites (post i P) = 0 := rfl

theorem threeSum {J : Type} [AddCommMonoid J] (f : L → J) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  rw [snoc_sum,snoc_sum,snoc_sum]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change f 2 + (f 1 + f 0) = _
  ac_rfl

theorem triple_sky [Fintype V] : sky (L × V) = triple (sky V) := by
  rw [sky_prod,threeSum]; rfl

theorem triple_rows (P : Tally V) : rows L P = triple P := by
  rw [rows,threeSum]; rfl

def layerPath : Tally L := bond 1 2 + bond 0 2

theorem layer_path : Path 0 1 (sky L + layerPath) := by
  have p := ((Path.one (a:=(0:L))).step 2).step 1
  rw [sky,threeSum,layerPath,flip (1:L) 2]
  convert p using 1
  ac_rfl
theorem product [Fintype V] (H : Tally V) :
    box layerPath H = triple H + post B (sky V) + post D (sky V) := by
  rw [box,triple_rows,layerPath,col_add,col_bond,col_bond]
  change post B (sky V) + post D (sky V) + triple H = _
  ac_rfl

/-- Horizontal pairs removed from cycle owners, and the verticals
    the owners receive in their place. -/
def give : Paint V →+ Tally (L × V) :=
  (rail B).comp (atLabel true) + (rail D).comp (atLabel false)
def take : Paint V →+ Tally (L × V) :=
  ((post B).comp ends).comp (atLabel true) + ((post D).comp ends).comp (atLabel false)
theorem give_eq (F : Paint V) : give F = rail B (F true) + rail D (F false) := rfl
theorem take_eq (F : Paint V) : take F = post B (ends (F true)) + post D (ends (F false)) := rfl
theorem give_one (t : Bool) (P : Tally V) : give (tint t P) = rail (color t) P := by
  cases t <;> simp [give_eq,tint,dab,color]
theorem take_one (t : Bool) (P : Tally V) : take (tint t P) = post (color t) (ends P) := by
  cases t <;> simp [take_eq,tint,dab,color]

theorem triangle (x : V) : Circuit (column (pt x)) := by
  have p := (((Path.one (a:=((0:L),x))).step (1,x)).step (2,x)).close
  rw [column_eq,triple_eq,rail_eq,wall_eq,post_pt,post_pt,post_pt]
  simp only [low,high,lift,layer_pt]
  convert p using 1
  ac_rfl

def count (i : Cut) (x : V) : Tally (L × V) →+ ℕ := uses (low i,x) (high i,x)

theorem count_self (i : Cut) (x : V) : 0 < count i x (post i (pt x)) :=
  use_same _ _

theorem count_wall (i : Cut) (x z : V) :
    count i x (wall (pt z)) = if z=x then 1 else 0 := by
  cases i <;> by_cases e : z=x <;>
    simp [count,wall_eq,low,high,use_bond,e,show (1:L) ≠ 2 by decide,
      show (0:L) ≠ 2 by decide,show (2:L) ≠ 1 by decide,show (2:L) ≠ 0 by decide]

theorem count_column (i : Cut) (x : V) {S : Finset V} (m : x ∈ S) :
    0 < count i x (column (pool S)) := by
  rw [column_eq,map_add,pool,map_sum,map_sum]
  have low := sum_hit (f:=fun z => count i x (wall (pt z))) m
  have one := count_wall i x x
  rw [ite_eq_left rfl] at one
  rw [map_sum,map_sum]
  simp only [one] at low
  omega

theorem count_all [Fintype V] (i : Cut) (x : V) :
    count i x (wall (sky V)) = 1 := by
  rw [sky,map_sum,map_sum]
  simp only [count_wall]
  simp

end Three

end
end Bermond
end Chapter28

/- 29. The remaining circuit -/
section Chapter29
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- The remaining cycle starts with a triangle on each column.
   A matching of every cut ensures that a vertical needed by a
   tree edge is still present in its component. -/
namespace Three
open Cut
variable {V : Type} {S T : Finset V} {P Q X Y Z : Tally V}

def select (X Y : Tally V) (x y : V) : Cut :=
  if 0 < uses x y X then A else if 0 < uses x y Y then B else D

def mask (X Y : Tally V) (i : Cut) : Tally V →+ Tally V where
  toFun P := (0,fun w => P.2 fun x y => if select X Y x y = i then w x y else 0)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem mask_bond (a : Atoms X) (b : Atoms Y) (i : Cut) (x y : V) :
    mask X Y i (bond x y) = if select X Y x y = i then bond x y else 0 := by
  have e : select X Y x y = select X Y y x := by
    rw [select,select,a.symmetry x y,b.symmetry x y]
  split_ifs with h
  · refine Prod.ext rfl (funext fun w => ?_)
    change (if select X Y x y = i then w x y else 0) +
      (if select X Y y x = i then w y x else 0) = w x y + w y x
    rw [← e,h,ite_eq_left rfl,ite_eq_left rfl]
  · refine Prod.ext rfl (funext fun w => ?_)
    change (if select X Y x y = i then w x y else 0) +
      (if select X Y y x = i then w y x else 0) = 0
    rw [← e,ite_eq_right h,ite_eq_right h,add_zero]

def batch (X Y : Tally V) (w : Cut → Tally V →+ Tally (L × V)) :
    Tally V →+ Tally (L × V) :=
  (w A).comp (mask X Y A) + (w B).comp (mask X Y B) + (w D).comp (mask X Y D)

theorem batch_bond (a : Atoms X) (b : Atoms Y) (w : Cut → Tally V →+ Tally (L × V))
    (x y : V) : batch X Y w (bond x y) = w (select X Y x y) (bond x y) := by
  change w A (mask X Y A (bond x y)) + w B (mask X Y B (bond x y)) +
    w D (mask X Y D (bond x y)) = _
  rw [mask_bond a b,mask_bond a b,mask_bond a b]
  cases select X Y x y <;> simp

theorem batch_sum (a : Atoms X) (b : Atoms Y) (d : Atoms Z) (simple : Simple (X + (Y + Z)))
    (w : Cut → Tally V →+ Tally (L × V)) :
    batch X Y w (X + (Y + Z)) = w A X + (w B Y + w D Z) := by
  rw [map_add,map_add]
  have eq (R : Tally V) (r : Atoms R) (i : Cut)
      (e : ∀ x y, 0 < uses x y R → select X Y x y = i) : batch X Y w R = w i R := by
    exact r.lift _ _ fun x y p => by rw [batch_bond a b,e _ _ p]
  exact congrArg₂ (·+·) (eq X a A (fun x y p => by rw [select,ite_eq_left p]))
    (congrArg₂ (·+·)
      (eq Y b B (fun x y p => by
        have h := simple.2 x y; rw [map_add,map_add] at h
        rw [select,ite_eq_right (show ¬ 0 < uses x y X by omega),ite_eq_left p]))
      (eq Z d D (fun x y p => by
        have h := simple.2 x y; rw [map_add,map_add] at h
        rw [select,ite_eq_right (show ¬ 0 < uses x y X by omega),
          ite_eq_right (show ¬ 0 < uses x y Y by omega)])))

def clear (R : Tally (L × V)) := ∀ i x, count i x R ≤ 1

structure Trade (lose gain : Tally V →+ Tally (L × V)) : Prop where
  swap : ∀ x y, ∃ i, lose (bond x y) = post i (pt x + pt y) ∧ gain (bond x y) = rail i (bond x y)

variable {lose gain : Tally V →+ Tally (L × V)}

theorem Trade.route (trade : Trade lose gain) (t : Tree S P) (ok : clear (lose P)) :
    ∃ R, Circuit R ∧ R + lose P = column (pool S) + gain P := by
  induction t with
  | one x => exact ⟨_,triangle x,by rw [pool_single,map_zero,map_zero]⟩
  | @join S T P Q x y _ _ hx hy dis l r =>
    obtain ⟨i,u,v⟩ := trade.swap x y
    have cap (j : Cut) (z : V) :
        count j z (lose P) + count j z (lose Q) +
          (count j z (post i (pt x)) + count j z (post i (pt y))) ≤ 1 := by
      have h := ok j z
      rw [map_add,map_add,u,map_add,map_add,map_add,map_add] at h
      exact h
    obtain ⟨A,a,ha⟩ := l (fun j z => by have := cap j z; omega)
    obtain ⟨B,b,hb⟩ := r (fun j z => by have := cap j z; omega)
    have takeX : 0 < count i x A := by
      have := cap i x; have := count_self i x
      have := count_column i x hx
      have h := congrArg (count i x) ha
      rw [map_add,map_add] at h; omega
    have takeY : 0 < count i y B := by
      have := cap i y; have := count_self i y
      have := count_column i y hy
      have h := congrArg (count i y) hb
      rw [map_add,map_add] at h; omega
    obtain ⟨A',ea⟩ := a.factor (x:=(low i,x)) (y:=(high i,x)) takeX
    obtain ⟨B',eb⟩ := b.factor (x:=(low i,y)) (y:=(high i,y)) takeY
    rw [ea] at a ha
    rw [eb] at b hb
    refine ⟨_,a.merge b,?_⟩
    rw [pool_union dis,map_add,map_add,map_add,map_add,map_add,u,v,rail_bond,map_add,
        post_pt,post_pt]
    calc
      _ = (A' + bond (low i,x) (high i,x) + lose P) +
          (B' + bond (low i,y) (high i,y) + lose Q) +
          (bond (low i,x) (low i,y) + bond (high i,x) (high i,y)) := by ac_rfl
      _ = _ := by rw [ha,hb]; ac_rfl

theorem swaps (a : Atoms X) (b : Atoms Y) :
    Trade (batch X Y (fun i => (post i).comp ends)) (batch X Y rail) := by
  constructor
  intro x y
  exact ⟨select X Y x y,batch_bond a b _ x y,batch_bond a b _ x y⟩

theorem reserveCycle [Fintype V] {M : Tally V} {U : Finset V} {F : Paint V}
    (pairs : Pairs (pool U) M) (tree : Tree univ (M + pile F))
    (atoms : ∀ l, Atoms (F l)) (light : Light F) :
    ∃ R : Tally (L × V), sites R = 0 ∧
      Circuit (sky (L × V) + R + post A (pool Uᶜ)) ∧
      R + take F = rail A M + give F + post B (sky V) + post D (sky V) := by
  let lose := batch M (F true) (fun i => (post i).comp ends)
  let gain := batch M (F true) rail
  have loss : lose (M + pile F) = post A (pool U) + take F := by
    have := batch_sum pairs.atoms (atoms true) (atoms false) tree.simple
      (fun i => (post i).comp ends)
    change lose (M + pile F) = post A (ends M) + take F at this
    rw [pairs.ends] at this; exact this
  have more : gain (M + pile F) = rail A M + give F :=
    batch_sum pairs.atoms (atoms true) (atoms false) tree.simple rail
  obtain ⟨J,b,_⟩ := (atoms true).misses (fun c => light c true)
  obtain ⟨K,d,_⟩ := (atoms false).misses (fun c => light c false)
  let left := post B J + post D K
  have account : take F + left = post B (sky V) + post D (sky V) := by
    rw [take_eq,← b]
    have eq : ends (F true) + J = ends (F false) + K := b.trans d.symm
    rw [show post D (ends (F true) + J) = post D (ends (F false) + K) from congrArg _ eq,
      map_add,map_add]
    dsimp only [left]; ac_rfl
  have all : lose (M + pile F) + (post A (pool Uᶜ) + left) = wall (sky V) := by
    rw [loss,wall_eq]
    calc
      _ = post A (pool Uᶜ + pool U) + (take F + left) := by rw [map_add]; ac_rfl
      _ = _ := by rw [pool_compl,account]; ac_rfl
  have budget : clear (lose (M + pile F)) := by
    intro i x
    have e := congrArg (count i x) all
    rw [map_add,count_all] at e; omega
  obtain ⟨R,c,e⟩ := (swaps pairs.atoms (atoms true)).route tree budget
  rw [pool_univ,column_eq,← all,more,← triple_sky] at e
  have real : sky (L × V) + (rail A M + give F + left) + post A (pool Uᶜ) = R := by
    apply add_right_cancel (b:=lose (M + pile F))
    rw [e]; ac_rfl
  refine ⟨rail A M + give F + left,?_,by rw [real]; exact c,?_⟩
  · dsimp only [left]
    simp only [give_eq,map_add,rail_sites,pairs.bare,(atoms _).bare,post_sites,map_zero,add_zero]
  · rw [add_assoc,add_comm left,account]; ac_rfl

end Three

end
end Bermond
end Chapter29

/- 30. The cycle owners -/
section Chapter30
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- Each cycle owner is represented by its edges off the initial
   cut, a spanning circuit, and an exact exchange identity. -/
namespace Three
open Cut
variable {V : Type} {a b x y : V} {P Q C S : Tally V} {t : Bool} {F : Paint V}

def owner [Fintype V] (P C S : Tally V) (F : Paint V) (R : Tally (L × V)) :=
  sites R = 0 ∧ Circuit (sky (L × V) + R + post A S) ∧
  R + give F = rail A P + lift 2 C + take F

theorem twoRails (p : Path a b P) :
    Circuit (rail A P + post A (pt a + pt b)) := by
  have p0 : Path ((0:L),a) (0,b) (lift 0 P) := p.map (fun x => (0,x))
  have p1 : Path ((1:L),b) (1,a) (lift 1 P) := p.rev.map (fun x => (1,x))
  have q := (p0.concat p1).close
  rw [rail_eq,map_add,post_pt,post_pt,low,high]
  convert q using 1
  ac_rfl

theorem leftOver (P : Tally V) (t : Bool) :
    rail A P = lift (other (color t)) P + lift (low (color t)) P := by
  cases t
  · exact add_comm _ _
  · rfl

theorem takeLink (t : Bool) (x y : V) :
    take (tint t (bond x y)) =
      bond (low (color t),x) (2,x) + bond (low (color t),y) (2,y) := by
  rw [take_one,ends_bond,map_add,post_pt,post_pt]
  cases t <;> rfl
theorem giveLink (t : Bool) (x y : V) :
    give (tint t (bond x y)) =
      lift (low (color t)) (bond x y) + lift 2 (bond x y) := by
  rw [give_one,rail_eq]
  cases t <;> rfl

variable [Fintype V]

theorem ordinaryOwner (p : Path a b (sky V + P)) (bare : sites P = 0)
    (link : 0 < uses x y P) (h : Hamilton (Q + bond x y)) (t : Bool) :
    ∃ R, owner P (Q + bond x y) (pt a + pt b) (tint t (bond x y)) R := by
  obtain ⟨B,e⟩ := p.factor (x:=x) (y:=y) (by simpa using link)
  have pe : links P = P := by simpa [bare] using split P
  have eq := congrArg links e
  rw [map_add,sky_links,zero_add,pe,map_add,links_bond] at eq
  have hq := h.1
  rw [map_add,sites_bond,add_zero] at hq
  let i := low (color t)
  let N := rail A (links B) + lift (other (color t)) (bond x y)
  have sides : rail A P = N + lift i (bond x y) := by
    rw [eq,map_add,leftOver (bond x y) t,← add_assoc]
  have bottom : Circuit (rail A (sky V) + N + post A (pt a + pt b) +
      bond (i,x) (i,y)) := by
    have r := twoRails p
    rw [map_add,sides] at r
    change Circuit (_ + lift i (bond x y))
    convert r using 1
    ac_rfl
  have top : Circuit (lift 2 (sky V) + lift 2 Q + bond ((2:L),x) (2,y)) := by
    have r : Circuit (lift 2 (sky V + (Q + bond x y))) := h.2.map (fun v => (2,v))
    rw [map_add,map_add,← add_assoc] at r
    exact r
  let F := tint t (bond x y)
  refine ⟨N + lift 2 Q + take F,?_,?_,?_⟩
  · simp [N,lift,gate,post,F,take_eq,hq]
  · rw [triple_sky,triple_eq,takeLink]
    change Circuit (rail A (sky V) + lift 2 (sky V) +
        (N + lift 2 Q + (bond (i,x) (2,x) + bond (i,y) (2,y))) +
        post A (pt a + pt b))
    convert bottom.merge top using 1
    ac_rfl
  · rw [sides,map_add,giveLink]
    dsimp only [F,i]; ac_rfl

omit [Fintype V] in
/-- Run through the three copies of a section. A section may have
    only one vertex, so no nontriviality assumption is used. -/
theorem snake (p : Path a b P) (f g k : L) :
    Path (f,a) (k,b)
      (lift f P + lift g P + lift k P + gate f g (pt b) + gate g k (pt a)) := by
  have l : Path (f,a) (f,b) (lift f P) := p.map (fun v => (f,v))
  have m : Path (g,b) (g,a) (lift g P) := p.rev.map (fun v => (g,v))
  have r : Path (k,a) (k,b) (lift k P) := p.map (fun v => (k,v))
  rw [gate,gate,cross_pt,cross_pt]
  convert (l.concat m).concat r using 1
  ac_rfl

omit [Fintype V] in
theorem sectionPath (p : Path a b P) (i j : Cut) (n : i ≠ j) :
    Path (other i,a) (other j,b) (triple P + post i (pt a) + post j (pt b)) := by
  rw [triple_eq,rail_eq]
  cases i <;> cases j <;> try exact False.elim (n rfl)
  all_goals simp only [low,high,other,post]
  · have q := snake p 2 1 0
    rw [gate,gate,cross_rev (2:L) 1,cross_rev (1:L) 0] at q
    unfold gate; convert q using 1; ac_rfl
  · have q := snake p 2 0 1
    rw [gate,gate,cross_rev (2:L) 0] at q
    unfold gate; convert q using 1; ac_rfl
  · have q := snake p 0 1 2
    convert q using 1; ac_rfl
  · have q := snake p 0 2 1
    rw [gate,gate,cross_rev (2:L) 1] at q
    unfold gate; convert q using 1; ac_rfl
  · have q := snake p 1 0 2
    rw [gate,gate,cross_rev (1:L) 0] at q
    unfold gate; convert q using 1; ac_rfl
  · have q := snake p 1 2 0
    rw [gate,gate,cross_rev (2:L) 0] at q
    unfold gate; convert q using 1; ac_rfl

omit [Fintype V] in
theorem woven (strip : Stripe a b P t F) (i : Cut)
    (diff : i ≠ color t) (active : i ≠ A ∨ pile F ≠ 0) :
    ∃ E, sites E = triple (sites P) ∧
      Path (other i,a) ((2:L),b) (E + post i (pt a) + post A (pt b)) ∧
      E + give F = triple P + take F := by
  induction strip generalizing i with
  | plain t p =>
    have n := active.resolve_right (fun k => k pile_zero)
    exact ⟨_,triple_sites _,sectionPath p _ _ n,by rw [map_zero,map_zero]⟩
  | @mark a b x y P Q t F p _ ih =>
    have n : color t ≠ color (!t) := by cases t <;> decide
    have j : color t ≠ A := by cases t <;> decide
    obtain ⟨E,e,q,h⟩ := ih (color t) n (.inl j)
    let T := color t
    let W := triple P + E + post T (pt x + pt y) + pass T (bond x y)
    refine ⟨W,?_,?_,?_⟩
    · simp [W,pass,lift,e]
    · have r := (sectionPath p i T diff).concat q
      dsimp only [W]
      rw [map_add (post T)]
      change Path _ _ (triple P + E + (post T (pt x) + post T (pt y)) +
        bond (other T,x) (other T,y) + post i (pt a) + post A (pt b))
      change Path _ _ (triple P + post i (pt a) + post T (pt x) +
        (E + post T (pt y) + post A (pt b)) + bond (other T,x) (other T,y)) at r
      convert r using 1; ac_rfl
    · rw [dab_eq,map_add give,map_add take,give_one,take_one,ends_bond,map_add triple,
          map_add triple,triple_split T (bond x y)]
      dsimp only [W,T]
      calc
        _ = triple P + (E + give F) + post (color t) (pt x + pt y) +
            pass (color t) (bond x y) + rail (color t) (bond x y) := by ac_rfl
        _ = _ := by rw [h]; ac_rfl

theorem mainOwner (p : Path x y (sky V + P)) (bare : sites P = 0)
    (cut : P + bond a b = C) (h : Hamilton C)
    (strip : Stripe a b (sky V + P) true F) (marked : pile F ≠ 0) :
    ∃ R, owner P C (pt x + pt y) F R := by
  have circ := h.2
  rw [← cut,← add_assoc] at circ
  have endsEq := parallelEnds p circ
  obtain ⟨E,v,path,e⟩ := woven strip A (by decide) (.inr marked)
  rw [map_add,sky_sites,bare,add_zero,← triple_sky] at v
  have splitE : sky (L × V) + links E = E := by rw [← v,split]
  have acct : links E + give F = triple P + take F := by
    apply add_left_cancel (a:=sky (L × V))
    rw [← add_assoc,splitE,e,map_add,← triple_sky,add_assoc]
  refine ⟨links E + lift 2 (bond a b),?_,?_,?_⟩
  · simp [lift]
  · rw [endsEq,map_add,← add_assoc (sky (L × V)) (links E),splitE]
    change Circuit (E + bond ((2:L),a) (2,b) + (post A (pt a) + post A (pt b)))
    change Path ((2:L),a) (2,b) _ at path
    convert path.close using 1; ac_rfl
  · rw [add_right_comm,acct,← cut,map_add,triple_eq]
    ac_rfl

end Three

end
end Bermond
end Chapter30

/- 31. Odd cycle factors -/
section Chapter31
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- Global accounting for three layers. The matching, the stripes
   of the main path, and the single marks are now fixed. -/
variable {V M I : Type} [Fintype V] [Fintype I] {k : ℕ} {H : Tally V}

namespace Three
open Cut
variable {D : Stock V I}

theorem exchange (p : State D) (sumH : (∑ i, D.cycle i) = H)
    (J : I → Paint V) (R : I → Tally (L × V)) (Z : Tally (L × V))
    (dark : Z + take (∑ i, J i) =
      rail A p.M + give (∑ i, J i) + post B (sky V) + post Cut.D (sky V))
    (ready : ∀ i, owner (p.P i) (D.cycle i) (p.ports i) (J i) (R i)) :
    Z + ∑ i, R i = box layerPath H := by
  have eq := sum_congr (s₁:=(univ : Finset I)) (s₂:=univ) rfl (fun i _ => (ready i).2.2)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← map_sum,← map_sum,← map_sum,← map_sum,
    sumH] at eq
  have left : (∑ i, p.P i) + p.M = H := p.total.trans sumH
  have used : rail A (∑ i, p.P i) + rail A p.M = rail A H := by rw [← map_add,left]
  apply add_right_cancel (b:=give (∑ i, J i))
  rw [product,triple_eq,add_assoc,eq]
  calc
    _ = (Z + take (∑ i, J i)) + rail A (∑ i, p.P i) + lift 2 H := by ac_rfl
    _ = _ := by rw [dark,← used]; ac_rfl

end Three

open Three
open Three.Cut

namespace Selection
variable {s : Selection H k} {p : State s.source} {a b : V} {F : Paint V}
  {f : Fin k → Bool}

def assignments (s : Selection H k) (F : Paint V) (f : Fin k → Bool) :
    Option (Fin k) → Paint V
  | none => F
  | some i => tint (f i) (s.arc i)

theorem Plan.supply (h : s.Plan p a b F f) (j : Option (Fin k)) :
    ∃ R, owner (p.P j) (s.source.cycle j) (p.ports j) (s.assignments F f j) R := by
  cases j with
  | none =>
    exact mainOwner (p.halves h.full none) (p.bare none) h.cut s.main h.stripe h.someMark
  | some i =>
    have own : 0 < uses (s.src i) (s.dest i) (p.P (some i)) := by
      apply p.retained (some i)
      exact use_same _ _
    exact ordinaryOwner (p.halves h.full (some i)) (p.bare _) own (s.other i) (f i)

theorem Plan.layout (h : s.Plan p a b F f) : Layout 3 H p.boundary := by
  let J := s.assignments F f
  have eq : ∑ i, J i = F + s.ink univ f := by rw [Fintype.sum_option]; rfl
  choose R ready using h.supply
  have atoms : ∀ l, Atoms ((F + s.ink univ f) l) :=
    fun l => (h.stripe.atoms l).add (s.inks _ _ _)
  obtain ⟨Z,bare,circuit,total⟩ := reserveCycle p.pairs h.tree atoms h.light
  rw [← eq] at total
  let result := fun j : Owners k => j.elim Z R
  refine ⟨L,inferInstance,Fintype.card_fin _,0,1,layerPath,
    by simp [layerPath],layer_path,result,?_,?_⟩
  · rw [Fintype.sum_option]
    exact exchange p s.allLinks J R Z total ready
  · rintro (_|i)
    · exact ⟨bare,circuit⟩
    · exact ⟨(ready i).1,(ready i).2.1⟩

end Selection

theorem oddBase : BaseCase 3 := by
  intro V fin n H k sim dec
  obtain ⟨s⟩ := Selection.make n sim dec
  obtain ⟨p,a,b,F,f,h⟩ := s.plan
  exact ⟨Owners k,inferInstance,p.boundary,cardOwners k,h.layout,
    p.insertion h.full s.allLinks sim⟩

theorem odd_cycle {C : Tally M} [Fintype M] (n : 3 ≤ Fintype.card V)
    (len : 3 ≤ Fintype.card M) (parity : Fintype.card M % 2 = 1)
    (cycle : Hamilton C) (simple : Simple H) (dec : Splits H (k+1)) :
    Splits (box C H) (k+2) :=
  fromBase oddBase n simple dec cycle ((Fintype.card M - 3) / 2) (by omega)

end
end Bermond
end Chapter31

/- 32. The product in multiplicity form -/
section Chapter32
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/-- The single-cycle factor theorem, for every length and rank. -/
theorem one_factor : CycleCase := twoBases oddBase evenBase

/-- Bermond's conjecture in finite multiplicity form.
    Each factor is simple and supplied as a sum of spanning circuits.
    The product uses every copy of each edge exactly once. -/
theorem cartesian {V W : Type} [Fintype V] [Fintype W]
    {G : Tally V} {H : Tally W} {r s : ℕ}
    (vg : 3 ≤ Fintype.card V) (vh : 3 ≤ Fintype.card W)
    (sg : Simple G) (sh : Simple H)
    (dg : Splits G r) (dh : Splits H s)
    (pr : 1 ≤ r) (ps : 1 ≤ s) :
    Splits (box G H) (r+s) :=
  reduction one_factor vg vh sg sh dg dh pr ps

end
end Bermond
end Chapter32

/- 33. The standard Cartesian product -/
section Chapter33
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- Identify the concrete edge multiplicities of the product with
   mathlib's SimpleGraph.boxProd adjacency, in both directions. -/
variable {V W : Type} {P S : Tally V} {T Q : Tally W}

theorem Pairs.leftCopy (h : Pairs S P) (x y : V) (u v t : W) :
    uses (x,u) (y,v) (push (fun a => (a,t)) P) =
      if t=u ∧ t=v then uses x y P else 0 := by
  induction h with
  | none => simp
  | edge a b =>
    by_cases m : t=u
    · subst u; by_cases n : t=v
      · subst v; simp [use_bond]
      · simp [use_bond,n]
    · simp [use_bond,m]
  | add _ _ p q => rw [map_add,map_add,p,q,map_add]; split <;> simp

theorem Pairs.rightCopy (h : Pairs T Q) (x y t : V) (u v : W) :
    uses (x,u) (y,v) (push (fun a => (t,a)) Q) =
      if t=x ∧ t=y then uses u v Q else 0 := by
  induction h with
  | none => simp
  | edge a b =>
    by_cases m : t=x
    · subst x; by_cases n : t=y
      · subst y; simp [use_bond]
      · simp [use_bond,n]
    · simp [use_bond,m]
  | add _ _ p q => rw [map_add,map_add,p,q,map_add]; split <;> simp

theorem equal_index [Fintype W] (x y : W) (n : ℕ) :
    (∑ t, if t=x ∧ t=y then n else 0) = if x=y then n else 0 := by
  by_cases e : x=y
  · subst y; simp
  · rw [ite_eq_right e]
    exact sum_eq_zero fun _ _ => ite_eq_right fun a => e (a.1.symm.trans a.2)

variable [Fintype V] [Fintype W]

theorem box_count (p : Atoms P) (q : Atoms Q) (x y : V) (u v : W) :
    uses (x,u) (y,v) (box P Q) =
      (if u=v then uses x y P else 0) + (if x=y then uses u v Q else 0) := by
  rw [box,cols,rows,map_add,map_sum,map_sum]
  simp only [Pairs.leftCopy p,Pairs.rightCopy q,equal_index]

/-- Edge multiplicity is one exactly on adjacent pairs and zero elsewhere. -/
def Represents (G : SimpleGraph V) (E : Tally V) :=
  Simple E ∧ ∀ x y, (0 < uses x y E ↔ G.Adj x y)

theorem Represents.product {G : SimpleGraph V} {H : SimpleGraph W}
    (g : Represents G P) (h : Represents H Q) (p : Atoms P) (q : Atoms Q) :
    Represents (G □ H) (box P Q) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨x,u⟩
    rw [box_count p q,ite_eq_left rfl,ite_eq_left rfl,g.1.1,h.1.1]
  · rintro ⟨x,u⟩ ⟨y,v⟩
    rw [box_count p q]
    by_cases a : x=y
    · subst y; simp [g.1.1,h.1.2]
    · have := g.1.2 x y; rw [ite_eq_right a]; split_ifs <;> omega
  · rintro ⟨x,u⟩ ⟨y,v⟩
    rw [box_count p q,SimpleGraph.boxProd_adj]
    change _ ↔ (G.Adj x y ∧ u=v ∨ H.Adj u v ∧ x=y)
    rw [← g.2,← h.2]
    by_cases a : u=v <;> by_cases b : x=y <;>
      simp only [ite_eq_left,ite_eq_right,a,b,not_false_eq_true,or_false,false_or,and_true,and_false] <;> first | decide | omega

end
end Bermond
end Chapter33

/- 34. Standard cycles and Hamilton decompositions -/
section Chapter34
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

/- The interface uses only the standard mathlib graph, closed walk,
   cycle, support, unordered edge, and edge set. No enumeration of the
   vertex type or explicit lower bound on its size is required. -/

/-- A Hamilton decomposition into r indexed cycles. -/
def HamiltonDecomposition {V : Type} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ (start : Fin r → V) (tour : ∀ i, G.Walk (start i) (start i)),
    (∀ i, (tour i).IsCycle ∧ ∀ x : V, x ∈ (tour i).support) ∧
    ∀ e ∈ G.edgeSet, ∃! i, e ∈ (tour i).edges

namespace Bridge
variable {V : Type} {G : SimpleGraph V} {a b x y : V} {P E : Tally V}

open SimpleGraph.Walk

/-- A walk is stored with its terminal vertex first to match
    Path.step with SimpleGraph.Walk.cons. -/
def record : {a b : V} → G.Walk a b → Tally V
  | a, _, .nil => pt a
  | a, _, @SimpleGraph.Walk.cons _ _ _ c _ _ p => record p + bond c a + pt a

theorem travel (p : G.Walk a b) : Path b a (record p) := by
  induction p with
  | nil => exact .one
  | cons _ _ ih => exact ih.step _

theorem edgeAtoms (p : G.Walk a b) : Atoms (links (record p)) := by
  induction p with
  | nil => rw [record,links_pt]; exact .zero
  | cons _ _ ih =>
    rw [record,map_add,map_add,links_pt,links_bond,add_zero]
    exact ih.add (.atom _ _)

theorem vertex (p : G.Walk a b) (x : V) :
    0 < visits x (record p) ↔ x ∈ p.support := by
  induction p with
  | @nil u => by_cases e : x=u <;> simp [record,e,Ne.symm]
  | @cons u v w h p ih =>
    rw [support_cons,List.mem_cons,← ih,record,map_add,map_add,visit_bond,visit_pt]
    by_cases e : x=u
    · subst x; simp
    · simp [e,Ne.symm e]

theorem edge (p : G.Walk a b) (x y : V) :
    0 < uses x y (record p) ↔ s(x,y) ∈ p.edges := by
  induction p with
  | nil => simp [record]
  | @cons u v w h p ih =>
    rw [edges_cons,List.mem_cons,← ih,Sym2.eq_iff,record,map_add,map_add,use_pt,add_zero]
    have eq : 0 < uses x y (bond v u) ↔ x=u ∧ y=v ∨ x=v ∧ y=u := by
      rw [flip v u,use_pos]
      simp only [eq_comm]
    rw [← eq]; omega

theorem pointwise (p : G.Walk a b) (h : p.IsPath) :
    ∀ x, visits x (record p) ≤ 1 := by
  induction p with
  | nil => intro x; rw [record,visit_pt]; split <;> decide
  | @cons u v w l p ih =>
    obtain ⟨prior,off⟩ := (cons_isPath_iff _ _).mp h
    intro x; rw [record,map_add,map_add,visit_bond,visit_pt]
    by_cases e : u=x
    · subst x; rw [ite_eq_left rfl]
      have := mt (vertex p u).mp off; omega
    · rw [ite_eq_right e]; have := ih prior x; omega

theorem edgewise (p : G.Walk a b) (h : p.IsTrail) :
    ∀ x y, uses x y (record p) ≤ 1 := by
  induction p with
  | nil => simp [record]
  | @cons u v w l p ih =>
    obtain ⟨prior,off⟩ := (isTrail_cons _ _).mp h
    intro x y; rw [record,map_add,map_add,use_pt]
    have lb := ih prior x y
    have ub := Tag.unit (show Tag (bond v u) from Or.inr ⟨v,u,Ne.symm l.ne,rfl⟩) x y
    by_cases e : 0 < uses x y (bond v u)
    · have eq : s(x,y) = s(u,v) := by
        rw [flip v u,use_pos] at e
        rw [Sym2.eq_iff]; rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      have n : ¬ 0 < uses x y (record p) := fun j => off (eq ▸ (edge p x y).mp j)
      omega
    · omega

theorem distinct (p : G.Walk a b) (h : ∀ x, visits x (record p) ≤ 1) : p.IsPath := by
  induction p with
  | nil => exact IsPath.nil
  | @cons u v w l p ih =>
    rw [cons_isPath_iff]
    constructor
    · apply ih
      intro x; have := h x; rw [record,map_add,map_add] at this; omega
    · intro e; have := (vertex p u).mpr e
      have t := h u; rw [record,map_add,map_add,visit_pt,ite_eq_left rfl] at t; omega

variable [Fintype V]

theorem spanning (p : G.Walk a b) (h : p.IsPath) (all : ∀ x, x ∈ p.support) :
    sites (record p) = sky V := by
  obtain ⟨S,eq⟩ := (travel p).finiteSet (pointwise p h)
  have full : S = univ := by
    ext x; simp only [Finset.mem_univ,iff_true]
    have t := (vertex p x).mpr (all x)
    rw [← visits_sites,eq,pool_visits] at t
    by_contra n; rw [ite_eq_right n] at t; omega
  rw [eq,full,pool_univ]

theorem fromCycle (w : G.Walk a a) (cy : w.IsCycle) (all : ∀ x, x ∈ w.support) :
    Hamilton (links (record w)) ∧ 3 ≤ Fintype.card V := by
  have n := cy.three_le_length
  cases w with
  | nil => exact False.elim (not_isCycle_nil cy)
  | @cons _ b _ link p =>
    obtain ⟨hp,_⟩ := (cons_isCycle_iff p link).mp cy
    have m := hp.length_lt
    rw [length_cons] at n
    have sky' := spanning p hp (by
      intro x
      have f := all x; rw [support_cons,List.mem_cons] at f
      exact f.elim (fun e => e.symm ▸ p.end_mem_support) id)
    refine ⟨⟨by simp,?_⟩,by omega⟩
    rw [record,map_add,map_add,links_pt,add_zero,links_bond,← add_assoc,← sky',split,flip b a]
    exact (travel p).close

omit [Fintype V] in
theorem toWalk (G : SimpleGraph V) (q : Path a b P)
    (adj : ∀ x y, 0 < uses x y P → G.Adj x y) :
    ∃ p : G.Walk b a, record p = P := by
  induction q with
  | one => exact ⟨.nil,rfl⟩
  | @step u A _ v ih =>
    obtain ⟨p,h⟩ := ih (fun x y e => adj x y (by rw [map_add,map_add]; omega))
    have link : G.Adj v u := (adj u v (by
      rw [map_add,map_add]; have := use_same u v; omega)).symm
    exact ⟨.cons link p,by rw [record,h]⟩

theorem toCycle (G : SimpleGraph V) (h : Hamilton E) (simple : Simple E)
    (legal : ∀ x y, 0 < uses x y E → G.Adj x y) :
    ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ (∀ x, x ∈ p.support) ∧ links (record p) = E := by
  obtain ⟨bare,a,b,P,r,eq⟩ := h
  have edges : ∀ x y, uses x y E = uses x y P + uses x y (bond a b) := by
    intro x y; have h := congrArg (uses x y) eq
    simpa only [map_add,sky_uses,zero_add] using h
  have site : sites P = sky V := by
    have h := congrArg sites eq; simpa [bare] using h.symm
  have visitsAll : ∀ x, visits x P = 1 := fun x => by rw [← visits_sites,site,sky_visits]
  obtain ⟨p,e⟩ := toWalk G r (by
    intro x y m; apply legal x y; rw [edges]; omega)
  have link : G.Adj a b := legal a b (by rw [edges]; have := use_same a b; omega)
  refine ⟨a,.cons link p,?_,?_,?_⟩
  · rw [cons_isCycle_iff]
    refine ⟨distinct p (by intro x; rw [e,visitsAll]),?_⟩
    intro t; have m := (edge p a b).mpr t
    rw [e] at m
    have n := simple.2 a b; rw [edges] at n
    have := use_same a b; omega
  · intro x; rw [support_cons,List.mem_cons]
    exact .inr ((vertex _ _).mp (by rw [e,visitsAll]; decide))
  · have l := congrArg links eq
    have old : links E = E := by simpa [bare] using split E
    rw [map_add,sky_links,zero_add,old,map_add,links_bond] at l
    rw [record,map_add,map_add,links_pt,links_bond,add_zero,e,flip b a,← l]

end Bridge

end
end Bermond
end Chapter34

/- 35. The graph-level theorem -/
section Chapter35
set_option autoImplicit false
namespace Bermond
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] {r s : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W}
namespace Bridge

theorem encode (d : HamiltonDecomposition G r) (pos : 1 ≤ r) :
    3 ≤ Fintype.card V ∧ ∃ P, Represents G P ∧ Atoms P ∧ Splits P r := by
  obtain ⟨start,tour,ham,unique⟩ := d
  let F : Fin r → Tally V := fun i => links (record (tour i))
  have step (i : Fin r) : Hamilton (F i) ∧ 3 ≤ Fintype.card V :=
    fromCycle (tour i) (ham i).1 (ham i).2
  have act (x y : V) (i : Fin r) : 0 < uses x y (F i) ↔ s(x,y) ∈ (tour i).edges :=
    edge _ _ _
  have bound (x y : V) (i : Fin r) : uses x y (F i) ≤ 1 :=
    edgewise _ (ham i).1.isCircuit.isTrail _ _
  have stepCount (x y : V) :
      uses x y (∑ i, F i) = if G.Adj x y then 1 else 0 := by
    rw [map_sum]
    by_cases h : G.Adj x y
    · obtain ⟨i,m,only⟩ := unique s(x,y) ((G.mem_edgeSet).mpr h)
      have good := (act x y i).mpr m
      have ub := bound x y i
      rw [ite_eq_left h,sum_eq_single i]
      · omega
      · intro j _ n
        have no : ¬ 0 < uses x y (F j) := fun t => n (only j ((act _ _ _).mp t))
        omega
      · intro n; exact False.elim (n (mem_univ _))
    · rw [ite_eq_right h]; apply sum_eq_zero
      intro i _
      have no : ¬ 0 < uses x y (F i) :=
        fun t => h ((tour i).adj_of_mem_edges ((act _ _ _).mp t))
      omega
  refine ⟨(step ⟨0,pos⟩).2,∑ i, F i,?_,Atoms.sum (fun i _ => edgeAtoms (tour i)),
    F,fun i => (step i).1,rfl⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x; rw [stepCount,ite_eq_right G.irrefl]
  · intro x y; rw [stepCount]; split <;> decide
  · intro x y; rw [stepCount]; by_cases m : G.Adj x y <;> simp [m]
end Bridge

namespace Bridge

theorem decode {P : Tally V} (rep : Represents G P) (d : Splits P r) :
    HamiltonDecomposition G r := by
  obtain ⟨F,ham,e⟩ := d
  have count (x y : V) : ∑ i, uses x y (F i) = uses x y P := by rw [← map_sum,e]
  have sub (x y : V) (i : Fin r) : uses x y (F i) ≤ uses x y P :=
    (sum_hit (f:=fun i => uses x y (F i)) (mem_univ i)).trans_eq (count x y)
  have simple (i : Fin r) : Simple (F i) := by
    refine ⟨?_,fun x y => (sub x y i).trans (rep.1.2 x y)⟩
    intro x; have := sub x x i; rw [rep.1.1] at this; omega
  have each (i : Fin r) : ∃ a : V, ∃ p : G.Walk a a,
      p.IsCycle ∧ (∀ x, x ∈ p.support) ∧ links (record p) = F i :=
    toCycle G (ham i) (simple i) fun x y h => (rep.2 x y).mp (lt_of_lt_of_le h (sub _ _ _))
  choose start tour cy all eq using each
  have seen (x y : V) (i : Fin r) : 0 < uses x y (F i) ↔ s(x,y) ∈ (tour i).edges := by
    rw [← eq,uses_links,edge]
  refine ⟨start,tour,fun i => ⟨cy i,all i⟩,?_⟩
  intro edge'
  induction edge' using Sym2.inductionOn with
  | _ x y =>
    intro h
    have pos := (rep.2 _ _).mpr ((G.mem_edgeSet).mp h)
    have appears : ∃ i, 0 < uses x y (F i) := by
      by_contra n
      have zero : ∑ i, uses x y (F i) = 0 := by
        apply sum_eq_zero
        intro i _
        exact Nat.eq_zero_of_not_pos fun p => n ⟨i,p⟩
      rw [count] at zero; omega
    obtain ⟨i,hi⟩ := appears
    refine ⟨i,(seen _ _ _).mp hi,?_⟩
    intro j hj
    by_contra n
    have v := (seen _ _ _).mpr hj
    have b := sum_hit₂ (f:=fun i => uses x y (F i)) (mem_univ j) (mem_univ i) n
    simp only [count] at b
    have := rep.1.2 x y; omega

end Bridge

/-- Bermond's Cartesian product conjecture. The input and output
    use standard walks, cycles, and edge sets on mathlib simple
    graphs. The product is mathlib's SimpleGraph.boxProd. -/
theorem hamiltonDecomposition_boxProd
    (pr : 1 ≤ r) (ps : 1 ≤ s)
    (g : HamiltonDecomposition G r) (h : HamiltonDecomposition H s) :
    HamiltonDecomposition (G □ H) (r+s) := by
  obtain ⟨m,P,gP,p,g'⟩ := Bridge.encode g pr
  obtain ⟨n,Q,hQ,q,h'⟩ := Bridge.encode h ps
  exact Bridge.decode (gP.product hQ p q) (cartesian m n gP.1 hQ.1 g' h' pr ps)

end
end Bermond
end Chapter35
