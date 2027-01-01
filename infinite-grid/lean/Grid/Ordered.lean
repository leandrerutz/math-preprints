/- Ordered selection. Extracted from Leandre Rutz, Bermond.lean, chapters 1–4. -/

import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Algebra.Group.Prod
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Perm
import Mathlib.Tactic.Abel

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
    by_cases hi : flip i <;> by_cases hj : flip j <;> simp only [alter,hi,hj,if_true,if_false] at eq
    · exact gi hi hj eq
    · exact False.elim (separate j pj hj (.inr ⟨i,hi,eq⟩))
    · exact False.elim (separate i pi hi (.inr ⟨j,hj,eq.symm⟩))
    · exact fi pi pj eq
  · intro i pi
    by_cases hi : flip i
    · simp only [alter,hi,if_true]; exact miss i hi
    · simp only [alter,hi,if_false]; exact fun e => separate i pi hi (.inl e)
  · intro x
    have left : (x = a ∨ Hits flip f x) → (x = a ∨ Hits p f x) := by
      rintro (h|⟨i,hi,e⟩)
      · exact .inl h
      · exact .inr ⟨i,sub i hi,e⟩
    have right : (x = b ∨ Hits flip g x) → (x = b ∨ Hits p (alter flip f g) x) := by
      rintro (h|⟨i,hi,e⟩)
      · exact .inl h
      · exact .inr ⟨i,sub i hi,by simp only [alter,hi,if_true,e]⟩
    constructor
    · rintro (e|⟨i,pi,e⟩)
      · exact right ((bal x).mp (.inl e))
      · by_cases hi : flip i
        · exact right ((bal x).mp (.inr ⟨i,hi,e⟩))
        · exact .inr ⟨i,pi,by simp only [alter,hi,if_false,e]⟩
    · rintro (e|⟨i,pi,e⟩)
      · exact left ((bal x).mpr (.inl e))
      · by_cases hi : flip i
        · simp only [alter,hi,if_true] at e
          exact left ((bal x).mpr (.inr ⟨i,hi,e⟩))
        · simp only [alter,hi,if_false] at e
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
    simp only [afterFar,afterNear,alter,nf,if_false,and_self]
  · intro i
    by_cases h : d.Flip s i
    · simp only [afterFar,alter,h,if_true]; exact d.nearOff i
    · simp only [afterFar,alter,h,if_false]; exact d.farOff i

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
    have sa := src a (List.mem_cons_self _ _)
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
    · exact ⟨a,List.mem_cons_self _ _,he.symm ▸ term⟩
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
    obtain ⟨hr,ok⟩ := g x (List.mem_cons_self _ _)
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
    rw [List.reverse_append,List.reverse_cons c,List.reverse_reverse]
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
  · simp only [piece,h,if_true,afterFar,afterNear,alter,Ends,List.reverse_reverse]
    exact ⟨last i,first i⟩
  · simp only [piece,h,if_false,afterFar,afterNear,alter]
    exact ⟨first i,last i⟩

open Classical in
theorem pieceMass (pieces : H → List V) (s : V) (i : H) (f : V → Nat) :
    mass f (d.piece pieces s i) = mass f (pieces i) := by
  by_cases h : d.Flip s i <;> simp only [piece,h,if_true,if_false,massReverse]

open Classical in
theorem pieceCharge (pieces : H → List V) (s : V) (i : H)
    {w : V → V → Nat} (symm : ∀ x y, w x y = w y x) :
    charge w (d.piece pieces s i) = charge w (pieces i) := by
  by_cases h : d.Flip s i <;> simp only [piece,h,if_true,if_false,chargeReverse symm]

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

@[simp] theorem link_zero (x : V) : link x (0 : Chain V) = 0 := by
  funext s; simp [link]

theorem link_total (x : V) (t : Finset I) (f : I → Chain V) :
    link x (total t f) = total t (fun i => link x (f i)) := by
  funext s
  by_cases h : x ∈ s <;> simp [link,total,h]

theorem over_total (a : Finset V) (t : Finset I) (f : I → Chain V) :
    over a (total t f) = total t (fun i => over a (f i)) := by
  funext s
  simp only [over,link_total,total]
  exact sum_comm

theorem link_swap (x y : V) (z : Chain V) : link x (link y z) = link y (link x z) := by
  funext s
  by_cases eq : x = y
  · subst y; rfl
  have sw : insert x (insert y s) = insert y (insert x s) := by
    ext a; simp only [mem_insert]; exact or_left_comm
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
    simp [link,hx,hy,eq,Ne.symm eq,sw]

@[simp] theorem link_twice (x : V) (z : Chain V) : link x (link x z) = 0 := by
  funext s; simp [link]

theorem link_over (x : V) (t : Finset V) (z : Chain V) :
    link x (over t z) = over t (link x z) := by
  unfold over; rw [link_total]; simp only [link_swap x]

theorem over_swap (a b : Finset V) (z : Chain V) :
    over a (over b z) = over b (over a z) := by
  change over a (total b _) = total b _
  rw [over_total]; simp only [link_over]

@[simp] theorem over_zero (a : Finset V) : over a (0 : Chain V) = 0 := by
  funext s; simp [over,total]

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

theorem lk_cone_ne {x y : V} (ne : x ≠ y) (z : Chain V) :
    link x (cone y z) = cone y (link x z) := by
  funext s
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
    simp [link,cone,hx,hy,ne,Ne.symm ne,erase_insert_of_ne ne]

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
  rw [card_insert_of_not_mem h] at size
  refine ⟨by omega,?_,?_⟩
  · exact Subset.trans (subset_insert _ _) sub
  · exact fun a ha b hb => ind a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)

/-- Deleting an edge and deleting the two closed neighbourhoods. -/
def drop (D : Rel V) (x y : V) : Rel V :=
  fun a b => D a b ∧ ¬ (a=x ∧ b=y) ∧ ¬ (a=y ∧ b=x)

def away (U : Finset V) (D : Rel V) (x y : V) : Finset V :=
  U.filter fun a => a ≠ x ∧ a ≠ y ∧ ¬ D x a ∧ ¬ D y a

theorem drop_simple (sim : Simple D) (x y : V) : Simple (drop D x y) := by
  refine ⟨fun a h => sim.1 a h.1,?_⟩
  rintro a b ⟨e,h,k⟩
  exact ⟨sim.2 e,fun f => k ⟨f.2,f.1⟩,fun f => h ⟨f.2,f.1⟩⟩

theorem validDrop (hz : Valid U D j z) (x y : V) : Valid U (drop D x y) j z := by
  intro s n
  obtain ⟨sz,sub,ind⟩ := hz s n
  exact ⟨sz,sub,fun a ha b hb k => ind a ha b hb k.1⟩

theorem erase_pair {x y : V} {s : Finset V} (ne : x ≠ y) (hx : x ∈ s) (hy : y ∈ s)
    (n : z s ≠ 0) : link x (link y z) ((s.erase x).erase y) ≠ 0 := by
  have h : y ∈ s.erase x := mem_erase.mpr ⟨Ne.symm ne,hy⟩
  rw [link_swap x y]
  simp only [link,not_mem_erase,if_false,insert_erase h,insert_erase hx]
  exact n

theorem pair_support {x y : V} {s : Finset V} (n : link x (link y z) s ≠ 0) :
    x ∉ s ∧ y ∉ insert x s ∧ z (insert y (insert x s)) ≠ 0 := by
  by_cases a : x ∈ s
  · simp [link,a] at n
  by_cases b : y ∈ insert x s
  · simp [link,b] at n
  exact ⟨a,b,by simpa only [link,a,b,if_false] using n⟩

theorem pair_valid {x y : V} (hz : Valid U (drop D x y) (j+1) z) :
    Valid (away U D x y) D (j-1) (link x (link y z)) := by
  intro s n
  obtain ⟨ax,ay,nz⟩ := pair_support n
  obtain ⟨sz,sub,ind⟩ := hz _ nz
  rw [card_insert_of_not_mem ay,card_insert_of_not_mem ax] at sz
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
    rw [card_insert_of_not_mem b,card_insert_of_not_mem a] at sz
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
  · rw [if_pos yes]
  rw [if_neg yes]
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
    have mem : a ∈ s := List.mem_toFinset.mpr (List.mem_cons_self _ _)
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
      rw [probe_missing col l (keep b hb h) (fiber_zero col vz (not_mem_erase _ _))]; rfl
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
    apply card_le_card_of_inj_on column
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
    have cut : bad.card ≤ (ban i).card := card_le_card_of_inj_on (nbr i)
      (fun a ha => (mem_filter.mp ha).2) (fun _ _ _ _ e => simple i e)
    have put : good.card ≤ (line (part U shade s) row j).card := by
      apply card_le_card_of_inj_on (fun a => (i,a))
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
    card_le_card_of_inj_on Fin.val (fun _ m => mem_range.mpr (mem_filter.mp m).2)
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
