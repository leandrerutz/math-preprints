import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-! Bounded walks, edge partitions, and finite protection. -/
namespace Grid
open Set
variable {V I : Type}
abbrev Graph (V : Type) := V → V → Prop
abbrev Paint (V I : Type) := I → Graph V

inductive Walk (E : Graph V) (x : V) : ℕ → V → Prop
  | stay : Walk E x 0 x
  | wait {n y} : Walk E x n y → Walk E x (n+1) y
  | step {n y z} : Walk E x n y → E y z → Walk E x (n+1) z

variable {E F : Graph V} {x y z : V} {n m : ℕ}
theorem Walk.mono (h : Walk E x n y) (l : n ≤ m) : Walk E x m y := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.wait

theorem Walk.join (h : Walk E x n y) (k : Walk E y m z) : Walk E x (n+m) z := by
  induction k with
  | stay => exact h
  | wait _ ih => exact ih.wait
  | step _ e ih => exact ih.step e

theorem Walk.map {W : Type} {D : Graph W} (h : Walk E x n y)
    (f : V → W) (p : ∀ a b, E a b → D (f a) (f b)) : Walk D (f x) n (f y) := by
  induction h with
  | stay => exact .stay
  | wait _ ih => exact ih.wait
  | step _ e ih => exact ih.step (p _ _ e)

theorem Walk.sub (h : Walk E x n y) (p : ∀ a b, E a b → F a b) : Walk F x n y :=
  h.map id p

def Reach (E : Graph V) (x y : V) := ∃ n, Walk E x n y
theorem self (E : Graph V) (x : V) : Reach E x x := ⟨0, .stay⟩
theorem edge (e : E x y) : Reach E x y := ⟨1, Walk.stay.step e⟩
theorem Reach.trans (h : Reach E x y) (k : Reach E y z) : Reach E x z := by
  obtain ⟨n,a⟩ := h
  obtain ⟨m,b⟩ := k
  exact ⟨_, a.join b⟩
theorem Reach.rev (h : Reach E x y) (s : Symmetric E) : Reach E y x := by
  obtain ⟨n,a⟩ := h
  induction a with
  | stay => exact self _ _
  | wait _ ih => exact ih
  | step _ e ih => exact (edge (s e)).trans ih
theorem Reach.keep (h : Reach E x y) {P : V → Prop}
    (k : ∀ a b, E a b → P a → P b) (p : P x) : P y := by
  obtain ⟨n,a⟩ := h
  induction a with
  | stay => exact p
  | wait _ ih => exact ih
  | step _ e ih => exact k _ _ e ih

def Ball (E : Graph V) (o : V) (r : ℕ) := {x | Walk E o r x}
def LocFin (E : Graph V) := ∀ x, {y | E x y}.Finite
theorem ballFinite (f : LocFin E) (o : V) (r : ℕ) : (Ball E o r).Finite := by
  induction r with
  | zero =>
    apply (finite_singleton o).subset
    intro x h
    cases (show Walk E o 0 x from h)
    rfl
  | succ n ih =>
    refine (ih.union (ih.biUnion (t := fun x => {y | E x y}) (fun x _ => f x))).subset ?_
    intro x h
    cases (show Walk E o (n+1) x from h) with
    | wait a => exact Or.inl a
    | step a b => exact Or.inr (mem_biUnion a b)

def Two (E : Graph V) (x : V) :=
  ∃ a b, a ≠ b ∧ ∀ z, E x z ↔ z = a ∨ z = b

structure Partition (X : Graph V) (c : Paint V I) : Prop where
  sym : ∀ i, Symmetric (c i)
  deg : ∀ i x, Two (c i) x
  exactEdges : ∀ x y, X x y ↔ ∃ i, c i x y
  unique : ∀ i j x y, c i x y → c j x y → i = j

variable {X : Graph V} {c d : Paint V I}
theorem Partition.sub (p : Partition X c) (i : I) (a b : V) (h : c i a b) : X a b :=
  (p.exactEdges a b).mpr ⟨i,h⟩
theorem Partition.finite [Finite I] (p : Partition X c) : LocFin X := by
  intro x
  have t : ∀ i, {y | c i x y}.Finite := by
    intro i
    obtain ⟨a,b,_,q⟩ := p.deg i x
    exact ((finite_singleton b).insert a).subset (fun z hz => (q z).mp hz)
  apply (finite_iUnion t).subset
  intro y h
  obtain ⟨i,e⟩ := (p.exactEdges x y).mp h
  exact mem_iUnion.mpr ⟨i,e⟩

def Connected (E : Graph V) := ∀ x y, Reach E x y
def Hamilton (X : Graph V) (c : Paint V I) := Partition X c ∧ ∀ i, Connected (c i)
def Agree (c d : Paint V I) (S : Set V) := ∀ x ∈ S, ∀ i y, c i x y ↔ d i x y

theorem Agree.restrict {S T : Set V} (h : Agree c d T) (k : S ⊆ T) : Agree c d S :=
  fun x hx => h x (k hx)
theorem Agree.symm {S : Set V} (h : Agree c d S) : Agree d c S :=
  fun x hx i y => (h x hx i y).symm
theorem Agree.trans {S : Set V} {e : Paint V I} (h : Agree c d S) (k : Agree d e S) :
    Agree c e S := fun x hx i y => (h x hx i y).trans (k x hx i y)
theorem agreeSelf (c : Paint V I) (S : Set V) : Agree c c S := fun _ _ _ _ => Iff.rfl

theorem transfer {i : I} {o : V} {r N : ℕ}
    (p : Partition X c) (a : Agree c d (Ball X o (r+N)))
    (hx : Walk X o r x) (h : Walk (c i) x n y) (bound : n ≤ N) : Walk (d i) x n y := by
  induction h with
  | stay => exact .stay
  | wait _ ih => exact (ih (by omega)).wait
  | @step n y z w e ih =>
    have hy : Walk X o (r+N) y := (hx.join (w.sub (p.sub i))).mono (by omega)
    exact (ih (by omega)).step ((a y hy i z).mp e)

theorem uniform {A : Type} {s : Set A} (fs : s.Finite) {P : A → ℕ → Prop}
    (mono : ∀ x m n, m ≤ n → P x m → P x n) (h : ∀ a ∈ s, ∃ n, P a n) :
    ∃ n, ∀ a ∈ s, P a n := by
  revert h
  refine Set.Finite.induction_on (C := fun s => (∀ a ∈ s, ∃ n, P a n) → ∃ n, ∀ a ∈ s, P a n) fs ?_ ?_
  · exact fun _ => ⟨0, by simp⟩
  · intro a s _ _ ih h
    obtain ⟨n,hn⟩ := ih (fun x hx => h x (mem_insert_of_mem _ hx))
    obtain ⟨m,hm⟩ := h a (mem_insert a s)
    refine ⟨max m n, ?_⟩
    intro x hx
    rcases hx with rfl | hx
    · exact mono _ _ _ (le_max_left _ _) hm
    · exact mono _ _ _ (le_max_right _ _) (hn x hx)
end Grid
