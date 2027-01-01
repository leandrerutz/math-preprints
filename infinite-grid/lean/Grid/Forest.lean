import Grid.Cut
/-! Selecting one oriented edge per finite Hamilton cycle. -/
namespace Grid
open Set
variable {V I : Type} {E : Graph V}

def Path (E : Graph V) (a b : V) : Graph V := fun x y => E x y ∧ ¬Link a b x y
theorem pathConnected [Finite V] (r : Regular E) (k : Connected E) {a b} (e : E a b) :
    Connected (Path E a b) := by
  let S := {v | Reach (Path E a b) a v}
  have ab : Reach (Path E a b) a b := by
    by_contra hb
    refine r.no_single_exit (toFinite S) (self _ _) hb e ?_
    intro u hu v h hv
    by_cases w : Link a b u v
    · rcases w with t|⟨rfl,_⟩
      · exact t
      · exact (hb hu).elim
    · exact (hv (Reach.trans hu (edge ⟨h,w⟩))).elim
  have sym : Symmetric (Path E a b) := fun _ _ h => ⟨r.sym h.1,fun v => h.2 v.rev⟩
  intro x y
  apply (k x y).keep (P := fun z => Reach (Path E a b) x z) _ (self _ _)
  intro z t h u
  apply u.trans
  by_cases l : Link a b z t
  · rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ab
    · exact ab.rev sym
  · exact edge ⟨h,l⟩

structure Cuts (p : Paint V I) (r : I) where
  a : I → V
  b : I → V
  edge : ∀ i, p i (a i) (b i)
  tail : Function.Injective a
  head : Function.Injective b
  rank : V → ℕ
  rise : ∀ i, rank (a i) < rank (b i)
  terminals : ∀ P : V → Prop, P (b r) →
    (∀ x y, (∀ i, a i ≠ x) → (∀ i, a i ≠ y) → Path (p r) (a r) (b r) x y → P x → P y) →
    ∀ x, (∀ i, a i ≠ x) → P x

namespace Cuts
variable {p : Paint V I} {r : I} (s : Cuts p r)
def trail (i : I) := Path (p i) (s.a i) (s.b i)
def forest : Graph V := fun x y => ∃ i, Link (s.a i) (s.b i) x y
def terminal (x : V) := ∀ i, s.a i ≠ x
def source (x : V) := ∀ i, s.b i ≠ x
theorem ne (i : I) : s.a i ≠ s.b i :=
  fun e => (s.rise i).ne (congrArg _ e)
theorem forestSym : Symmetric s.forest := by
  rintro x y ⟨i,e⟩
  exact ⟨_,e.rev⟩
theorem forestLoop (x : V) : ¬s.forest x x := by
  rintro ⟨i,⟨rfl,e⟩|⟨rfl,e⟩⟩
  · exact s.ne i e
  · exact s.ne i e.symm
theorem forward (i : I) : s.forest (s.a i) (s.b i) := ⟨i,Or.inl ⟨rfl,rfl⟩⟩

theorem ends [Finite V] (x : V) :
    (∃ t, s.terminal t ∧ Reach s.forest x t) ∧ (∃ u, s.source u ∧ Reach s.forest x u) := by
  let S := {y | Reach s.forest x y}
  have f := toFinite S
  have h : S.Nonempty := ⟨x,self _ _⟩
  obtain ⟨t,kt,mt⟩ := f.exists_maximal_wrt s.rank _ h
  obtain ⟨u,ku,mu⟩ := f.exists_minimal_wrt s.rank _ h
  refine ⟨⟨t,?_,kt⟩,u,?_,ku⟩
  · rintro i rfl
    exact (s.rise i).ne (mt _ (Reach.trans kt (Grid.edge (s.forward i))) (s.rise i).le)
  · rintro i rfl
    exact (s.rise i).ne (mu _ (Reach.trans ku (Grid.edge (s.forestSym (s.forward i))))
      (s.rise i).le).symm
end Cuts
end Grid
