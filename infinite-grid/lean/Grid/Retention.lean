import Grid.Core

/-! From the one-colour covering property to a binary splitting construction. -/
namespace Grid
open Set
variable {V I : Type}

structure Scheme (V I : Type) where
  X : Graph V
  root : V
  conn : Connected X
  ok : Paint V I → Prop
  part : ∀ c, ok c → Partition X c
  separated : ∀ c, ok c → ∃ i x y, ¬ Reach (c i) x y
  cover : ∀ c, ok c → ∀ S : Set V, S.Finite → ∀ i : I,
    ∃ d, ok d ∧ Agree c d S ∧ ∀ x ∈ S, ∀ y ∈ S, Reach (d i) x y

structure Node (g : Scheme V I) where
  c : Paint V I
  valid : g.ok c
  fixed : Set V
  fin : fixed.Finite

variable {g : Scheme V I}
def Ext (p q : Node g) := p.fixed ⊆ q.fixed ∧ Agree p.c q.c p.fixed
theorem Ext.refl (p : Node g) : Ext p p := ⟨Subset.rfl, agreeSelf _ _⟩
theorem Ext.trans {p q s : Node g} (a : Ext p q) (b : Ext q s) : Ext p s :=
  ⟨a.1.trans b.1,a.2.trans (b.2.restrict a.1)⟩

def Bounds (g : Scheme V I) (c : Paint V I) (J : Set I) (r N : ℕ) :=
  ∀ i ∈ J, ∀ x ∈ Ball g.X g.root r, ∀ y ∈ Ball g.X g.root r, Walk (c i) x N y

def Forces (p : Node g) (P : Paint V I → Prop) :=
  ∀ d, Partition g.X d → Agree p.c d p.fixed → P d

theorem Forces.later {P : Paint V I → Prop} {p q : Node g}
    (a : Forces p P) (e : Ext p q) : Forces q P :=
  fun d pd h => a d pd (e.2.trans (h.restrict e.1))

variable [Finite I]
theorem finiteB (p : Node g) (r : ℕ) : (Ball g.X g.root r).Finite :=
  ballFinite (g.part p.c p.valid).finite _ _

theorem retain (p : Node g) (r : ℕ) (J : Set I) (fj : J.Finite) :
    ∃ (q : Node g) (N : ℕ), Ext p q ∧ Forces q (fun d => Bounds g d J r N) := by
  refine Set.Finite.induction_on (C := fun J =>
    ∃ (q : Node g) (N : ℕ), Ext p q ∧ Forces q (fun d => Bounds g d J r N)) fj ?_ ?_
  · exact ⟨p,0,Ext.refl _,fun _ _ _ _ h => False.elim h⟩
  intro i J _ _ ih
  obtain ⟨q,M,e,b⟩ := ih
  have f := finiteB p r
  obtain ⟨c,hc,ag,h⟩ := g.cover q.c q.valid _ (q.fin.union f) i
  obtain ⟨N,k⟩ := uniform (f.prod f)
    (P := fun z n => Walk (c i) z.1 n z.2)
    (fun _ _ _ l w => w.mono l)
    (fun z hz => h _ (Or.inr hz.1) _ (Or.inr hz.2))
  let s : Node g := ⟨c,hc,_, q.fin.union (finiteB p (r+N))⟩
  have t : Ext q s := ⟨(subset_union_left _ _), ag.restrict (subset_union_left _ _)⟩
  refine ⟨s,max M N,e.trans t,?_⟩
  intro d pd ad j hj x hx y hy
  rcases hj with rfl | hj
  · have w := k (x,y) ⟨hx,hy⟩
    exact (transfer (N := N) (g.part c hc) (ad.restrict (subset_union_right _ _))
      (show Walk g.X g.root r x from hx) w le_rfl).mono (le_max_right _ _)
  · exact (b.later t d pd ad j hj x hx y hy).mono (le_max_left _ _)

def AtStage (p q : Node g) (m : ℕ) :=
  Ext p q ∧ Ball g.X g.root m ⊆ q.fixed ∧
  Forces q (fun d => ∀ i, ∀ x ∈ Ball g.X g.root m, ∀ y ∈ Ball g.X g.root m,
    Reach (d i) x y)

theorem split (p : Node g) (m : ℕ) :
    ∃ (a b : Node g) (r N : ℕ), AtStage p a m ∧ AtStage p b m ∧
    Forces a (fun d => Bounds g d univ r N) ∧
    Forces b (fun d => ¬ Bounds g d univ r N) := by
  obtain ⟨q,M,e,t⟩ := retain p m univ (finite_univ)
  obtain ⟨i,x,y,h⟩ := g.separated q.c q.valid
  obtain ⟨u,hx⟩ := g.conn g.root x
  obtain ⟨v,hy⟩ := g.conn g.root y
  let r := max m (max u v)
  have ex : Walk g.X g.root r x := hx.mono (by dsimp [r]; omega)
  have ey : Walk g.X g.root r y := hy.mono (by dsimp [r]; omega)
  let s : Node g := ⟨q.c,q.valid,_,q.fin.union (finiteB p m)⟩
  have a : Ext q s := ⟨(subset_union_left _ _), agreeSelf _ _⟩
  have st : ∀ z, Ext s z → AtStage p z m := by
    intro z ez
    exact ⟨e.trans (a.trans ez), (show Ball g.X g.root m ⊆ s.fixed from
      (subset_union_right _ _)).trans ez.1,fun d pd ad j x' hx' y' hy' =>
        ⟨M,t.later (a.trans ez) d pd ad j (mem_univ _) x' hx' y' hy'⟩⟩
  obtain ⟨l,N,el,k⟩ := retain s r univ finite_univ
  let b : Node g := ⟨s.c,s.valid,_,s.fin.union (finiteB p (r+N))⟩
  have eb : Ext s b := ⟨(subset_union_left _ _),agreeSelf _ _⟩
  refine ⟨l,b,r,N,st l el,st b eb,k,?_⟩
  intro d pd ad hd
  exact h ⟨N, transfer (N := N) pd (ad.symm.restrict (subset_union_right _ _)) ex
    (hd i (mem_univ _) x ex y ey) le_rfl⟩
end Grid
