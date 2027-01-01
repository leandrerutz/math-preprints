import Grid.Batch
/-! Reduction of the covering lemma to static, finite geometric data.
The separator switches precede this batch. The remaining switches consist of
caps, optional mergers, and a single opening. -/
namespace Grid
open Set
variable {V I A : Type}

def Remain (B : Batch V I A) (C : Set A) (x y : V) :=
  B.p B.i x y ∧ ∀ a ∈ C, ¬ (B.q a).side x y

structure Frame (B : Batch V I A) where
  S : Set V
  fin : S.Finite
  inside : B.W ⊆ S
  C : Set A
  exit : A
  fresh : exit ∉ C
  old : Free (B.p B.i)
  inner : ∀ a ∈ C, (B.q a).a ∈ S ∧ (B.q a).c ∈ S
  outer : ∀ a ∈ C, (B.q a).b ∉ S ∧ (B.q a).d ∉ S
  bounded : Closed (Remain B C) S
  escape : ∀ U : Set V, U.Finite → Closed (Remain B C) U →
    ∀ a ∈ C, (B.q a).b ∉ U ∧ (B.q a).d ∉ U
  join : ∀ a, a ∉ C → a ≠ exit → ∀ x, (B.q a).touches x → x ∈ S
  source : (B.q exit).a ∈ S
  outside : (B.q exit).c ∉ S
  network : ∀ U : Set V, Closed (Remain B C) U →
    (∀ a, a ≠ exit → ((B.q a).a ∈ U ↔ (B.q a).c ∈ U)) →
    (B.q exit).a ∈ U → ∀ a ∈ C, (B.q a).a ∈ U

namespace Frame
variable {B : Batch V I A} (D : Frame B) {c : Paint V I}

theorem core (s : B.State D.C c) {U : Set V} (cl : Closed (c B.i) U) :
    Closed (Remain B D.C) U :=
  fun x hx y h => cl x hx y (s.keep _ _ h.1 h.2)

theorem closed (s : B.State D.C c) : Closed (c B.i) D.S := by
  intro x hx y e
  rcases s.new _ _ e with w|⟨a,ha,k⟩
  · exact D.bounded x hx y ⟨w,fun b hb u => s.cut b hb _ _ u e⟩
  obtain ⟨i,j⟩ := D.inner a ha
  obtain ⟨l,m⟩ := D.outer a ha
  rcases k with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact j
  · exact i
  · exact (l hx).elim
  · exact (m hx).elim

theorem hits (s : B.State D.C c) {U : Set V} (fu : U.Finite)
    (cl : Closed (c B.i) U) {x : V} (hx : x ∈ U) :
    ∃ a ∈ D.C, (B.q a).a ∈ U := by
  by_contra hn
  apply D.old U fu _ x hx
  intro u hu v e
  apply cl _ hu
  apply s.keep _ _ e
  intro a ha w
  have t := D.escape _ fu (D.core s cl) a ha
  have k : (B.q a).a ∉ U := fun l => hn ⟨a,ha,l⟩
  have z : (B.q a).c ∉ U := fun l => k (cl _ l _ (s.pt.sym _ (s.added a ha).1))
  rcases w with (⟨rfl,_⟩|⟨rfl,_⟩)|(⟨rfl,_⟩|⟨rfl,_⟩)
  · exact k hu
  · exact t.1 hu
  · exact z hu
  · exact t.2 hu

theorem dest (s : B.State D.C c) {U : Set V} (fu : U.Finite)
    (cl : Closed (c B.i) U) : U ⊆ D.S := by
  intro x hx
  have f : {y | Reach (c B.i) x y}.Finite := fu.subset (fun _ h => cl.keep hx h)
  obtain ⟨a,ha,t⟩ := D.hits s f (closedReach _ x) (self _ _)
  exact (D.closed s).keep (D.inner a ha).1 (Reach.rev t (s.pt.sym _))

structure Merged (D : Frame B) (c d : Paint V I) (J : Set A) : Prop where
  cert : ∃ U ⊆ D.C ∪ J, B.State U d
  closed : Closed (d B.i) D.S
  extend : ∀ x y, Reach (c B.i) x y → Reach (d B.i) x y
  links : ∀ a ∈ J, Reach (d B.i) (B.q a).a (B.q a).c

theorem merge (s : B.State D.C c) {J : Set A} (fj : J.Finite)
    (ok : ∀ a ∈ J, a ∉ D.C ∧ a ≠ D.exit) : ∃ d, D.Merged c d J := by
  revert ok
  refine Set.Finite.induction_on (C := fun J =>
      (∀ a ∈ J, a ∉ D.C ∧ a ≠ D.exit) → ∃ d, D.Merged c d J) fj ?_ ?_
  · exact fun _ => ⟨c,⟨D.C,subset_union_left _ _,s⟩,D.closed s,fun _ _ h => h,fun _ h => h.elim⟩
  intro a J n _ ih ok
  obtain ⟨d,⟨U,sub,t⟩,cl,k,l⟩ := ih (fun b hb => ok b (.inr hb))
  obtain ⟨nc,ne⟩ := ok a (.inl rfl)
  have out : a ∉ U := fun h => (sub h).elim nc n
  have small : U ⊆ D.C ∪ insert a J := fun _ h => (sub h).imp_right Or.inr
  by_cases w : Reach (d B.i) (B.q a).a (B.q a).c
  · refine ⟨d,⟨U,small,t⟩,cl,k,?_⟩
    rintro b (rfl|hb)
    · exact w
    · exact l b hb
  have v := t.fits out
  have p := t.next out
  have inside := D.join a nc ne
  have m := fun {x y} (e : Reach (d B.i) x y) =>
    (v.cut t.pt).merge (t.pt.reg B.loop _) w (p.pt.sym _) D.fin cl
      (inside _ (.inl rfl)) (inside _ (.inr (.inr (.inl rfl)))) e
  refine ⟨_,⟨insert a U,insert_subset (.inr (.inl rfl)) small,p⟩,
    v.closed t.pt cl inside,fun x y h => m (k x y h),?_⟩
  rintro b (rfl|hb)
  · exact edge v.add.1
  · exact m (l b hb)

def jobs := {a | a ∉ D.C ∧ a ≠ D.exit}

theorem one (s : B.State D.C c) {d} (m : D.Merged c d D.jobs)
    (x : V) (hx : x ∈ D.S) : Reach (d B.i) (B.q D.exit).a x := by
  obtain ⟨_,_,u⟩ := m.cert
  let z := (B.q D.exit).a
  let U := {y | Reach (d B.i) z y}
  have cl : Closed (c B.i) U := fun a ha b e => Reach.trans ha (m.extend _ _ (edge e))
  have link : ∀ a, a ≠ D.exit → ((B.q a).a ∈ U ↔ (B.q a).c ∈ U) := by
    intro a ne
    have r : Reach (d B.i) (B.q a).a (B.q a).c := by
      by_cases h : a ∈ D.C
      · exact m.extend _ _ (edge (s.added a h).1)
      · exact m.links _ ⟨h,ne⟩
    exact ⟨fun h => Reach.trans h r,fun h => Reach.trans h (r.rev (u.pt.sym _))⟩
  have f : {y | Reach (c B.i) x y}.Finite :=
    D.fin.subset (fun _ h => (D.closed s).keep hx h)
  obtain ⟨a,ha,t⟩ := D.hits s f (closedReach _ x) (self _ _)
  exact Reach.trans (D.network U (D.core s cl) link (self _ _) a ha)
    (m.extend _ _ (Reach.rev t (s.pt.sym _)))

theorem cover [Finite A] :
    ∃ d, Reach (Move B.W) B.p d ∧ Partition B.X d ∧ (∀ i, Free (d i)) ∧ Agree B.p d B.W ∧
      (∃ S : Set V, S.Finite ∧ Agree B.p d Sᶜ) ∧
      ∀ x ∈ B.W, ∀ y ∈ B.W, Reach (d B.i) x y := by
  obtain ⟨c,s⟩ := B.run (Set.toFinite D.C)
  obtain ⟨d,m⟩ := D.merge s (Set.toFinite D.jobs) (fun _ h => h)
  obtain ⟨U,sub,t⟩ := m.cert
  have ne : D.exit ∉ U := fun l => (sub l).elim D.fresh (fun k => k.2 rfl)
  have f := t.fits ne
  have p := t.next ne
  have sep : ¬ Reach (d B.i) (B.q D.exit).a (B.q D.exit).c :=
    fun e => D.outside (m.closed.keep D.source e)
  have r := t.pt.reg B.loop B.i
  refine ⟨_,p.history,p.pt,?_,p.agree,p.locality (Set.toFinite _),?_⟩
  · intro j
    by_cases w : j = B.i
    · subst j
      apply (f.cut t.pt).opening r sep f.add.1
      · intro L fl cl h
        have k : Closed (c B.i) L := fun x hx y e => cl.keep hx (m.extend x y (edge e))
        exact D.outside (D.dest s fl k h)
      · intro L fl cl x hx
        have k : Closed (c B.i) L := fun x hx y e => cl.keep hx (m.extend x y (edge e))
        exact cl.keep hx ((D.one s m x (D.dest s fl k hx)).rev r.sym)
    · exact p.free j w
  · intro x hx y hy
    have u := (f.cut t.pt).preserve r sep (p.pt.sym _) D.fin m.closed D.source
    have keep : ∀ z ∈ D.S, Reach (B.act D.exit d B.i) (B.q D.exit).a z := by
      intro z hz
      have l := D.one s m z hz
      apply l.keep (P := fun w => w ∈ D.S ∧ Reach (B.act D.exit d B.i) (B.q D.exit).a w)
        _ ⟨D.source,self _ _⟩ |>.2
      intro a b e ha
      refine ⟨m.closed _ ha.1 _ e,ha.2.trans ?_⟩
      rcases (f.cut t.pt).rest _ _ e with w|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact edge w
      · exact u
      · exact u.rev (p.pt.sym _)
      · exact (D.outside ha.1).elim
      · exact (D.outside (m.closed _ ha.1 _ e)).elim
    exact ((keep x (D.inside hx)).rev (p.pt.sym _)).trans (keep y (D.inside hy))
end Frame
end Grid
