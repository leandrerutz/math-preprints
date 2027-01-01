import Grid.Switch

/-! Scheduling switches while keeping unused auxiliary components intact. -/
namespace Grid
open Set
variable {V I A : Type}

/-- A legal move at a square avoiding the protected set. -/
def Move (W : Set V) (p d : Paint V I) :=
  ∃ (q : Quad V) (i j : I), q.Distinct ∧ q.Valid p i j ∧
    (∀ x ∈ W, ¬q.touches x) ∧ d = q.swap p i j

structure Batch (V I A : Type) where
  X : Graph V
  loop : ∀ x, ¬X x x
  p : Paint V I
  part : Partition X p
  i : I
  free : ∀ j, j ≠ i → Free (p j)
  W : Set V
  q : A → Quad V
  j : A → I
  valid : ∀ a, (q a).Valid p i (j a)
  avoid : ∀ a x, x ∈ W → ¬(q a).touches x
  apart : ∀ a b, a ≠ b → ∀ x, (q a).touches x → ¬(q b).touches x
  guard : A → Set V
  cl : ∀ a, Closed (p (j a)) (guard a)
  left : ∀ a, (q a).a ∈ guard a
  right : ∀ a, (q a).b ∉ guard a
  fresh : ∀ a b, a ≠ b → j a = j b → ∀ x ∈ guard a, ¬(q b).touches x

namespace Batch
variable {B : Batch V I A} {U : Set A} {c : Paint V I} {a : A}

structure State (B : Batch V I A) (U : Set A) (c : Paint V I) : Prop where
  history : Reach (Move B.W) B.p c
  pt : Partition B.X c
  free : ∀ j, j ≠ B.i → Free (c j)
  same : ∀ x, (∀ a ∈ U, ¬ (B.q a).touches x) → ∀ k y, c k x y ↔ B.p k x y
  safe : ∀ a, a ∉ U → Closed (c (B.j a)) (B.guard a)
  cut : ∀ a ∈ U, ∀ x y, (B.q a).side x y → ¬c B.i x y
  keep : ∀ x y, B.p B.i x y → (∀ a ∈ U, ¬ (B.q a).side x y) → c B.i x y
  new : ∀ x y, c B.i x y → B.p B.i x y ∨ ∃ a ∈ U, (B.q a).t.side x y
  added : ∀ a ∈ U, (B.q a).t.Fits (c B.i)

theorem start (B : Batch V I A) : B.State ∅ B.p :=
  ⟨self _ _,B.part,B.free,fun _ _ _ _ => Iff.rfl,fun a _ => B.cl a,
    fun _ e => e.elim,fun _ _ e _ => e,fun _ _ e => .inl e,fun _ e => e.elim⟩

theorem State.agree (s : B.State U c) : Agree B.p c B.W :=
  fun x hx k y => (s.same x (fun a _ => B.avoid a x hx) k y).symm

theorem State.fits (s : B.State U c) (h : a ∉ U) :
    (B.q a).Valid c B.i (B.j a) := by
  have t : ∀ x, (B.q a).touches x → ∀ k y, B.p k x y → c k x y :=
    fun x hx k y => (s.same x (fun b hb => B.apart a b (fun e => h (e.symm ▸ hb)) x hx) k y).mpr
  obtain ⟨n,⟨u,v⟩,w,z⟩ := B.valid a
  exact ⟨n,⟨t _ (.inl rfl) _ _ u,t _ (.inr (.inr (.inl rfl))) _ _ v⟩,
    t _ (.inl rfl) _ _ w,t _ (.inr (.inl rfl)) _ _ z⟩

noncomputable def act (B : Batch V I A) (a : A) (c : Paint V I) :=
  (B.q a).swap c B.i (B.j a)

theorem State.next (s : B.State U c) (h : a ∉ U) :
    B.State (insert a U) (B.act a c) := by
  have v := s.fits h
  have cut := v.cut s.pt
  have pt := v.partition s.pt B.loop
  refine ⟨s.history.trans (edge ⟨_,_,_,v.distinct s.pt B.loop,v,B.avoid a,rfl⟩),pt,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j ne
    unfold act
    by_cases w : j = B.j a
    · subst j
      rw [← Quad.rot_swap]
      apply (v.rot.cut s.pt).free (s.pt.reg B.loop _) _ (s.free _ ne)
      intro e
      exact B.right a ((s.safe a h).keep (B.left a) e)
    · rw [Quad.other _ _ ne w]
      exact s.free _ ne
  · intro x l k y
    exact (Quad.off (l a (mem_insert _ _)) _ _ _ _ _).trans
      (s.same x (fun b hb => l b (mem_insert_of_mem _ hb)) _ _)
  · intro b hb x hx y e
    have ba : b ≠ a := fun w => hb (.inl w)
    apply s.safe b (fun k => hb (.inr k)) x hx y
    by_cases w : B.j b = B.j a
    · exact (Quad.off (B.fresh _ _ ba w x hx) _ _ _ _ _).mp e
    · unfold act at e
      rw [Quad.other _ _ (Ne.symm (B.valid b).1) w] at e
      exact e
  · intro b hb x y u e
    rcases hb with rfl|hb
    · exact v.absent s.pt u e
    have ba : b ≠ a := fun w => h (w ▸ hb)
    exact s.cut b hb x y u ((Quad.off
      (B.apart _ _ ba x ((B.q b).hits (.inl u))) _ _ _ _ _).mp e)
  · intro x y e l
    have k := s.keep x y e (fun b hb => l b (.inr hb))
    rcases cut.rest _ _ k with f|f
    · exact f
    · exact (l a (.inl rfl) f).elim
  · intro x y e
    rcases v.newEdge s.pt e with k|k
    · rcases s.new _ _ k with w|⟨b,hb,z⟩
      · exact .inl w
      · exact .inr ⟨b,.inr hb,z⟩
    · exact .inr ⟨a,.inl rfl,k⟩
  · intro b hb
    rcases hb with rfl|hb
    · exact v.add
    have ba : b ≠ a := fun w => h (w ▸ hb)
    have k := s.added b hb
    exact ⟨(Quad.off (B.apart _ _ ba _ (.inl rfl)) _ _ _ _ _).mpr k.1,
      (Quad.off (B.apart _ _ ba _ (.inr (.inl rfl))) _ _ _ _ _).mpr k.2⟩

theorem run (B : Batch V I A) (fu : U.Finite) : ∃ c, B.State U c := by
  refine Finite.induction_on (C := fun U => ∃ c, B.State U c) fu ⟨_,B.start⟩ ?_
  rintro a U h _ ⟨c,s⟩
  exact ⟨_,s.next h⟩

theorem State.locality (s : B.State U c) (fu : U.Finite) :
    ∃ S : Set V, S.Finite ∧ Agree B.p c Sᶜ := by
  have f : ∀ a ∈ U, {x | (B.q a).touches x}.Finite := by
    intro a _
    exact (((finite_singleton (B.q a).d).insert (B.q a).c).insert (B.q a).b).insert (B.q a).a
  refine ⟨_,fu.biUnion f,?_⟩
  intro x hx k y
  exact (s.same x (fun a ha l => hx (mem_biUnion ha l)) k y).symm
end Batch
end Grid
