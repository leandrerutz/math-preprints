import Grid.Criterion
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
/-! Change of vertex and colour coordinates on unlabelled decompositions. -/
namespace Grid
open Cardinal
variable {U V I J : Type} {X : Graph U} {Y : Graph V}

def pull (f : V ≃ U) (t : J ≃ I) (c : Paint U I) : Paint V J :=
  fun j x y => c (t j) (f x) (f y)

theorem Partition.pullback {c : Paint U I} (p : Partition X c) (f : V ≃ U) (t : J ≃ I)
    (a : ∀ x y, Y x y ↔ X (f x) (f y)) : Partition Y (pull f t c) := by
  refine ⟨fun i _ _ h => p.sym _ h,?_,?_,?_⟩
  · intro j x
    obtain ⟨k,l,n,r⟩ := p.deg (t j) (f x)
    refine ⟨f.symm k,f.symm l,fun h => n (f.symm.injective h),?_⟩
    intro z
    exact (r _).trans (or_congr f.eq_symm_apply.symm f.eq_symm_apply.symm)
  · intro x y
    rw [a,p.exactEdges]
    exact ⟨fun ⟨i,h⟩ => ⟨t.symm i,by simpa [pull]⟩,fun ⟨j,h⟩ => ⟨t j,h⟩⟩
  · exact fun _ _ _ _ h k => t.injective (p.unique _ _ _ _ h k)

theorem Hamilton.pullback {c : Paint U I} (p : Hamilton X c) (f : V ≃ U) (t : J ≃ I)
    (a : ∀ x y, Y x y ↔ X (f x) (f y)) : Hamilton Y (pull f t c) := by
  refine ⟨p.1.pullback f t a,?_⟩
  intro j x y
  obtain ⟨n,k⟩ := p.2 (t j) (f x) (f y)
  have l := k.map f.symm (D := pull f t c j) (fun u v h => by simpa [pull])
  exact ⟨n,by simpa using l⟩

def Iso.unpull {c d : Paint U I} (f : V ≃ U) (t : J ≃ I)
    (a : ∀ x y, Y x y ↔ X (f x) (f y)) (e : Iso Y (pull f t c) (pull f t d)) :
    Iso X c d :=
  ⟨f.symm.trans (e.f.trans f),t.symm.trans (e.j.trans t),
    fun x y => by simpa using ((a (f.symm x) (f.symm y)).symm.trans
      ((e.graph _ _).trans (a _ _))),
    fun i x y => by simpa [pull] using (e.colors (t.symm i) (f.symm x) (f.symm y))⟩

/-- Count isomorphism classes of partitions into actual copies of the
two-way infinite integer path, allowing arbitrary permutations of the parts. -/
def RayClasses (X : Graph U) (n : ℕ) :=
  Classes X (fun c : Paint U (Fin n) => ∀ i, DoubleRay (c i))
def Continuum (X : Graph U) (n : ℕ) := #(RayClasses X n) = 𝔠

theorem World.transfer [Infinite V] [Countable V] [Fintype I] (w : World U I) (h : w.Many)
    (f : V ≃ U) (a : ∀ x y, Y x y ↔ w.X (f x) (f y))
    {n} (card : Fintype.card I = n) : Continuum Y n := by
  classical
  let t : Fin n ≃ I := Fintype.equivOfCardEq ((Fintype.card_fin _).trans card.symm)
  let P := fun _ : Paint U I => True
  let R := fun c : Paint V (Fin n) => ∀ i, DoubleRay (c i)
  let M := Classes w.X P
  let N := Classes Y R
  letI := isoSetoid w.X P
  letI := isoSetoid Y R
  have nl (x) : ¬Y x x := fun e => w.loop _ ((a x x).mp e)
  let T (b : M) : {c // Hamilton Y c ∧ R c} :=
    let k := b.out.property.1.pullback f t a
    ⟨_, k, fun i => connected_ray (k.1.reg nl i) (k.2 i)⟩
  let F : M → N := fun b => ⟦T b⟧
  have inj : Function.Injective F := by
    intro b c l
    have e : Nonempty (Iso Y (pull f t b.out.val) (pull f t c.out.val)) :=
      Quotient.exact (show ⟦T b⟧ = ⟦T c⟧ from l)
    exact b.out_eq.symm.trans ((Quotient.sound (show b.out ≈ c.out from
      ⟨Iso.unpull f t a e.some⟩)).trans c.out_eq)
  exact le_antisymm (upper _ _) ((show #M = 𝔠 from h).symm.le.trans (mk_le_of_injective inj))

theorem Continuum.exists {n} (h : Continuum X n) :
    ∃ c : Paint U (Fin n), Partition X c ∧ ∀ i, DoubleRay (c i) := by
  have pos : 0 < #(RayClasses X n) := by
    rw [show #(RayClasses X n) = 𝔠 from h]
    exact aleph0_pos.trans aleph0_lt_continuum
  obtain ⟨a⟩ := mk_ne_zero_iff.mp (ne_of_gt pos)
  letI := isoSetoid X (fun c : Paint U (Fin n) => ∀ i, DoubleRay (c i))
  exact ⟨a.out.val,a.out.property.1.1,a.out.property.2⟩
end Grid
