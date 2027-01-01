import Grid.Cut
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.Perm.Basic
/-! Line coordinates for arbitrary infinite 2-regular components. -/
namespace Grid
open Set
variable {V D : Type} {E : Graph V}

theorem Two.neighbors {x a b : V} (t : Two E x) (h : E x a) (k : E x b) (n : a ≠ b) :
    ∀ z, E x z ↔ z = a ∨ z = b := by
  obtain ⟨z,_,p⟩ := t.other h
  rcases (p _).mp k with e|e
  · exact (n e.symm).elim
  · exact e.symm ▸ p

theorem Regular.seq (r : Regular E) (x : V) :
    ∃ f : ℤ → V, f 0 = x ∧ ∀ i, f (i-1) ≠ f (i+1) ∧
      ∀ y, E (f i) y ↔ y = f (i-1) ∨ y = f (i+1) := by
  let D := {e : V × V // E e.1 e.2}
  let rev : D ≃ D := ⟨fun p => ⟨(p.val.2,p.val.1),r.sym p.property⟩,
    fun p => ⟨(p.val.2,p.val.1),r.sym p.property⟩,fun _ => rfl,fun _ => rfl⟩
  have two (p : D) := (r.deg _).other p.property
  let other : D → D := fun p => ⟨(p.val.1,(two p).choose),
    ((two p).choose_spec.2 _).mpr (.inr rfl)⟩
  have diff (p : D) : (other p).val.2 ≠ p.val.2 := (two p).choose_spec.1
  have inv : Function.Involutive other := by
    intro p
    have e : E p.val.1 (other (other p)).val.2 := (other (other p)).property
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (((two p).choose_spec.2 _).mp e).resolve_right (diff (other p))
  let s : Equiv.Perm D := rev.trans ⟨other,other,inv,inv⟩
  obtain ⟨a,_,_,k⟩ := r.deg x
  let e : D := ⟨(x,a),(k a).mpr (.inl rfl)⟩
  let w (n : ℤ) := (s ^ n) e
  have add (i : ℤ) : w (i+1) = other (rev (w i)) := by
    dsimp only [w]
    rw [add_comm, zpow_add, zpow_one]
    rfl
  let f (n : ℤ) := (w n).val.1
  have fst (i) : f (i+1) = (w i).val.2 := by
    dsimp only [f]
    rw [add]
    rfl
  refine ⟨f,by simp [f,w,e],?_⟩
  intro i
  have pred : (w (i-1)).val.2 = f i := by rw [← fst];simp
  have prev : E (f i) (f (i-1)) := by
    have a := (w (i-1)).property
    rw [pred] at a
    exact r.sym a
  have next : E (f i) (f (i+1)) := by rw [fst];exact (w i).property
  have n : f (i-1) ≠ f (i+1) := by
    rw [fst]
    have t : w i = other (rev (w (i-1))) := by simpa using add (i-1)
    rw [t]
    exact Ne.symm (diff _)
  exact ⟨n,(r.deg _).neighbors prev next n⟩

theorem seq_inj {f : ℤ → V} (r : Regular E) (free : Free E)
    (t : ∀ i, f (i-1) ≠ f (i+1) ∧ ∀ y, E (f i) y ↔ y = f (i-1) ∨ y = f (i+1)) :
    Function.Injective f := by
  classical
  by_contra hn
  have q : ∃ n : ℕ, ∃ a b : ℤ, a < b ∧ b-a = n ∧ f a = f b := by
    unfold Function.Injective at hn
    push_neg at hn
    obtain ⟨a,b,e,n⟩ := hn
    rcases lt_or_gt_of_ne n with h|h
    · exact ⟨(b-a).toNat,a,b,h,(Int.toNat_of_nonneg (by omega)).symm,e⟩
    · exact ⟨(a-b).toNat,b,a,h,(Int.toNat_of_nonneg (by omega)).symm,e.symm⟩
  obtain ⟨a,b,h,l,e⟩ := Nat.find_spec q
  have p := ((t a).2 _).mpr (.inr rfl)
  have k := ((t b).2 _).mpr (.inl rfl)
  rw [← e] at k
  have n : a+1 ≠ b := fun u => r.loop _ ((congrArg f u).trans e.symm ▸ p)
  have m : a+2 ≠ b := by
    intro v
    exact (t (a+1)).1 (by rwa [show a+1-1 = a by omega, show a+1+1 = b by omega])
  have ne : f (a+1) ≠ f (b-1) := by
    intro v
    have := Int.toNat_of_nonneg (show 0 ≤ b-1-(a+1) by omega)
    exact Nat.find_min q (m := (b-1-(a+1)).toNat) (by omega)
      ⟨a+1,b-1,by omega,by omega,v⟩
  apply free _ ((finite_Icc a b).image f) _ (f a) (mem_image_of_mem _ (left_mem_Icc.mpr h.le))
  rintro _ ⟨i,hi,rfl⟩ y adj
  rw [mem_Icc] at hi
  by_cases boundary : i = a ∨ i = b
  · have eq : f i = f a := boundary.elim (fun w => congrArg f w) (fun w => (congrArg f w).trans e.symm)
    rw [eq] at adj
    rcases ((r.deg _).neighbors p k ne _).mp adj with rfl|rfl <;>
      exact mem_image_of_mem _ (mem_Icc.mpr (by omega))
  · rcases ((t i).2 _).mp adj with rfl|rfl <;>
      exact mem_image_of_mem _ (mem_Icc.mpr (by omega))

structure Lines (E : Graph V) (D : Type) where
  f : D → ℤ → V
  inj : ∀ {d x e y}, f d x = f e y → d = e ∧ x = y
  onto : ∀ x, ∃ d z, x = f d z
  adj : ∀ d z v, E (f d z) v ↔ v = f d (z-1) ∨ v = f d (z+1)

def DoubleRay (E : Graph V) := Nonempty (Lines E Unit)

theorem seq_reach (f : ℤ → V)
    (h : ∀ x y, E (f x) y ↔ y = f (x-1) ∨ y = f (x+1)) (x y : ℤ) :
    Reach E (f x) (f y) := by
  have t : ∀ z : ℤ, Reach E (f x) (f (x+z)) := by
    intro z
    induction z using Int.induction_on with
    | hz => simpa using self E (f x)
    | hp n ih => exact ih.trans (edge ((h _ _).mpr (.inr (by rw [add_assoc]))))
    | hn n ih => exact ih.trans (edge ((h _ _).mpr (.inl (by congr 1;omega))))
  simpa using t (y-x)
end Grid
