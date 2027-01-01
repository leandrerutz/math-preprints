import Grid.Order
import Grid.Ordered
import Grid.Forest

namespace Grid
variable {V : Type} {k : ℕ} {X : Graph V} {p : Paint V (Option (Fin k))}

theorem size (pt : Partition X p) (nl : ∀ x, ¬X x x) (c : Cyclic (p none)) :
    k+2 ≤ c.n := by
  let u := c.v 0
  have n (i : Option (Fin k)) : ∃ v, p i u v := by
    obtain ⟨a,_,_,h⟩ := pt.deg i u
    exact ⟨_,(h _).mpr (.inl rfl)⟩
  choose v e using n
  let f : Option (Option (Fin k)) → V := fun i => i.elim u v
  have j : Function.Injective f := by
    rintro (a|a) (b|b) h
    · rfl
    · exact (nl _ (pt.sub _ _ _ ((show u = v b from h).symm ▸ e b : p b u u))).elim
    · exact (nl _ (pt.sub _ _ _ ((show v a = u from h) ▸ e a : p a u u))).elim
    · exact congrArg some (pt.unique _ _ _ _ (e a) ((show v a = v b from h).symm ▸ e b))
  let t (i) : Fin c.n := ⟨c.pos (f i),c.bound _⟩
  have l : Function.Injective t := by
    intro a b h
    apply j
    exact (c.atPos _).symm.trans ((congrArg c.v (congrArg Fin.val h)).trans (c.atPos _))
  simpa using Fintype.card_le_of_injective t l

set_option maxHeartbeats 1500000
theorem selection (pt : Partition X p) (nl : ∀ x, ¬X x x) (c : Cyclic (p none)) :
    Nonempty (Cuts p none) := by
  classical
  have large := size pt nl c
  let u := c.v 0
  let v := c.v (c.n-1)
  let x (i : Fin k) := c.v (i.val+1)
  have xu : c.pos u = 0 := c.atIdx _ (by omega)
  have xv : c.pos v = c.n-1 := c.atIdx _ (by omega)
  have xp (i : Fin k) : c.pos (x i) = i.val+1 := c.atIdx _ (by omega)
  have xj : Function.Injective x := by
    intro a b h
    have := (xp a).symm.trans ((congrArg _ h).trans (xp b))
    exact Fin.ext (by omega)
  have xu' (i : Fin k) : x i ≠ u := fun h => by
    have := xp i
    rw [h,xu] at this
    omega
  have ends (i j : Fin k) :
      ∃ f : Bool → V, Function.Injective f ∧ ∀ t, p (some j) (x i) (f t) := by
    obtain ⟨a,b,n,h⟩ := pt.deg (some j) (x i)
    refine ⟨fun t => if t then a else b,?_,?_⟩
    · rintro (_|_) (_|_) <;> simp [n,Ne.symm n]
    · rintro (_|_) <;> simp [h]
  choose f inj ed using ends
  let nbr (i : Fin k) (t : Fin k × Bool) := f i t.1 t.2
  have good (i : Fin k) (t : Fin k × Bool) := ed i t.1 t.2
  have simple (i) : Function.Injective (nbr i) := by
    rintro ⟨a,m⟩ ⟨b,n⟩ h
    change f i a m = f i b n at h
    have e := Option.some.inj (pt.unique _ _ _ _ (ed i a m) (h.symm ▸ ed i b n))
    subst b
    exact Prod.ext rfl (inj _ _ h)
  have loop (i t) : nbr i t ≠ x i := by
    intro h
    have l : p (some t.1) (x i) (nbr i t) := good i t
    rw [h] at l
    exact nl _ (pt.sub _ _ _ l)
  have skip (i : Fin k) : u = v ∨ ∃ w ∈ insert u (Cells.earlier x i), ∀ a, nbr i a ≠ w := by
    have l : c.v i.val ∈ insert u (Cells.earlier x i) := by
      by_cases h : i.val = 0
      · exact Finset.mem_insert.mpr (.inl (congrArg c.v h))
      let j : Fin k := ⟨i.val-1,by omega⟩
      exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
        ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [j];omega⟩,
          congrArg c.v (by dsimp [j];omega)⟩))
    refine .inr ⟨_,l,?_⟩
    intro a h
    have q : p (some a.1) (x i) (nbr i a) := good i a
    rw [h] at q
    have eq := pt.unique _ _ _ _ q (pt.sym none (c.adj i.val (by omega)))
    contradiction
  obtain ⟨ch,bij,uniq,avoid,later⟩ := Cells.ordered (Fintype.card_fin k) x nbr simple loop u v skip
  let e := Equiv.ofBijective _ bij
  let y (a : Fin k) := nbr a (ch a)
  let A (t : Option (Fin k)) := t.elim u (fun i => x (e.symm i))
  let B (t : Option (Fin k)) := t.elim v (fun i => y (e.symm i))
  have ev (i : Fin k) : (ch (e.symm i)).1 = i := e.apply_symm_apply _
  have rank (i : Fin k) : c.pos (x i) < c.pos (y i) := by
    rw [xp]
    generalize h : c.pos (y i) = n
    by_contra hn
    have r : y i = c.v n := (c.atPos _).symm.trans (congrArg _ h)
    by_cases w : n = 0
    · exact (avoid i).1 (r.trans (congrArg _ w))
    let j : Fin k := ⟨n-1,by omega⟩
    have z := later i j (r.trans (congrArg c.v (by dsimp [j];omega)))
    dsimp [j] at z
    omega
  have term (a : ℕ) (h : k < a) (l : a < c.n) : ∀ j, A j ≠ c.v a := by
    rintro (_|j) n
    · have eq := (xu.symm.trans (congrArg _ (show u = _ from n))).trans (c.atIdx _ l)
      omega
    · have eq := ((xp (e.symm j)).symm.trans (congrArg _ (show x _ = _ from n))).trans (c.atIdx _ l)
      omega
  refine ⟨A,B,?_,?_,?_,c.pos,?_,?_⟩
  · rintro (_|j)
    · exact c.last
    · have t : p (some (ch (e.symm j)).1) (x (e.symm j)) (y (e.symm j)) := good _ _
      rw [ev] at t
      exact t
  · rintro (_|i) (_|j) h
    · rfl
    · exact (xu' _ h.symm).elim
    · exact (xu' _ h).elim
    · exact congrArg some (e.symm.injective (xj h))
  · rintro (_|i) (_|j) h
    · rfl
    · exact ((avoid _).2 h.symm).elim
    · exact ((avoid _).2 h).elim
    · exact congrArg some (e.symm.injective (uniq h))
  · rintro (_|i)
    · change c.pos u < c.pos v
      omega
    · exact rank _
  · intro P l step z hz
    have j : k < c.pos z := by
      by_contra h
      by_cases w : c.pos z = 0
      · exact hz none ((congrArg c.v w.symm).trans (c.atPos _))
      let i : Fin k := ⟨c.pos z - 1,by omega⟩
      apply hz (some (e i))
      change x (e.symm (e i)) = z
      rw [e.symm_apply_apply]
      exact (congrArg c.v (by dsimp [i];omega : i.val+1 = c.pos z)).trans (c.atPos _)
    have route : ∀ n : ℕ, c.pos z ≤ n → n < c.n → P (c.v n) → P z := by
      intro n h
      induction h with
      | refl => exact fun _ u => c.atPos z ▸ u
      | @step n le ih =>
        intro h a
        apply ih (by omega)
        have ln : c.pos z ≤ n := le
        apply step _ _ (term (n+1) (by omega) h) (term n (by omega) (by omega)) _ a
        refine ⟨pt.sym _ (c.adj _ h),?_⟩
        rintro (⟨q,_⟩|⟨_,q⟩)
        · exact term _ (by omega) h none q.symm
        · exact term n (by omega) (by omega) none q.symm
    have := c.bound z
    exact route (c.n-1) (by omega) (by omega) l
end Grid
