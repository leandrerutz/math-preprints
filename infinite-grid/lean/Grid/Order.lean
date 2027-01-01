import Grid.Lines
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
/-! Reading a finite Hamilton cycle in cyclic order. -/
namespace Grid
open Set
variable {V I : Type} {E : Graph V}

structure Cyclic (E : Graph V) where
  n : ℕ
  big : 3 ≤ n
  v : ℕ → V
  pos : V → ℕ
  bound : ∀ x, pos x < n
  atPos : ∀ x, v (pos x) = x
  atIdx : ∀ k, k < n → pos (v k) = k
  adj : ∀ i, i+1 < n → E (v i) (v (i+1))
  last : E (v 0) (v (n-1))

theorem Regular.order [Finite V] [Nonempty V] (r : Regular E) (conn : Connected E) :
    Nonempty (Cyclic E) := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨f,_,t⟩ := r.seq x
  have q : ∃ n : ℕ, ∃ a : ℤ, 0 < n ∧ f a = f (a+n) := by
    obtain ⟨a,b,n,e⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne n with u|u
    · have h := Int.toNat_of_nonneg (show 0 ≤ b-a by omega)
      exact ⟨(b-a).toNat,a,by omega,by rwa [h,show a+(b-a) = b by omega]⟩
    · have h := Int.toNat_of_nonneg (show 0 ≤ a-b by omega)
      exact ⟨(a-b).toNat,b,by omega,by rw [h,show b+(a-b) = a by omega,e]⟩
  let n := Nat.find q
  obtain ⟨a,h,e⟩ := Nat.find_spec q
  change 0 < n at h
  change f a = f (a+n) at e
  have next (z : ℤ) := ((t z).2 _).mpr (Or.inr rfl)
  have last : E (f a) (f (a+n-1)) := by
    have := ((t (a+n)).2 _).mpr (Or.inl rfl)
    rwa [← e] at this
  have big : 3 ≤ n := by
    have w : n ≠ 1 := by
      intro k
      rw [k] at e
      exact r.loop _ (e.symm ▸ next a)
    have z : n ≠ 2 := by
      intro k
      exact (t (a+1)).1 (by rwa [show a+1-1 = a by omega,show a+1+1 = a+n by omega])
    omega
  let v (k : ℕ) := f (a+k)
  have diff (k j : ℕ) (u : k < j) (b : j < n) (w : v k = v j) : False := by
    have l : j-k < Nat.find q := lt_of_le_of_lt (Nat.sub_le _ _) b
    exact Nat.find_min q l ⟨a+k,by omega,by rw [show a+(k:ℤ)+↑(j-k) = a+j by omega];exact w⟩
  have inj (k j : ℕ) (u : k < n) (b : j < n) (w : v k = v j) : k = j := by
    rcases lt_trichotomy k j with l|l|l
    · exact (diff _ _ l b w).elim
    · exact l
    · exact (diff _ _ l u w.symm).elim
  have e0 : v 0 = f a := by simp [v]
  have en : v (n-1) = f (a+n-1) := by dsimp [v];congr 1;omega
  have n1 : v 1 ≠ v (n-1) := fun w => by
    have := inj 1 (n-1) (by omega) (by omega) w
    omega
  have adj (k : ℕ) : E (v k) (v (k+1)) := by
    simpa [v,← add_assoc] using next (a+k)
  have l : E (v 0) (v (n-1)) := by rwa [e0,en]
  have span (y : V) : ∃ k < n, v k = y := by
    apply (conn (v 0) y).keep (P := fun u => ∃ k < n, v k = u) _ ⟨0,h,rfl⟩
    rintro u z s ⟨k,b,rfl⟩
    by_cases z0 : k = 0
    · subst k
      rcases ((r.deg _).neighbors (adj 0) l n1 z).mp s with rfl|rfl
      · exact ⟨1,by omega,rfl⟩
      · exact ⟨n-1,by omega,rfl⟩
    rcases ((t (a+k)).2 z).mp s with rfl|rfl
    · exact ⟨k-1,by omega,by dsimp [v];congr 1;omega⟩
    · by_cases eq : k+1 = n
      · exact ⟨0,h,by rw [e0,e];congr 1;omega⟩
      · exact ⟨k+1,by omega,by dsimp [v];congr 1;omega⟩
  choose pos lt good using span
  exact ⟨n,big,v,pos,lt,good,fun k h => inj _ _ (lt _) h (good _),fun k _ => adj k,l⟩
end Grid
