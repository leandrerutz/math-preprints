import Grid.Bridge
/-! Example 6.2. The table stores the positions of vertices in the four tours. -/
namespace Grid.Example
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
def J : Graph (Fin 11) := fun x y => x ≠ y ∧
  ¬ (x.val < 3 ∧ y.val < 3) ∧
  ¬ (3 ≤ x.val ∧ 3 ≤ y.val ∧
    (x.val+1 = y.val ∨ y.val+1 = x.val ∨ (x.val = 3 ∧ y.val = 10) ∨ (x.val = 10 ∧ y.val = 3)))
instance decJ : DecidableRel J := by unfold J; infer_instance
instance decC (n : ℕ) : DecidableRel (C n) := by unfold C;infer_instance
def pos : Fin 4 → Fin 11 → Fin 11 := ![
  ![0,8,4,5,3,9,1,10,6,2,7],
  ![0,4,9,1,6,8,5,2,10,3,7],
  ![0,6,9,7,4,2,8,5,3,1,10],
  ![0,9,4,2,10,1,7,5,8,3,6]]

theorem ip : ∀ i x y, pos i x = pos i y → x = y := by decide
noncomputable def row (i : Fin 4) := Equiv.ofBijective (pos i) ⟨ip i,Finite.surjective_of_injective (ip i)⟩
def tour (i : Fin 4) (x y : Fin 11) := C 11 (pos i x) (pos i y)
instance decTour (i) : DecidableRel (tour i) := fun _ _ => decC _ _ _
theorem full : ∀ x y, J x y ↔ ∃ i, tour i x y := by decide
theorem disjoint : ∀ x y i j, tour i x y → tour j x y → i = j := by decide
theorem common : ∀ x y z, J x y → J x z → ∃ t, J x t ∧ J y t ∧ J z t := by decide

theorem input : Cycles J 4 := by
  obtain ⟨p,h⟩ := cycle_input 11 (by decide)
  have f : ∀ i, Regular (tour i) ∧ Connected (tour i) := by
    intro i
    have q : ∀ x y, tour i x y ↔ C 11 (row i x) (row i y) := fun _ _ => Iff.rfl
    have a := Hamilton.pullback (c := p) (X := C 11) ⟨h.pt,h.conn⟩ (row i) (Equiv.refl _) q
    have eq : pull (row i) (Equiv.refl _) p 0 = tour i := by
      funext x y
      apply propext
      exact ⟨a.1.sub _ _ _,fun e => by
        obtain ⟨k,g⟩ := (a.1.exactEdges _ _).mp e
        rwa [Subsingleton.elim k 0] at g⟩
    rw [← eq]
    exact ⟨a.1.reg (fun x e => h.loop _ ((q _ _).mp e)) _,a.2 _⟩
  exact ⟨tour,fun _ e => e.1 rfl,⟨fun i => (f i).1.sym,fun i => (f i).1.deg,full,
    fun i j x y => disjoint x y i j⟩,fun i => (f i).2⟩

theorem seven (m : ℕ) (h : 3 ≤ m) : Continuum (cart (cart (C m) J) L) 7 := by
  haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  exact infinite_grid (by decide : 0 < 5)
    (finite_product (cycle_input m h) input (by decide) (by decide))
end Grid.Example
