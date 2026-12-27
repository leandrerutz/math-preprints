import Orders

/- A direct corollary for the case singled out by Goel in Section 7.
   The first factor has the literal adjacency of the m-cycle, with
   ordinary successive pairs and the edge from m-1 back to 0.
   No decomposition of this first factor is assumed. -/

set_option autoImplicit false
namespace SmallRank
open Orders
variable {m : ℕ} {W : Type}

/-- Vertices are 0,...,m-1. The last two disjuncts supply the wrap edge. -/
def cycle (m : ℕ) (hm : 3 ≤ m) : SimpleGraph (Fin m) where
  Adj x y := x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
    (x.val + 1 = m ∧ y.val = 0) ∨ (y.val + 1 = m ∧ x.val = 0)
  symm := by intro x y h; omega
  loopless := by intro x; omega

private theorem toNat (x y a : Fin m) (l : List (Fin m)) :
    consecutive x y a l ↔ consecutive x.val y.val a.val (l.map Fin.val) := by
  induction l generalizing a with
  | nil => simp [consecutive]
  | cons b t ih =>
    rw [List.map_cons, consecutive, consecutive, ih]
    simp only [Fin.val_inj]

private theorem segment (x y a b : ℕ) :
    consecutive x y a (List.range' (a+1) b ++ [0]) ↔
      (a ≤ x ∧ x+1 = y ∧ y ≤ a+b) ∨ (a ≤ y ∧ y+1 = x ∧ x ≤ a+b) ∨
      (x = a+b ∧ y = 0) ∨ (y = a+b ∧ x = 0) := by
  induction b generalizing a with
  | zero => simp [consecutive]; omega
  | succ b ih =>
    change consecutive x y a ((a+1) :: (List.range' (a+1+1) b ++ [0])) ↔ _
    rw [consecutive, ih]
    omega

/-- The increasing cyclic ordering uses exactly the edges of the cycle. -/
theorem oneCycle (hm : 3 ≤ m) : partition (cycle m hm).Adj 1 := by
  cases m with
  | zero => omega
  | succ n =>
    let a : Fin (n+1) := 0
    let l : List (Fin (n+1)) := (List.finRange n).map Fin.succ
    have order : a :: l = List.finRange (n+1) := (List.finRange_succ_eq_map n).symm
    have nat : l.map Fin.val = List.range' 1 n := by
      have e := List.map_coe_finRange (n+1)
      rw [← order, List.map_cons, List.range_eq_range'] at e
      exact (List.cons.inj e).2
    have legal (x y : Fin (n+1)) : onTour a l x y ↔ (cycle (n+1) hm).Adj x y := by
      rw [onTour, toNat, List.map_append, nat, List.map_singleton]
      change consecutive x.val y.val 0 (List.range' (0+1) n ++ [0]) ↔ _
      rw [segment]
      simp only [cycle]
      omega
    refine ⟨fun _ => a,fun _ => l, ?_, ?_⟩
    · intro i
      refine ⟨?_,?_,?_,fun x y => (legal x y).mp⟩
      · rw [order, List.length_finRange]; exact hm
      · rw [order]; exact List.nodup_finRange _
      · intro x; rw [order]; exact List.mem_finRange x
    · intro x y adj
      exact ⟨0, (legal x y).mpr adj, fun i _ => Subsingleton.elim _ _⟩

/-- Every cycle length at least three, and every positive rank of H. -/
theorem allRanks [Fintype W] {H : SimpleGraph W} {s : ℕ}
    (hm : 3 ≤ m) (hs : 1 ≤ s) (h : Bermond.HamiltonDecomposition H s) :
    Bermond.HamiltonDecomposition (cycle m hm □ H) (1+s) :=
  Bermond.hamiltonDecomposition_boxProd (by decide : 1 ≤ 1) hs
    (Comparison.equivalent.mp (oneCycle hm)) h

/-- In particular this covers every odd m and every order from 9 through 20.
    The second factor needs only a decomposition into four Hamilton cycles. -/
theorem rankFour [Fintype W] {H : SimpleGraph W}
    (hm : 3 ≤ m) (h : Bermond.HamiltonDecomposition H 4) :
    Bermond.HamiltonDecomposition (cycle m hm □ H) 5 :=
  allRanks hm (by decide : 1 ≤ 4) h

end SmallRank

#print SmallRank.cycle
#check SmallRank.allRanks
#check SmallRank.rankFour
#print axioms SmallRank.rankFour

