import Init

/-!
Numerical implications in the proof of "The Kelly–Ulam reconstruction conjecture
for graphs with distinct walk sequences".  Checked using Lean 4.14.0 without Mathlib.
Variables are integers and '/' by a positive integer is floor division.
The inequalities derived from graph and analytic arguments are hypotheses.
This file does not formalize the graph theorem or the analytic lemmas.
-/
namespace DistinctWalks

-- Section 5.  All bounds include the cost of joining the two roots.
theorem interpolation (n m e p : Int) (ne : n = m + e) (he : 0 ≤ e)
    (hm : 2*p + 5 ≤ m) :
    (m-1)/2 ≤ n-p-3 ∧ 2*(p-e+(e+2)) < m ∧
    (2*(m-2)+2)/3 + (2*(p-1)+2)/3 + 2 < n := by
  omega

-- Section 6.  An exterior pole forces the exceptional zero-pole cases.
-- J = (n-q-2)/2. The last assumption is the Laurent sign inequality.
theorem exterior (n m e D p s q J delta : Int) (ne : n = m + e)
    (he : 0 ≤ e) (hd : 1 ≤ D) (degree : e ≤ 1 → 2 ≤ D)
    (dp : 0 ≤ delta) (du : delta ≤ 1)
    (qp : q ≤ p) (qs : q ≤ 2*s+1+2*delta)
    (jh : J = (n-q-2)/2) (low : 2*p+2*s+1 ≤ m)
    (signs : n-1-q+(J-delta) ≤ m-D-1) :
    m ≤ 3*q-3*e-2*D+2*delta+3 ∧
    2*(p-q)+(2*s+1+2*delta-q)+3*e+2*D ≤ 4*delta+3 ∧
    delta = 1 ∧ ((e = 0 ∧ D = 2) ∨ (e = 0 ∧ D = 3) ∨
    (e = 1 ∧ D = 2 ∧ p = q ∧ q = 2*s+3 ∧ m = 3*q-2)) := by
  omega

-- The cost of the degree indicator is 3, 6, or 4 respectively.
theorem indicator (n m e D q b cost : Int) (ne : n = m+e)
    (low : 2*q+5 ≤ m) (hi : m ≤ 3*q-3*e-2*D+5)
    (cases :
       (e = 0 ∧ D = 2 ∧ 2*b ≤ m ∧ cost = 3) ∨
       (e = 0 ∧ D = 3 ∧ 3*b ≤ m ∧ cost = 6) ∨
       (e = 1 ∧ D = 2 ∧ 2*b ≤ m ∧ cost = 4 ∧ m = 3*q-2)) :
    b ≤ n-q-cost := by
  omega

-- Reapply the sign bound after removing the smallest degree class.
theorem dropClass (n m e D p s q J b : Int) (ne : n = m+e)
    (he : 0 ≤ e) (hd : 2 ≤ D) (hb : 2 ≤ b)
    (qp : q ≤ p) (qs : q ≤ 2*s+3) (jh : J = (n-q-2)/2)
    (low : 2*p+2*s+1 ≤ m)
    (signs : n-1-q+(J-1) ≤ m-b-D) :
    e = 0 ∧ D = 2 ∧ b = 2 ∧ J = q-2 ∧
    (m = 3*q-2 ∨ m = 3*q-1) ∧ p = q ∧ m < 2*(p+1)+2*s+1 := by
  omega

-- Section 7. The parity obstruction is supplied by the graph proof.
theorem internal (n m e p s q J : Int) (ne : n = m + e)
    (hn : 14 ≤ n) (he : 0 ≤ e)
    (qp : q ≤ p) (qs : q ≤ 2*s+1) (jh : J = (n-q-2)/2)
    (degree : J ≤ q-e-1) (low : 2*p+2*s-1 ≤ m) :
    5 ≤ q ∧ 5 ≤ p ∧ 2 ≤ s ∧ e ≤ 1 ∧ m ≤ 3*q-3*e+1 := by
  omega

theorem threeOrders (n m e p s q J j : Int) (ne : n = m+e)
    (he : 0 ≤ e) (qp : q ≤ p) (qs : q ≤ 2*s+1)
    (jh : J = (n-q-2)/2) (degree : J ≤ q-e-1)
    (low : 2*p+2*s ≤ m) (gap : j = n-2*p-2*s) :
    e = 0 ∧ 0 ≤ j ∧ j ≤ 2 ∧ 2*(p-q)+(2*s+1-q)+j ≤ 2 ∧
    ((n = 3*q-1 ∧ j = 0 ∧ p = q ∧ q = 2*s+1 ∧ J = 2*s-1) ∨
     ((n = 3*q ∨ n = 3*q+1) ∧ J = q-1)) := by
  omega

-- Row spread inequality (16). Express both absolute values by their
-- four possible signed sums. The counts a and b are on the same degree.
theorem spread (eta x y c a b k : Int)
    (hx : 2*x-eta ≤ k) (hx' : eta-2*x ≤ k)
    (hy : 2*y-eta ≤ k) (hy' : eta-2*y ≤ k)
    (ha : 2*a = c+x) (hb : 2*b = c+y) :
    a-b ≤ k/2 ∧ b-a ≤ k/2 := by
  omega

-- The exceptional order. The endpoint bound and row balance imply
-- one unchanged pair per extremal row. At least s changes of each sign
-- at degree a force that degree's multiplicity to exceed J.
theorem exceptional (n p s l J u cardA cardB : Int)
    (hn : n = 2*p+2*s) (hl : p+s-1 ≤ l) (hcap : 2*l ≤ n-1)
    (hj : J = 2*s-1) (hu : s ≤ u) (ha : 2*u ≤ cardA) (hb : 2 ≤ cardB) :
    n-1-2*l = 1 ∧ 0 < cardA-J ∧ 0 < cardB-1 := by
  omega

#print axioms interpolation
#print axioms exterior
#print axioms indicator
#print axioms dropClass
#print axioms internal
#print axioms threeOrders
#print axioms spread
#print axioms exceptional

end DistinctWalks
