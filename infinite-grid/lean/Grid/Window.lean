import Grid.Frame
import Mathlib.Data.Int.Interval
/-! Coordinates of the window, the cuts, and the spare column pairs. -/
namespace Grid
open Set
set_option maxHeartbeats 800000
variable {D V I L : Type}

structure Strip (D : Type) where
  root : D
  h : ℤ
  M : ℤ
  pos : 1 ≤ h
  nonneg : 0 ≤ M

namespace Strip
variable (w : Strip D)
def low := -2*w.h
def top := 2*w.h-1
def Row (y : ℤ) := w.low ≤ y ∧ y ≤ w.top
def radius (y : ℤ) := w.M + 20*w.h+2 + 4*(y/2)
def slot (k : Bool) (y : ℤ) := if k then w.radius y else w.M + 6*w.h + 1 + 2*y
def dir (s : Bool) (x : ℤ) := if s then x else -x
def Within (x y : ℤ) := w.Row y ∧ -w.radius y ≤ x ∧ x ≤ w.radius y
def Small (x y : ℤ) := w.low < y ∧ y < w.top ∧ -w.M ≤ x ∧ x ≤ w.M

structure Job (w : Strip D) where
  d : D
  k : Bool
  s : Bool
  y : ℤ
  row : w.Row y
  even : k = true → y % 2 = 0
  final : k = false → y = w.top → d = w.root ∧ s = true

variable {w}
namespace Job
variable (a : Job w)
def x := dir a.s (w.slot a.k a.y)
def z := dir a.s (w.slot a.k a.y + 1)
theorem outside : (a.x < -w.M ∨ w.M < a.x) ∧ (a.z < -w.M ∨ w.M < a.z) := by
  obtain ⟨l,r⟩ := a.row
  have := w.pos
  simp only [x,z,dir,slot,radius,low,top] at *
  split_ifs <;> omega
theorem inside (h : a.k = false) {y : ℤ} (r : w.Row y) :
    (-w.radius y ≤ a.x ∧ a.x ≤ w.radius y) ∧ (-w.radius y ≤ a.z ∧ a.z ≤ w.radius y) := by
  have := a.row
  have := w.pos
  have := w.nonneg
  simp only [x,z,dir,slot,h,Bool.false_eq_true,if_false,radius,Row,low,top] at *
  split_ifs <;> omega

theorem eq {b : Job w} (d : a.d = b.d) (k : a.k = b.k) (s : a.s = b.s) (y : a.y = b.y) :
    a = b := by
  cases a; cases b
  simp only at *
  congr

theorem disjoint {b : Job w} (d : a.d = b.d) (u : ℤ)
    (l : u = a.x ∨ u = a.z) (r : u = b.x ∨ u = b.z) : a = b := by
  have ha := a.row
  have hb := b.row
  have ea := a.even
  have eb := b.even
  have := w.pos
  have := w.nonneg
  have sign (c : Job w) (t : u = c.x ∨ u = c.z) : c.s = true ↔ 0 < u := by
    have := c.row
    simp only [x,z,dir,slot,radius,Row,low,top] at *
    split_ifs at t <;> first | exact iff_of_true (by assumption) (by omega) |
      exact iff_of_false (by assumption) (by omega)
  have sk : a.s = b.s := by
    have h := (sign a l).trans (sign b r).symm
    cases u : a.s <;> cases v : b.s <;> simp [u,v] at *
  apply a.eq d _ sk
  all_goals
    simp only [x,z,dir,slot,radius,Row,low,top,sk] at *
    cases ka : a.k <;> cases kb : b.k <;> simp only [ka,kb,Bool.false_eq_true,if_false,if_true,
      forall_const] at *
    all_goals split_ifs at l r <;> first | rfl | omega

end Job

variable (w)
instance [Finite D] : Finite (Job w) := by
  let f : Job w → D × Bool × Bool × Set.Icc w.low w.top :=
    fun a => (a.d,a.k,a.s,⟨a.y,a.row⟩)
  apply Finite.of_injective f
  intro a b h
  simp only [f,Prod.mk.injEq,Subtype.mk.injEq] at h
  exact a.eq h.1 h.2.1 h.2.2.1 h.2.2.2

theorem rowTop : w.Row w.top := by
  have := w.pos
  unfold Row low top
  omega
def last : Job w := ⟨w.root,false,true,w.top,w.rowTop,by simp,by simp⟩
def cap (d : D) (s : Bool) (y : ℤ) (r : w.Row y) : Job w :=
  ⟨d,true,s,2*(y/2),by unfold Row low top at *; omega,by omega,by simp⟩
def between (d : D) (s : Bool) (y : ℤ) (r : w.Row y) (l : y < w.top) : Job w :=
  ⟨d,false,s,y,r,by simp,by omega⟩

theorem room {y : ℤ} (r : w.Row y) : w.M + 1 < w.radius y := by
  have := w.pos
  unfold Row low top at r
  unfold radius
  omega
theorem smallIn {x y : ℤ} (h : w.Small x y) : w.Within x y := by
  have t : w.Row y := ⟨le_of_lt h.1, le_of_lt h.2.1⟩
  have := w.room t
  unfold Small at h
  exact ⟨t,by omega⟩

theorem finite : {p : ℤ × ℤ | w.Within p.1 p.2}.Finite := by
  refine ((finite_Icc (-(w.M+30*w.h)) (w.M+30*w.h)).prod
    (finite_Icc w.low w.top)).subset ?_
  rintro ⟨x,y⟩ ⟨r,l,u⟩
  have := w.pos
  refine ⟨?_,r⟩
  simp only [mem_Icc,Row,low,top,radius] at *
  omega
end Strip
end Grid
