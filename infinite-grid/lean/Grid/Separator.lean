import Grid.Cover

/-! Separating opposite red edges on two intact levels. -/
namespace Grid
open Set
def Step (u v : ℤ) := v = u-1 ∨ v = u+1
theorem Step.symm {u v} (e : Step u v) : Step v u := by unfold Step at *; omega

variable {V D I : Type} {w : World V I} {i : I} {g : Plane w i D}
structure Red (g : Plane w i D) where
  k : I
  nt : i ≠ k
  na : k ≠ g.j
  f : ℤ → ℤ → V
  pos : V → ℤ
  lev : ∀ x y, g.lev (f x y) = y
  col : ∀ x y, pos (f x y) = x
  horiz : ∀ x y u, w.std k (f x y) u ↔ u = f (x-1) y ∨ u = f (x+1) y
  vert : ∀ x y u, w.std g.j (f x y) u ↔ u = f x (y-1) ∨ u = f x (y+1)

namespace Red
variable (R : Red g)
def panel (m h : ℤ) : Quad V := ⟨R.f m h,R.f (m+1) h,R.f m (h+1),R.f (m+1) (h+1)⟩
def zone (u m h : ℤ) := {v | ∃ x y, v = R.f x y ∧
  (y = h ∨ y = h+1) ∧ (x ≤ m ↔ u ≤ m)}
variable {m h u : ℤ} {p : Paint V I}

theorem coord {a b x y} (e : R.f a b = R.f x y) : a = x ∧ b = y := by
  exact ⟨by simpa only [R.col] using congrArg R.pos e,
    by simpa only [R.lev] using congrArg g.lev e⟩

theorem on_panel {v : V} (e : (R.panel m h).touches v) :
    (R.pos v = m ∨ R.pos v = m+1) ∧ (g.lev v = h ∨ g.lev v = h+1) := by
  rcases e with rfl|rfl|rfl|rfl <;> simp [panel,R.lev,R.col]

def Clear (R : Red g) (p : Paint V I) (m h : ℤ) :=
  ∀ x y, (x = m ∨ x = m+1) ∨ (y = h ∨ y = h+1) →
    ∀ j v, w.std j (R.f x y) v ↔ p j (R.f x y) v

theorem valid (e : R.Clear p m h) : (R.panel m h).Valid p R.k g.j :=
  ⟨R.na,⟨(e m h (.inl (.inl rfl)) _ _).mp ((R.horiz _ _ _).mpr (.inr rfl)),
    (e m (h+1) (.inl (.inl rfl)) _ _).mp ((R.horiz _ _ _).mpr (.inr rfl))⟩,
    (e m h (.inl (.inl rfl)) _ _).mp ((R.vert _ _ _).mpr (.inr rfl)),
    (e (m+1) h (.inl (.inr rfl)) _ _).mp ((R.vert _ _ _).mpr (.inr rfl))⟩

theorem admissible (hp : w.Ok p) (e : R.Clear p m h) :
    w.Ok ((R.panel m h).swap p R.k g.j) := by
  apply hp.swap (R.valid e)
  · intro l
    obtain ⟨x,hx⟩ := l.keep (P := fun v => ∃ x, v = R.f x h) (by
      rintro _ u a ⟨x,rfl⟩
      rcases (R.horiz x h u).mp ((e x h (.inr (.inl rfl)) _ _).mpr a) with k|k <;>
        exact ⟨_,k⟩) ⟨m,rfl⟩
    have := (R.coord hx).2
    omega
  · intro l
    obtain ⟨y,hy⟩ := l.keep (P := fun v => ∃ y, v = R.f m y) (by
      rintro _ u a ⟨y,rfl⟩
      rcases (R.vert m y u).mp ((e m y (.inl (.inl rfl)) _ _).mpr a) with k|k <;>
        exact ⟨_,k⟩) ⟨h,rfl⟩
    have := (R.coord hy).1
    omega

theorem closed (hp : w.Ok p) (e : R.Clear p m h) (u : ℤ) :
    Closed ((R.panel m h).swap p R.k g.j R.k) (R.zone u m h) := by
  rintro _ ⟨x,y,rfl,hy,hx⟩ v a
  have good := R.valid e
  rcases good.newEdge hp.pt a with old|new
  · have step := (R.horiz _ _ _).mp ((e x y (.inr hy) _ _).mpr old)
    have keep : ∀ z, v = R.f z y → Step x z → v ∈ R.zone u m h := by
      intro z eq adj
      refine ⟨z,y,eq,hy,?_⟩
      by_contra l
      apply good.absent hp.pt _ a
      unfold Step at adj
      have cases : (x = m ∧ z = m+1) ∨ (x = m+1 ∧ z = m) := by omega
      subst v
      rcases hy with rfl|rfl <;> rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [panel,Quad.side,Link]
    rcases step with a|a
    · exact keep _ a (.inl rfl)
    · exact keep _ a (.inr rfl)
  · rcases new with (⟨l,rfl⟩|⟨l,rfl⟩)|(⟨l,rfl⟩|⟨l,rfl⟩)
    · exact ⟨_,_,rfl,.inr rfl,(R.coord l).1 ▸ hx⟩
    · exact ⟨_,_,rfl,.inl rfl,(R.coord l).1 ▸ hx⟩
    · exact ⟨_,_,rfl,.inr rfl,(R.coord l).1 ▸ hx⟩
    · exact ⟨_,_,rfl,.inl rfl,(R.coord l).1 ▸ hx⟩

def Adj (a b : D) := ∀ S : Set ℤ, S.Finite → ∃ u v z t : ℤ,
  u ∉ S ∧ Step u z ∧ Step v t ∧ u ≠ v ∧ u ≠ t ∧ z ≠ v ∧ z ≠ t ∧
  ∀ y, w.std i (R.f u y) (R.f v y) ∧ w.std i (R.f z y) (R.f t y) ∧
    g.idx (R.f u y) = a ∧ g.idx (R.f v y) = a ∧ g.idx (R.f z y) = b ∧ g.idx (R.f t y) = b

theorem between {u v z t : ℤ} (e : Step u z) (f : Step v t) (l : u ≠ v)
    (r : u ≠ t) (n : z ≠ v) (p : z ≠ t) :
    ∃ m : ℤ, u-2 ≤ m ∧ m ≤ u+1 ∧ (z ≤ m ↔ u ≤ m) ∧
      (t ≤ m ↔ v ≤ m) ∧ ¬(v ≤ m ↔ u ≤ m) := by
  unfold Step at e f
  by_cases k : u < v
  · exact ⟨max u z, by omega⟩
  · exact ⟨min u z - 1, by omega⟩
end Red
end Grid
