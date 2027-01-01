import Grid.Window

/-! Local coordinate hypotheses after the preliminary red switches. -/
namespace Grid
open Set
variable {V D I L : Type}

def Region (f : D → ℤ → ℤ → V) (P : ℤ → ℤ → Prop) : Set V :=
  {u | ∃ d x y, u = f d x y ∧ P x y}

structure Layout (V D I L : Type) where
  w : Strip D
  X : Graph V
  loop : ∀ x, ¬X x x
  p : Paint V I
  part : Partition X p
  free : ∀ i, Free (p i)
  W : Set V
  i : I
  j : I
  ne : i ≠ j
  f : D → ℤ → ℤ → V
  inj : ∀ {d x y e z t}, f d x y = f e z t → d = e ∧ x = z ∧ y = t
  small : W ⊆ Region f w.Small
  std : ∀ d x y u, (¬ w.Small x y ∨ u ∉ Region f w.Small) →
    (p i (f d x y) u ↔ u = f d (x-1) y ∨ u = f d (x+1) y)
  aux : ∀ d x y u, (x < -w.M ∨ w.M < x) →
    (p j (f d x y) u ↔ u = f d x (y-1) ∨ u = f d x (y+1))
  Q : L → Quad V
  red : L → I
  diff : ∀ a, red a ≠ j
  valid : ∀ a, (Q a).Valid p i (red a)
  avoid : ∀ a x, x ∈ W → ¬(Q a).touches x
  separate : ∀ a b, a ≠ b → ∀ x, (Q a).touches x → ¬(Q b).touches x
  reserved : ∀ a x, (Q a).touches x → x ∈ Region f w.Small
  guard : L → Set V
  cl : ∀ a, Closed (p (red a)) (guard a)
  left : ∀ a, (Q a).a ∈ guard a
  right : ∀ a, (Q a).b ∉ guard a
  fresh : ∀ a b, a ≠ b → red a = red b → ∀ x ∈ guard a, ¬(Q b).touches x
  src : L → D
  dst : L → D
  tree : ∀ P : D → Prop, P w.root → (∀ a, P (src a) ↔ P (dst a)) → ∀ d, P d
  clean : ∀ a, ∀ b : Bool, ∃ x y, w.Small x y ∧
    (if b then (Q a).a else (Q a).c) = f (if b then src a else dst a) x y ∧
    ∀ z, p i (f (if b then src a else dst a) z y) (f (if b then src a else dst a) (z+1) y)

namespace Layout
variable (g : Layout V D I L)
def tile (a : g.w.Job) : Quad V :=
  ⟨g.f a.d a.x a.y, g.f a.d a.z a.y, g.f a.d a.x (a.y+1), g.f a.d a.z (a.y+1)⟩

theorem mem {d x y} {P : ℤ → ℤ → Prop} : g.f d x y ∈ Region g.f P ↔ P x y := by
  constructor
  · rintro ⟨e,z,t,h,s⟩
    obtain ⟨rfl,rfl,rfl⟩ := g.inj h
    exact s
  · exact fun h => ⟨_,_,_,rfl,h⟩

theorem col {a : g.w.Job} {u} (h : (g.tile a).touches u) :
    ∃ x y, (x = a.x ∨ x = a.z) ∧ u = g.f a.d x y := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨_,_,.inl rfl,rfl⟩
  · exact ⟨_,_,.inr rfl,rfl⟩
  · exact ⟨_,_,.inl rfl,rfl⟩
  · exact ⟨_,_,.inr rfl,rfl⟩

theorem far {a : g.w.Job} {u} (h : (g.tile a).touches u) :
    u ∉ Region g.f g.w.Small := by
  obtain ⟨x,y,hx,rfl⟩ := g.col h
  have t := a.outside
  rw [g.mem]
  unfold Strip.Small
  omega

theorem disjoint {a b : g.w.Job} (n : a ≠ b) (u : V) (h : (g.tile a).touches u)
    (k : (g.tile b).touches u) : False := by
  obtain ⟨x,y,hx,rfl⟩ := g.col h
  obtain ⟨z,t,hz,e⟩ := g.col k
  obtain ⟨w,rfl,_⟩ := g.inj e
  exact n (a.disjoint w _ hx hz)

theorem good (a : g.w.Job) : (g.tile a).Valid g.p g.i g.j := by
  have e : a.z = a.x-1 ∨ a.z = a.x+1 := by
    simp only [Strip.Job.x,Strip.Job.z,Strip.dir]
    split <;> omega
  have r (y : ℤ) : g.p g.i (g.f a.d a.x y) (g.f a.d a.z y) := by
    have := a.outside
    apply (g.std _ _ _ _ (.inl (by unfold Strip.Small; omega))).mpr
    exact e.imp (fun h => by rw [h]) (fun h => by rw [h])
  exact ⟨g.ne,⟨r _,r _⟩,(g.aux _ _ _ _ a.outside.1).mpr (.inr rfl),
    (g.aux _ _ _ _ a.outside.2).mpr (.inr rfl)⟩

def sameCol (a : g.w.Job) := {u | ∃ y, u = g.f a.d a.x y}
theorem safe (a : g.w.Job) : Closed (g.p g.j) (g.sameCol a) := by
  rintro _ ⟨y,rfl⟩ z e
  rcases (g.aux _ _ _ _ a.outside.1).mp e with h|h <;> exact ⟨_,h⟩

def batch : Batch V I (g.w.Job ⊕ L) where
  X := g.X
  loop := g.loop
  p := g.p
  part := g.part
  i := g.i
  free := fun i _ => g.free i
  W := g.W
  q := Sum.elim g.tile g.Q
  j := Sum.elim (fun _ => g.j) g.red
  valid := by rintro (a|a); exact g.good a; exact g.valid a
  avoid := by
    rintro (a|a) x hx
    · exact fun e => g.far e (g.small hx)
    · exact g.avoid a x hx
  apart := by
    rintro (a|a) (b|b) n x h k
    · exact g.disjoint (fun e => n (congrArg Sum.inl e)) x h k
    · exact g.far h (g.reserved _ _ k)
    · exact g.far k (g.reserved _ _ h)
    · exact g.separate _ _ (fun e => n (congrArg Sum.inr e)) _ h k
  guard := Sum.elim g.sameCol g.guard
  cl := by rintro (a|a); exact g.safe a; exact g.cl a
  left := by rintro (a|a); exact ⟨_,rfl⟩; exact g.left a
  right := by
    rintro (a|a)
    · rintro ⟨y,e⟩
      have t : a.z = a.x := (g.inj e).2.1
      simp only [Strip.Job.x,Strip.Job.z,Strip.dir] at t
      split at t <;> omega
    · exact g.right a
  fresh := by
    rintro (a|a) (b|b) ne eq
    · rintro _ ⟨y,rfl⟩ k
      obtain ⟨z,t,hz,e⟩ := g.col k
      obtain ⟨d,x,_⟩ := g.inj e
      exact ne (congrArg Sum.inl (a.disjoint d _ (.inl rfl) (x.symm ▸ hz)))
    · exact (g.diff b eq.symm).elim
    · exact (g.diff a eq).elim
    · exact g.fresh _ _ (fun e => ne (congrArg Sum.inr e)) eq

end Layout
end Grid
