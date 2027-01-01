import Grid.Lines
namespace Grid
open Set
variable {V D : Type} {E : Graph V}

structure Axes (E : Graph V) (D : Type) where
  base : D → V
  disj : ∀ a b, Reach E (base a) (base b) → a = b
  spans : ∀ v, ∃ d, Reach E (base d) v

theorem Regular.lines (r : Regular E) (free : Free E) (a : Axes E D) :
    Nonempty (Lines E D) := by
  choose f root t using fun d => r.seq (a.base d)
  have link (d : D) (x : ℤ) : Reach E (a.base d) (f d x) := by
    rw [← root]
    exact seq_reach _ (fun n => (t d n).2) 0 x
  refine ⟨f,?_,?_,fun d n => (t d n).2⟩
  · intro d x e y h
    have ne := a.disj d e ((link d x).trans ((h.symm ▸ link e y : Reach E _ (f d x)).rev r.sym))
    subst e
    exact ⟨rfl,seq_inj r free (t d) h⟩
  · intro v
    obtain ⟨d,h⟩ := a.spans v
    refine ⟨d,h.keep (P := fun z => ∃ x, z = f d x) ?_ ⟨0,(root d).symm⟩⟩
    rintro z u k ⟨n,rfl⟩
    rcases ((t d n).2 _).mp k with e|e <;> exact ⟨_,e⟩

theorem connected_free [Infinite V] (h : Connected E) : Free E := by
  intro S fs cl x hx
  obtain ⟨y,hy⟩ := fs.exists_not_mem
  exact hy (cl.keep hx (h x y))
theorem connected_ray [Infinite V] (r : Regular E) (h : Connected E) : DoubleRay E := by
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  exact r.lines (connected_free h) ⟨fun _ => x,fun _ _ _ => rfl,fun _ => ⟨(),h _ _⟩⟩

namespace Lines
variable (l : Lines E D)
noncomputable def idx (x : V) := (l.onto x).choose
noncomputable def pos (x : V) := (l.onto x).choose_spec.choose
theorem point (x : V) : x = l.f (l.idx x) (l.pos x) := (l.onto x).choose_spec.choose_spec
@[simp] theorem index (d : D) (x) : l.idx (l.f d x) = d := (l.inj (l.point _)).1.symm
@[simp] theorem coord (d : D) (x) : l.pos (l.f d x) = x := (l.inj (l.point _)).2.symm
theorem atPoint (x y : V) :
    E x y ↔ y = l.f (l.idx x) (l.pos x - 1) ∨ y = l.f (l.idx x) (l.pos x + 1) := by
  exact (iff_of_eq (congrArg (fun z => E z y) (l.point x))).trans (l.adj _ _ _)
theorem same {x y : V} (h : E x y) : l.idx y = l.idx x := by
  rcases (l.atPoint x y).mp h with rfl|rfl <;> simp
theorem sameReach {x y : V} (h : Reach E x y) : l.idx y = l.idx x :=
  h.keep (P := fun z => l.idx z = l.idx x) (fun _ _ e k => (l.same e).trans k) rfl

theorem regular : Regular E := by
  constructor
  · intro x y h
    obtain ⟨d,z,rfl⟩ := l.onto x
    rcases (l.adj _ _ _).mp h with rfl|rfl <;> simp [l.adj]
  · intro x h
    obtain ⟨d,z,rfl⟩ := l.onto x
    rcases (l.adj _ _ _).mp h with e|e <;> have := (l.inj e).2 <;> omega
  · intro x
    obtain ⟨d,z,rfl⟩ := l.onto x
    exact ⟨_,_,fun e => by have := (l.inj e).2;omega,l.adj d z⟩

theorem free : Free E := by
  intro S fs cl v hv
  obtain ⟨d,x,rfl⟩ := l.onto v
  obtain ⟨y,hy⟩ := (fs.image l.pos).exists_not_mem
  exact hy ⟨_,cl.keep hv (seq_reach (l.f d) (l.adj d) x y),l.coord _ _⟩

theorem connected (l : Lines E Unit) : Connected E := by
  intro u v
  obtain ⟨_,x,rfl⟩ := l.onto u
  obtain ⟨_,y,rfl⟩ := l.onto v
  exact seq_reach (l.f ()) (l.adj ()) x y
end Lines
end Grid
