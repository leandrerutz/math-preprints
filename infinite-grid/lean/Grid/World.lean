import Grid.Network
import Grid.Counting
/-! An admissible colouring is a finite perturbation of a standard partition. -/
namespace Grid
open Set Cardinal
variable {V D I : Type}

def Local (p c : Paint V I) := ∃ S : Set V, S.Finite ∧ Agree p c Sᶜ
theorem Local.refl (p : Paint V I) : Local p p := ⟨_,finite_empty,agreeSelf _ _⟩
theorem Local.trans {p c d : Paint V I} (a : Local p c) (b : Local c d) : Local p d := by
  obtain ⟨S,hS,t⟩ := a
  obtain ⟨T,hT,u⟩ := b
  exact ⟨_,hS.union hT,(t.restrict (S := (S ∪ T)ᶜ) (fun _ h k => h (.inl k))).trans
    (u.restrict (fun _ h k => h (.inr k)))⟩

structure World (V I : Type) where
  X : Graph V
  loop : ∀ x, ¬X x x
  std : Paint V I
  part : Partition X std
  free : ∀ i, Free (std i)

namespace World
variable (w : World V I)
structure Ok (p : Paint V I) : Prop where
  pt : Partition w.X p
  free : ∀ i, Free (p i)
  edit : Local w.std p

theorem ok : w.Ok w.std := ⟨w.part,w.free,Local.refl _⟩
def Cover (i : I) := ∀ p, w.Ok p → ∀ S : Set V, S.Finite →
    ∃ d, w.Ok d ∧ Reach (Move S) p d ∧ Agree p d S ∧ ∀ x ∈ S, ∀ y ∈ S, Reach (d i) x y
def Many := #(Classes w.X (fun _ : Paint V I => True)) = 𝔠

theorem conclude [Finite I] (x : V) (cx : Connected w.X)
    (sep : ∀ p, w.Ok p → ∃ i u v, ¬ Reach (p i) u v) (cv : ∀ i, w.Cover i) :
    w.Many := by
  let g : Scheme V I := ⟨w.X,x,cx,w.Ok,fun _ h => h.pt,sep,fun p a S f i => by
    obtain ⟨d,h,_,l,r⟩ := cv i p a S f
    exact ⟨d,h,l,r⟩⟩
  let p : Node g := ⟨w.std,w.ok,∅,finite_empty⟩
  exact continuum_of_cover p (fun _ => True) (fun _ _ => trivial)

variable {w} {p : Paint V I}

theorem Ok.swap (h : w.Ok p) {q : Quad V} {i j : I} (v : q.Valid p i j)
    (a : ¬ Reach (p i) q.a q.c) (b : ¬ Reach (p j) q.a q.b) :
    w.Ok (q.swap p i j) := by
  refine ⟨v.partition h.pt w.loop,?_,h.edit.trans ?_⟩
  · intro l
    by_cases k : l = i
    · subst l
      exact (v.cut h.pt).free (h.pt.reg w.loop _) a (h.free _)
    by_cases u : l = j
    · subst l
      rw [← Quad.rot_swap]
      exact (v.rot.cut h.pt).free (h.pt.reg w.loop _) b (h.free _)
    rw [Quad.other _ _ k u]
    exact h.free _
  · refine ⟨{x | q.touches x},(((finite_singleton q.d).insert q.c).insert q.b).insert q.a,?_⟩
    exact fun x hx l y => (Quad.off (show ¬ q.touches x from hx) _ _ _ _ _).symm
end World

structure Plane (w : World V I) (i : I) (D : Type) where
  j : I
  ne : i ≠ j
  f : D → ℤ → ℤ → V
  inj : ∀ {d x y e z t}, f d x y = f e z t → d = e ∧ x = z ∧ y = t
  onto : ∀ v, ∃ d x y, v = f d x y
  row : ∀ d x y u, w.std i (f d x y) u ↔ u = f d (x-1) y ∨ u = f d (x+1) y
  col : ∀ d x y u, w.std j (f d x y) u ↔ u = f d x (y-1) ∨ u = f d x (y+1)

namespace Plane
variable {w : World V I} {i : I} (g : Plane w i D)
noncomputable def lev (v : V) := (g.onto v).choose_spec.choose_spec.choose
noncomputable def idx (v : V) := (g.onto v).choose
noncomputable def pos (v : V) := (g.onto v).choose_spec.choose
theorem point (v : V) : v = g.f (g.idx v) (g.pos v) (g.lev v) :=
  (g.onto v).choose_spec.choose_spec.choose_spec
@[simp] theorem height (d : D) (x y : ℤ) : g.lev (g.f d x y) = y :=
  (g.inj (g.point _)).2.2.symm
@[simp] theorem index (d : D) (x y : ℤ) : g.idx (g.f d x y) = d :=
  (g.inj (g.point _)).1.symm
@[simp] theorem coord (d : D) (x y : ℤ) : g.pos (g.f d x y) = x :=
  (g.inj (g.point _)).2.1.symm

theorem separated (d : D) (p : Paint V I) (h : w.Ok p) :
    ∃ j u v, ¬ Reach (p j) u v := by
  obtain ⟨S,fs,e⟩ := h.edit
  obtain ⟨x,hx⟩ := (fs.image g.pos).exists_not_mem
  refine ⟨g.j,g.f d x 0,g.f d (x+1) 0,?_⟩
  intro r
  have t := r.keep (P := fun v => ∃ y, v = g.f d x y) (by
    rintro _ u a ⟨y,rfl⟩
    have out : g.f d x y ∉ S := fun k => hx ⟨_,k,g.coord _ _ _⟩
    rcases (g.col _ _ _ _).mp ((e _ out _ _).mpr a) with k|k <;> exact ⟨_,k⟩) ⟨0,rfl⟩
  obtain ⟨_,w⟩ := t
  have := (g.inj w).2.1
  omega
end Plane
end Grid
