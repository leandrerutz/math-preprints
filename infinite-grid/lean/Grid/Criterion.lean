import Grid.Product
import Grid.Join
/-! Product criterion. Moving within a target component is free in the
component graph. A bridge requires a family of alternating squares avoiding
arbitrary finite sets. -/
namespace Grid
open Set Cardinal
variable {U V I J D : Type} {E R : Graph U}

def Across (E R : Graph U) (x y : U) :=
  ∀ S : Set U, S.Finite → ∃ a b c d,
    a ∉ S ∧ E a b ∧ E c d ∧ R a c ∧ R b d ∧ Reach E x a ∧ Reach E y c

def Joined (E R : Graph U) : Graph U := fun x y => E x y ∨ Across E R x y
def Criterion (w : World U I) (r : I) := DoubleRay (w.std r) ∧
  ∀ i, Connected (Joined (w.std i) (w.std r))

theorem Regular.components (r : Regular E) (h : Free E) : ∃ D : Type, Nonempty (Lines E D) := by
  let s : Setoid U := ⟨Reach E,fun a => self _ a,fun l => l.rev r.sym,fun a b => a.trans b⟩
  letI : Setoid U := s
  refine ⟨Quotient s,r.lines h ⟨Quotient.out,?_,?_⟩⟩
  · intro a b l
    exact a.out_eq.symm.trans ((Quotient.sound l).trans b.out_eq)
  · intro x
    exact ⟨⟦x⟧,Quotient.exact (Quotient.out_eq ⟦x⟧)⟩

namespace World
variable {w : World U I} {v : World V J} {i r : I} {j : J}
variable (l : Lines (w.std i) D) (b : Lines (v.std j) Unit) (t : Lines (w.std r) Unit)

theorem rowIndex (x : U) (h : ℤ) :
    (rows l b).idx (x,b.f () h) = l.idx x := by
  obtain ⟨d,k,rfl⟩ := l.onto x
  exact ((rows l b).index d k h).trans (l.index d k).symm

noncomputable def stripe (ne : i ≠ r) : Red (rows l b) where
  k := .inl r
  nt := fun e => ne (Sum.inl.inj e)
  na := by simp [rows]
  f := fun x y => (t.f () x,b.f () y)
  pos := fun z => t.pos z.1
  lev := by
    intro x y
    obtain ⟨d,k,e⟩ := l.onto (t.f () x)
    change (rows l b).lev (t.f () x,b.f () y) = y
    rw [e]
    exact (rows l b).height d k y
  col := fun x _ => t.coord () x
  horiz := fun x y u => (rows t b).row () x y u
  vert := fun x y u => (rows t b).col () x y u

theorem redStep {x y : U} (e : w.std r x y) : Step (t.pos x) (t.pos y) := by
  rcases (t.atPoint _ _).mp e with e|e
  · exact Or.inl (by rw [e,t.coord])
  · exact Or.inr (by rw [e,t.coord])

theorem cross {x y : U} (ne : i ≠ r) (diff : l.idx x ≠ l.idx y)
    (h : Across (w.std i) (w.std r) x y) : (stripe l b t ne).Adj (l.idx x) (l.idx y) := by
  intro S fs
  obtain ⟨a,z,c,d,out,az,cd,ac,zd,xa,yc⟩ := h _ (fs.image (t.f ()))
  have inv (u : U) : t.f () (t.pos u) = u := (t.point u).symm
  have inj := Function.LeftInverse.injective (show Function.LeftInverse (t.f ()) t.pos from inv)
  have ia := l.sameReach xa
  have ic := l.sameReach yc
  have iz := (l.same az).trans ia
  have id := (l.same cd).trans ic
  have neq {m n} (u : l.idx m = l.idx x) (v : l.idx n = l.idx y) :
      t.pos m ≠ t.pos n := fun e => diff (u.symm.trans ((congrArg _ (inj e)).trans v))
  refine ⟨t.pos a,t.pos z,t.pos c,t.pos d,fun e => out ⟨_,e,inv _⟩,
    redStep t ac,redStep t zd,fun e => (w.part.reg w.loop i).loop _ ((inj e) ▸ az),
    neq ia id,Ne.symm (neq iz ic),fun e => (w.part.reg w.loop i).loop _ ((inj e) ▸ cd),?_⟩
  intro y
  simp only [stripe,inv,rowIndex]
  exact ⟨⟨az,rfl⟩,⟨cd,rfl⟩,ia,iz,ic,id⟩

theorem horizontal (ne : i ≠ r) (h : Connected (Joined (w.std i) (w.std r))) :
    (w.product v).Cover (.inl i) := by
  let x := t.f () 0
  apply (stripe l b t ne).cover (l.idx x)
  intro d
  have hx := h x (l.f d 0)
  rw [← l.index d 0]
  apply hx.keep (P := fun y => Reach (stripe l b t ne).Adj (l.idx x) (l.idx y)) _ (self _ _)
  intro u z k p
  by_cases a : l.idx u = l.idx z
  · rwa [← a]
  rcases k with k|k
  · exact (a (l.same k).symm).elim
  · exact p.trans (edge (cross l b t ne a k))

theorem product_criterion [Finite I] [Finite J] (j : J) (c : Criterion w r)
    (f : ∀ a, DoubleRay (v.std a)) : (w.product v).Many := by
  obtain ⟨⟨T⟩,k⟩ := c
  obtain ⟨B⟩ := f j
  apply (w.product v).conclude (T.f () 0,B.f () 0)
    ((w.conn T.connected).prod (v.conn B.connected)) ((rows T B).separated ())
  rintro (a|a)
  · by_cases ne : a = r
    · subst a
      exact (rows T B).cover () (fun _ => self _ _)
    · obtain ⟨D,⟨l⟩⟩ := (w.part.reg w.loop a).components (w.free a)
      exact horizontal l B T ne (k a)
  · obtain ⟨L⟩ := f a
    exact (cols L T).cover () (fun _ => self _ _)
end World
end Grid
