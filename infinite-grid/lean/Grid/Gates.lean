import Grid.World
namespace Grid
open Set
namespace Plane
variable {V D I : Type} {w : World V I} {i : I} (g : Plane w i D)

/-- The data reserved for a later join between two distinct grids. -/
structure Gate (W : Set V) where
  src : D
  dst : D
  q : Quad V
  red : I
  ne : red ≠ g.j
  G : Set V
  H : Set ℤ
  fin : H.Finite
  safe : ∀ x ∈ G, g.lev x ∈ H
  touched : ∀ x, q.touches x → g.lev x ∈ H
  avoid : ∀ x ∈ W, ¬q.touches x
  left : q.a ∈ G
  right : q.b ∉ G
  loc : g.idx q.a = src ∧ g.idx q.c = dst
  endpts : ∀ x, q.touches x → g.idx x = src ∨ g.idx x = dst

variable {g} {W : Set V} {p c : Paint V I}
def Gate.Live (b : g.Gate W) (p : Paint V I) :=
  b.q.Valid p i b.red ∧ Closed (p b.red) b.G ∧
  ∀ s : Bool, ∀ z, let u := if s then b.q.a else b.q.c
                   p i (g.f (g.idx u) z (g.lev u)) (g.f (g.idx u) (z+1) (g.lev u))

theorem Gate.keep {b : g.Gate W} (h : b.Live p) (e : p i = c i)
    (t : Agree p c {x | g.lev x ∈ b.H}) : b.Live c := by
  obtain ⟨⟨ij,v,f⟩,cl,k⟩ := h
  refine ⟨⟨ij,e ▸ v,?_,?_⟩,?_,by rw [← e];exact k⟩
  · exact (t _ (b.touched _ (Or.inl rfl)) _ _).mp f.1
  · exact (t _ (b.touched _ (Or.inr (Or.inl rfl))) _ _).mp f.2
  · exact fun x hx y u => cl _ hx _ ((t x (b.safe x hx) _ _).mpr u)

variable (g)
def CanJoin (a b : D) := ∀ (p : Paint V I), w.Ok p → ∀ W : Set V, W.Finite →
  ∀ F : Set ℤ, F.Finite → ∃ (c : Paint V I) (l : g.Gate W),
    w.Ok c ∧ Reach (Move W) p c ∧ p i = c i ∧ Agree p c W ∧ Agree p c {x | g.lev x ∈ F} ∧
    Disjoint l.H F ∧ l.src = a ∧ l.dst = b ∧ l.Live c

structure Reserved (W : Set V) (E : Set (D × D)) (c : Paint V I) (B : Set (g.Gate W)) : Prop where
  fin : B.Finite
  live : ∀ b ∈ B, b.Live c
  disj : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint a.H b.H
  all : ∀ e ∈ E, ∃ b ∈ B, (b.src,b.dst) = e
  only : ∀ b ∈ B, (b.src,b.dst) ∈ E

theorem reserve (p : Paint V I) (hp : w.Ok p) (W : Set V) (fw : W.Finite)
    {E : Set (D × D)} (fe : E.Finite) (k : ∀ e ∈ E, g.CanJoin e.1 e.2) :
    ∃ c B, w.Ok c ∧ Reach (Move W) p c ∧ p i = c i ∧ Agree p c W ∧ g.Reserved W E c B := by
  revert k
  refine Set.Finite.induction_on (C := fun E => (∀ e ∈ E, g.CanJoin e.1 e.2) →
    ∃ c B, w.Ok c ∧ Reach (Move W) p c ∧ p i = c i ∧ Agree p c W ∧ g.Reserved W E c B) fe ?_ ?_
  · exact fun _ => ⟨p,∅,hp,self _ _,rfl,agreeSelf _ _,finite_empty,by simp,by simp,by simp,by simp⟩
  intro e E _ _ ih k
  obtain ⟨c,B,t,hist,u,v,l⟩ := ih (fun z hz => k z (.inr hz))
  obtain ⟨d,a,hd,next,r,s,q,hf,ha,hb,live⟩ :=
    k e (.inl rfl) c t W fw _ (l.fin.biUnion (fun b _ => b.fin))
  have sub (b) (h : b ∈ B) : b.H ⊆ ⋃ b ∈ B, b.H :=
    fun _ f => mem_biUnion h f
  have ae : (a.src,a.dst) = e := Prod.ext ha hb
  refine ⟨d,insert a B,hd,hist.trans next,u.trans r,v.trans s,l.fin.insert _,?_,?_,?_,?_⟩
  · rintro b (rfl|h)
    · exact live
    · exact Gate.keep (l.live b h) r (q.restrict (fun _ hx => sub b h hx))
  · rintro b (rfl|h) b' (rfl|h') n
    · exact (n rfl).elim
    · exact hf.mono_right (sub b' h')
    · exact hf.symm.mono_left (sub b h)
    · exact l.disj _ h _ h' n
  · rintro z (rfl|h)
    · exact ⟨_,.inl rfl,ae⟩
    obtain ⟨b,hb,rfl⟩ := l.all z h
    exact ⟨_,.inr hb,rfl⟩
  · rintro b (rfl|h)
    · exact .inl ae
    · exact .inr (l.only b h)
end Plane
end Grid
