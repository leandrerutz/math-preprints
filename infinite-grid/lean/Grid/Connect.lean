import Grid.Mixed
/-! Squares on odd gaps for the forest colour and along the main path for
each additional double ray of the first infinite factor. -/
namespace Grid
open Set
variable {U V I J : Type} {X : Graph U} {p : Paint U I} {r : I}

theorem Reach.joined {E R : Graph V} {x y : V} (h : Reach E x y) : Reach (Joined E R) x y := by
  obtain ⟨_,e⟩ := h
  exact ⟨_,e.sub (fun _ _ h => Or.inl h)⟩

theorem Connected.joined {E R : Graph V} (h : Connected E) : Connected (Joined E R) :=
  fun x y => (h x y).joined

namespace Cuts
variable (s : Cuts p r) {g : World V J} {j : J} (l : Lines (g.std j) Unit)

theorem oddSquare [Finite U] (x z : U) (t : V) (u : s.terminal x) (v : s.terminal z)
    (e : s.trail r x z) : Across (s.B l) (s.A l r) (x,t) (z,t) := by
  intro S fs
  obtain ⟨b,hb⟩ := (fs.image (fun a => l.pos a.2)).bddAbove
  let n : ℤ := 2 * max 0 b + 1
  have far : b < n := by dsimp [n];omega
  have odd : n % 2 ≠ 0 := by dsimp [n];omega
  refine ⟨(x,l.f () n),(x,l.f () (n+1)),(z,l.f () n),(z,l.f () (n+1)),
    fun h => far.not_le (hb ⟨_,h,l.coord _ _⟩),?_,?_,Or.inl ⟨e,rfl⟩,Or.inl ⟨e,rfl⟩,
    s.liftB _ _ _ _,s.liftB _ _ _ _⟩
  · exact Zig.above _ _ _ (by simpa [alt,odd])
  · exact Zig.above _ _ _ (by simpa [alt,odd])

theorem forestJoined [Finite U] (pt : Partition X p) :
    Connected (Joined (s.B l) (s.A l r)) := by
  let E := Joined (s.B l) (s.A l r)
  have both (t : V) (x : U) : Reach E (s.b r,t) (x,t) ∧ Reach E (x,t) (s.b r,t) := by
    have path := s.terminals (fun z => Reach E (s.b r,t) (z,t) ∧ Reach E (z,t) (s.b r,t))
      ⟨self _ _,self _ _⟩ (by
        intro a b u v e w
        exact ⟨w.1.trans (Grid.edge (Or.inr (s.oddSquare l _ _ _ u v e))),
          (Grid.edge (show E (b,t) (a,t) from
            Or.inr (s.oddSquare l _ _ _ v u (s.symA _ pt e)))).trans w.2⟩)
    obtain ⟨z,u,h⟩ := (s.ends x).1
    have k : Reach (s.B l) (x,t) (z,t) := Zig.row l t h
    exact ⟨(path z u).1.trans (k.rev (Zig.sym _ s.forestSym)).joined,
      k.joined.trans (path z u).2⟩
  rintro ⟨x,y⟩ ⟨z,t⟩
  exact ((s.liftB l x y t).joined.trans (both t x).2).trans (both t z).1

theorem parallelJoined [Finite U] (q : FinitePart X p) {a : J} (m : Lines (g.std a) Unit) :
    Connected (Joined (second U (g.std a)) (s.A l r)) := by
  let H := second U (g.std a)
  let E := Joined H (s.A l r)
  have vert (x : U) (y t : V) : Reach H (x,y) (x,t) := by
    obtain ⟨n,k⟩ := m.connected y t
    exact ⟨n,k.map (fun v => (x,v)) (fun _ _ e => ⟨rfl,e⟩)⟩
  have route : Connected (s.trail r) := pathConnected (q.pt.reg q.loop _) (q.conn r) (s.edge r)
  rintro ⟨x,y⟩ ⟨z,t⟩
  apply (route x z).keep (P := fun u => Reach E (x,y) (u,t)) _ (vert x y t).joined
  intro u v e w
  apply w.trans
  apply Grid.edge
  apply Or.inr
  intro S fs
  obtain ⟨n,h⟩ := (fs.image (fun a => m.pos a.2)).exists_not_mem
  have f := (m.adj () n _).mpr (Or.inr rfl)
  exact ⟨(u,m.f () n),(u,m.f () (n+1)),(v,m.f () n),(v,m.f () (n+1)),
    fun k => h ⟨_,k,m.coord _ _⟩,⟨rfl,f⟩,⟨rfl,f⟩,Or.inl ⟨e,rfl⟩,Or.inl ⟨e,rfl⟩,
    vert _ _ _,vert _ _ _⟩

/-- Lemma 3.2. The colour indexed by the main finite cycle is the red double ray. -/
theorem criterion [Finite U] [Nonempty U] (q : FinitePart X p) (h : ∀ a, DoubleRay (g.std a)) :
    Criterion (s.mixed l q) (.inl (some r)) := by
  haveI := inf l
  let z := s.mixed l q
  refine ⟨connected_ray (z.part.reg z.loop _) (s.connA l r q.pt q.loop (q.conn _)),?_⟩
  rintro ((_|i)|a)
  · exact s.forestJoined l q.pt
  · exact (s.connA l i q.pt q.loop (q.conn _)).joined
  · obtain ⟨m⟩ := h a.val
    exact s.parallelJoined l q m
end Cuts
end Grid
