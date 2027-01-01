import Grid.Cayley
import Grid.Parity

/-!
Hamilton decompositions of Cartesian products with the infinite square grid
Leandre Rutz

The main theorems are in Grid.Main. This file adds the finite-protection
statement and corollaries in the mathlib SimpleGraph convention used for
the finite product theorem.
-/
namespace Grid
open Set Cardinal
variable {U V W I J : Type} {s p q : ℕ}

theorem protected_product [Finite I] [Finite J] {w : World U I} {v : World V J}
    {r : I} (j : J) (c : Criterion w r) (f : ∀ a, DoubleRay (v.std a))
    (p : Paint (U × V) (I ⊕ J)) (ok : (w.product v).Ok p)
    (S : Set (U × V)) (fs : S.Finite) :
    #(Classes (cart w.X v.X) (fun d => Agree p d S)) = 𝔠 := by
  obtain ⟨⟨t⟩,conn⟩ := c
  obtain ⟨b⟩ := f j
  let X := w.product v
  have cover : ∀ i, X.Cover i := by
    rintro (a|a)
    · by_cases ne : a = r
      · subst a
        exact (World.rows t b).cover () (fun _ => self _ _)
      · obtain ⟨D,⟨l⟩⟩ := (w.part.reg w.loop a).components (w.free a)
        exact World.horizontal l b t ne (conn a)
    · exact (World.cols (f a).some t).cover () (fun _ => self _ _)
  let g : Scheme (U × V) (I ⊕ J) :=
    ⟨X.X,(t.f () 0,b.f () 0),(w.conn t.connected).prod (v.conn b.connected),
      X.Ok,fun _ h => h.pt,(World.rows t b).separated (),fun d a F i k => by
        obtain ⟨y,h,_,l,z⟩ := cover k d a F i
        exact ⟨y,h,l,z⟩⟩
  exact continuum_of_cover (g := g) ⟨p,ok,S,fs⟩ (fun d => Agree p d S) (fun _ e => e)

def integerPath : SimpleGraph ℤ where
  Adj := P
  symm := fun _ _ h => Step.symm h
  loopless := fun _ h => by unfold P Step at h;omega
def squareGrid := integerPath.boxProd integerPath
theorem cart_eq_box (G : SimpleGraph U) (H : SimpleGraph V) :
    cart G.Adj H.Adj = (G.boxProd H).Adj := by
  funext x y
  apply propext
  rw [SimpleGraph.boxProd_adj]
  exact or_congr Iff.rfl and_comm

/-- Theorem 1.1 for mathlib simple graphs and spanning closed walks. -/
theorem square_grid [Fintype U] [Nonempty U] {F : SimpleGraph U}
    (hs : 0 < s) (a : Bermond.HamiltonDecomposition F s) :
    Continuum (F.boxProd squareGrid).Adj (s+2) := by
  rw [← cart_eq_box,squareGrid,← cart_eq_box]
  exact infinite_grid hs (ofTours a)

/-- Theorem 1.2 in the same graph convention. -/
theorem mixed_product [Fintype U] [Nonempty U] {F : SimpleGraph U}
    {G : SimpleGraph V} {H : SimpleGraph W} (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (a : Bermond.HamiltonDecomposition F s) (b : Rays G.Adj p) (c : Rays H.Adj q) :
    Continuum ((F.boxProd G).boxProd H).Adj (s+p+q) := by
  rw [← cart_eq_box,← cart_eq_box]
  exact infinite_product hs hp hq (ofTours a) b c
end Grid
