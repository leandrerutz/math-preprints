import Bermond

/- A second formulation, independent of all of the proof's
   auxiliary structures. Coverage and disjointness are separate.
   The final theorem is restated with the product fully qualified. -/
set_option autoImplicit false

namespace Review
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r s : ℕ}

def Partition (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ (root : Fin r → V) (walk : ∀ i, G.Walk (root i) (root i)),
    (∀ i, SimpleGraph.Walk.IsCycle (walk i)) ∧
    (∀ (i : Fin r) (v : V), v ∈ (walk i).support) ∧
    (∀ e ∈ G.edgeSet, ∃ i, e ∈ (walk i).edges) ∧
    (∀ i j e, e ∈ (walk i).edges → e ∈ (walk j).edges → i = j)

theorem specification : Partition G r ↔ Bermond.HamiltonDecomposition G r := by
  constructor
  · rintro ⟨root,w,cycle,span,cover,disjoint⟩
    refine ⟨root,w,fun i => ⟨cycle i,span i⟩,?_⟩
    intro e he
    obtain ⟨i,m⟩ := cover e he
    exact ⟨i,m,fun j n => disjoint j i e n m⟩
  · rintro ⟨root,w,good,one⟩
    refine ⟨root,w,fun i => (good i).1,fun i => (good i).2,
      fun e he => (one e he).exists,?_⟩
    intro i j e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro u v
      have hy := (w i).adj_of_mem_edges u
      exact (one _ ((G.mem_edgeSet).mpr hy)).unique u v

theorem product_partition [Fintype V] [Fintype W]
    (hr : 0 < r) (hs : 0 < s) (g : Partition G r) (h : Partition H s) :
    Partition (SimpleGraph.boxProd G H) (r+s) :=
  specification.mpr (Bermond.hamiltonDecomposition_boxProd hr hs
    (specification.mp g) (specification.mp h))

end Review

#print Bermond.HamiltonDecomposition
#print SimpleGraph.boxProd
#check Bermond.hamiltonDecomposition_boxProd
#print axioms Bermond.hamiltonDecomposition_boxProd
#check Review.product_partition
#print axioms Review.product_partition

