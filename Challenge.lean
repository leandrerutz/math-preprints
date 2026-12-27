module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Fintype.Prod

/-!
# Bermond's conjecture on Hamilton decompositions of Cartesian products

Theorem 1.1 of Leandre Rutz's preprint (DOI 10.5281/zenodo.25690318) treats
finite simple undirected graphs. A Hamilton cycle visits every vertex exactly
once before returning to its start. Each edge must lie on exactly one cycle.

The single proof placeholder in this file marks the statement that Comparator
will check against the proof in Solution.lean. Both modules give the entire
definition of a Hamilton decomposition.
-/

@[expose] public section

set_option autoImplicit false

namespace Bermond

/-- An edge partition into `r` Hamilton cycles. Each indexed closed walk is a
cycle whose support contains every vertex. The last condition counts unordered
edges by the unique cycle index containing each edge. -/
def HamiltonDecomposition {V : Type} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ (start : Fin r → V) (tour : ∀ i, G.Walk (start i) (start i)),
    (∀ i, (tour i).IsCycle ∧ ∀ x : V, x ∈ (tour i).support) ∧
    ∀ e ∈ G.edgeSet, ∃! i, e ∈ (tour i).edges

variable {V W : Type} [Fintype V] [Fintype W] {r s : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W}

/-- If two finite simple undirected graphs have Hamilton decompositions of
positive ranks `r` and `s`, their Cartesian product has one of rank `r + s`.
An edge of `G □ H` fixes one coordinate and traverses an edge in the other. -/
theorem hamiltonDecomposition_boxProd
    (pr : 1 ≤ r) (ps : 1 ≤ s)
    (g : HamiltonDecomposition G r) (h : HamiltonDecomposition H s) :
    HamiltonDecomposition (G □ H) (r+s) := by
  sorry

end Bermond
