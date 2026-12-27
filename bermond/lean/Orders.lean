import Bermond

/- Independent reading of the statement as ordinary lists of vertices.
   The final theorem in this file mentions only adjacency relations,
   finite types, numbers and lists. No notation for graph products, walks,
   edges, graph cycles or their decompositions is needed to read it. -/
set_option autoImplicit false
namespace Orders

variable {V W : Type} {r s : ℕ}

/-- An unordered adjacent pair in the list beginning at a, followed by
    the entries of the last argument. -/
def consecutive (x y a : V) : List V → Prop
  | [] => False
  | b :: rest => ((x=a ∧ y=b) ∨ (x=b ∧ y=a)) ∨ consecutive x y b rest

/-- Include the pair from the final vertex back to the initial one. -/
def onTour (a : V) (rest : List V) (x y : V) : Prop :=
  consecutive x y a (rest ++ [a])

/-- k cyclic orderings. Each has at least three entries, no repeated
    vertices, and every vertex occurs. Consecutive pairs must be edges.
    Each edge occurs in exactly one of the k orderings. -/
def partition (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ (first : Fin k → V) (rest : Fin k → List V),
    (∀ i, 3 ≤ (first i :: rest i).length ∧
      (first i :: rest i).Nodup ∧ (∀ x, x ∈ first i :: rest i) ∧
      (∀ x y, onTour (first i) (rest i) x y → A x y)) ∧
    ∀ x y, A x y → ∃! i, onTour (first i) (rest i) x y

namespace Comparison
open SimpleGraph.Walk
variable {G : SimpleGraph V} {a b : V}

theorem pairs (p : G.Walk a b) (x y : V) :
    consecutive x y a p.support.tail ↔ s(x,y) ∈ p.edges := by
  induction p with
  | nil => simp [consecutive]
  | @cons u v w h p ih =>
    rw [support_cons,List.tail_cons,edges_cons,List.mem_cons,Sym2.eq_iff]
    conv => lhs; arg 4; rw [support_eq_cons p]
    rw [consecutive, ih]

theorem record (p : G.Walk a b) :
    ∃ l : List V, p.support = l ++ [b] := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | @cons u _ _ h _ ih =>
    obtain ⟨l,e⟩ := ih
    exact ⟨u :: l, by rw [support_cons,e]; rfl⟩

theorem readTour (p : G.Walk a a) (hc : p.IsCycle) (hv : ∀ x, x ∈ p.support) :
    ∃ rest : List V, 3 ≤ (a :: rest).length ∧
        (a :: rest).Nodup ∧ (∀ x, x ∈ a :: rest) ∧
        ∀ x y, onTour a rest x y ↔ s(x,y) ∈ p.edges := by
  have shape : ∃ rest, p.support = a :: (rest ++ [a]) := by
    cases p with
    | nil => exact False.elim (IsCycle.not_of_nil hc)
    | cons h q =>
      obtain ⟨l,e⟩ := record q
      exact ⟨l, by rw [support_cons,e]⟩
  obtain ⟨l,e⟩ := shape
  refine ⟨l,?_,?_,?_,?_⟩
  · have eq := length_support p
    have := hc.three_le_length
    rw [e,List.length_cons,List.length_append,List.length_singleton] at eq
    rw [List.length_cons]; omega
  · have distinct := hc.support_nodup
    rw [e,List.tail_cons] at distinct
    exact List.nodup_append_comm.mp distinct
  · intro x
    have h := hv x
    simp only [e,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at h
    exact List.mem_cons.mpr (h.elim Or.inl (fun u => u.elim Or.inr Or.inl))
  · intro x y
    have h := pairs p x y
    rw [e,List.tail_cons] at h
    exact h

theorem build (G : SimpleGraph V) (a b : V) (l : List V)
    (legal : ∀ x y, consecutive x y a (l ++ [b]) → G.Adj x y) :
    ∃ p : G.Walk a b, p.support = a :: (l ++ [b]) := by
  induction l generalizing a with
  | nil =>
    have step := legal a b (.inl (.inl ⟨rfl,rfl⟩))
    exact ⟨.cons step .nil, rfl⟩
  | cons c t ih =>
    have step := legal a c (.inl (.inl ⟨rfl,rfl⟩))
    obtain ⟨q,e⟩ := ih c (fun x y m => legal x y (.inr m))
    exact ⟨.cons step q,by rw [support_cons,e]; rfl⟩

theorem cycle (p : G.Walk a a) (minimum : 3 ≤ p.length)
    (distinct : p.support.tail.Nodup) : p.IsCycle := by
  cases p with
  | nil => simp at minimum
  | @cons _ b _ link q =>
    rw [support_cons,List.tail_cons] at distinct
    refine (cons_isCycle_iff q link).mpr ⟨(isPath_def q).mpr distinct, ?_⟩
    cases q with
    | nil => simp at minimum
    | @cons _ c _ next t =>
      rw [support_cons,List.nodup_cons] at distinct
      have off : c ≠ a := by
        cases t with
        | nil => simp at minimum
        | cons h t =>
          rw [support_cons,List.nodup_cons] at distinct
          intro eq
          exact distinct.2.1 (eq.symm ▸ t.end_mem_support)
      rw [edges_cons,List.mem_cons,Sym2.eq_iff]
      rintro ((⟨bad,_⟩|⟨bad,_⟩)|mem)
      · exact link.ne bad
      · exact off bad.symm
      · exact distinct.1 (t.snd_mem_support_of_mem_edges mem)

theorem writeTour (G : SimpleGraph V) (a : V) (l : List V)
    (minimum : 3 ≤ (a :: l).length) (once : (a :: l).Nodup)
    (all : ∀ x, x ∈ a :: l) (legal : ∀ x y, onTour a l x y → G.Adj x y) :
    ∃ p : G.Walk a a, p.IsCycle ∧ (∀ x, x ∈ p.support) ∧
        ∀ x y, onTour a l x y ↔ s(x,y) ∈ p.edges := by
  obtain ⟨p,e⟩ := build G a a l legal
  refine ⟨p,cycle p ?_ ?_,?_,?_⟩
  · have eq := length_support p
    rw [e,List.length_cons,List.length_append,List.length_singleton] at eq
    rw [List.length_cons] at minimum
    omega
  · rw [e,List.tail_cons]
    exact List.nodup_append_comm.mpr once
  · intro x
    rw [e,List.mem_cons,List.mem_append]
    exact (List.mem_cons.mp (all x)).imp_right Or.inl
  · intro x y
    have h := pairs p x y
    rw [e,List.tail_cons] at h
    exact h

theorem equivalent : partition G.Adj r ↔ Bermond.HamiltonDecomposition G r := by
  constructor
  · rintro ⟨first,rest,good,one⟩
    have parts := fun i => writeTour G (first i) (rest i) (good i).1
      (good i).2.1 (good i).2.2.1 (good i).2.2.2
    choose tour cy span eq using parts
    refine ⟨first,tour,fun i => ⟨cy i, span i⟩,?_⟩
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      obtain ⟨i,u,v⟩ := one x y ((G.mem_edgeSet).mp h)
      exact ⟨i,(eq i x y).mp u, fun j e' => v j ((eq j x y).mpr e')⟩
  · rintro ⟨first,tour,good,one⟩
    have parts := fun i => readTour (tour i) (good i).1 (good i).2
    choose rest minimum once span eq using parts
    refine ⟨first,rest,fun i => ⟨minimum i,once i,span i,?_⟩,?_⟩
    · intro x y h
      exact (tour i).adj_of_mem_edges ((eq i x y).mp h)
    · intro x y h
      obtain ⟨i,u,v⟩ := one s(x,y) (G.mem_edgeSet.mpr h)
      exact ⟨i,(eq i x y).mpr u, fun j m => v j ((eq j x y).mp m)⟩

end Comparison

/-- The full Cartesian-product assertion, stated using only adjacency
    relations and cyclic lists. Symmetry and irreflexivity specify the
    two simple undirected graphs. -/
theorem product [Fintype V] [Fintype W]
    {A : V → V → Prop} {B : W → W → Prop}
    (sa : Symmetric A) (ia : Irreflexive A)
    (sb : Symmetric B) (ib : Irreflexive B)
    (hr : 0 < r) (hs : 0 < s) (g : partition A r) (h : partition B s) :
    partition (fun p q : V × W =>
       (A p.1 q.1 ∧ p.2 = q.2) ∨ (B p.2 q.2 ∧ p.1 = q.1)) (r + s) := by
  let G : SimpleGraph V := ⟨A,sa,ia⟩
  let H : SimpleGraph W := ⟨B,sb,ib⟩
  exact (Comparison.equivalent (G := SimpleGraph.boxProd G H)).mpr
    (Bermond.hamiltonDecomposition_boxProd hr hs
       ((Comparison.equivalent (G := G)).mp g) ((Comparison.equivalent (G := H)).mp h))

end Orders

#check Orders.product
#print axioms Orders.Comparison.equivalent
#print axioms Orders.product

