import Grid.FiniteProduct
import Grid.Consequences
/-! Equivalence with the mathlib walk formulation of the finite theorem. -/
namespace Grid
open SimpleGraph.Walk
variable {U V : Type} {G : SimpleGraph U} {s : ℕ}

def used {a b : U} (p : G.Walk a b) : Graph U := fun x y => s(x,y) ∈ p.edges
theorem usedSym {a b : U} (p : G.Walk a b) : Symmetric (used p) :=
  fun _ _ h => by unfold used at *; rw [Sym2.eq_swap]; exact h

theorem usedConnected {a b : U} (p : G.Walk a b) (x : U) (h : x ∈ p.support) :
    Reach (used p) a x := by
  induction p with
  | nil => simp at h;subst x;exact self _ _
  | @cons a b c e p ih =>
    rw [support_cons,List.mem_cons] at h
    rcases h with rfl|h
    · exact self _ _
    · obtain ⟨n,k⟩ := ih h
      exact (edge (show used (.cons e p) a b from by simp [used])).trans
        ⟨_,k.sub (fun x y t => by simpa [used] using (Or.inr t :
          s(x,y) = s(a,b) ∨ s(x,y) ∈ p.edges))⟩

open Bermond in
theorem usedTwo [Fintype U] {a : U} (p : G.Walk a a) (cy : p.IsCycle)
    (all : ∀ x, x ∈ p.support) (x : U) : Two (used p) x := by
  classical
  obtain ⟨ham,big⟩ := Bridge.fromCycle p cy all
  obtain ⟨d,P,h,t,_⟩ := ham.expose big x
  have v := congrArg (visits x) t
  simp at v
  have n : visits x P = 0 := by omega
  have expr (y) : uses x y (Bridge.record p) =
      (if d true = y then 1 else 0) + (if d false = y then 1 else 0) := by
    have e := congrArg (uses x y) t
    simp only [map_add,sky_uses,zero_add,uses_links,use_pt,add_zero,h.avoids n] at e
    have nd (b : Bool) : d b ≠ x := by
      intro q
      cases b
      · have := h.last; rw [q,n] at this;omega
      · have := h.first;rw [q,n] at this;omega
    simpa [use_bond,nd] using e
  have ne : d true ≠ d false := by
    intro w
    have l := Bridge.edgewise p cy.isCircuit.isTrail x (d false)
    rw [expr,w] at l
    simp at l
  refine ⟨d true,d false,ne,?_⟩
  intro y
  unfold used
  rw [← Bridge.edge,expr]
  by_cases a : d true = y <;> by_cases b : d false = y <;>
    simp [a,b,eq_comm (a := y)]

theorem ofTours [Fintype U] (h : Bermond.HamiltonDecomposition G s) :
    Cycles G.Adj s := by
  obtain ⟨start,tour,k,t⟩ := h
  refine ⟨fun i => used (tour i),G.loopless,
    ⟨fun _ => usedSym _,fun i => usedTwo _ (k i).1 (k i).2,?_,?_⟩,?_⟩
  · intro x y
    exact ⟨fun e => (t _ (G.mem_edgeSet.mpr e)).exists,
      fun ⟨i,u⟩ => (tour i).adj_of_mem_edges u⟩
  · intro i j x y e f
    exact (t _ (G.mem_edgeSet.mpr ((tour i).adj_of_mem_edges e))).unique e f
  · intro i x y
    exact ((usedConnected _ x ((k i).2 x)).rev (usedSym _)).trans
      (usedConnected _ y ((k i).2 y))

theorem sameTwo {E F : Graph U} (le : ∀ x y, E x y → F x y)
    (he : ∀ x, Two E x) (hf : ∀ x, Two F x) : E = F := by
  funext x y
  obtain ⟨a,b,n,k⟩ := he x
  have p := (hf x).neighbors (le _ _ ((k a).mpr (.inl rfl))) (le _ _ ((k b).mpr (.inr rfl))) n
  exact propext ((k y).trans (p y).symm)

theorem orderWalk {E : Graph U} (c : Cyclic E) (r : Regular E)
    (sub : ∀ x y, E x y → G.Adj x y) (i : ℕ) (h : i < c.n) :
    ∃ p : G.Walk (c.v i) (c.v 0), p.IsPath ∧ (∀ x, x ∈ p.support ↔ c.pos x ≤ i) ∧
      ∀ x y, used p x y → E x y ∧ (c.pos x + 1 = c.pos y ∨ c.pos y + 1 = c.pos x) := by
  induction i with
  | zero =>
    refine ⟨.nil,by simp,?_,by simp [used]⟩
    intro x
    simp only [support_nil,List.mem_singleton,Nat.le_zero]
    exact ⟨fun e => e.symm ▸ c.atIdx 0 h,fun e => (c.atPos x).symm.trans (congrArg _ e)⟩
  | succ i ih =>
    obtain ⟨p,hp,k,d⟩ := ih (by omega)
    have e := r.sym (c.adj _ h)
    have w := sub _ _ e
    have a := c.atIdx _ h
    have b := c.atIdx i (by omega)
    refine ⟨.cons w p,(cons_isPath_iff _ _).mpr ⟨hp,by rw [k,a];omega⟩,?_,?_⟩
    · intro x
      rw [support_cons,List.mem_cons,k]
      have z : x = c.v (i+1) ↔ c.pos x = i+1 :=
        ⟨fun eq => (congrArg _ eq).trans a,fun eq => (c.atPos x).symm.trans (congrArg _ eq)⟩
      rw [z]
      omega
    · intro x y u
      rw [used,edges_cons,List.mem_cons,Sym2.eq_iff] at u
      rcases u with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|l
      · exact ⟨e,by omega⟩
      · exact ⟨r.sym e,by omega⟩
      · exact d _ _ l

theorem orderTour [Fintype U] {E : Graph U} (c : Cyclic E) (r : Regular E)
    (sub : ∀ x y, E x y → G.Adj x y) :
    ∃ a : U, ∃ p : G.Walk a a, p.IsCycle ∧ (∀ x, x ∈ p.support) ∧ used p = E := by
  have big := c.big
  obtain ⟨p,hp,k,d⟩ := orderWalk c r sub (c.n-1) (by omega)
  let e := sub _ _ c.last
  have cy : (cons e p).IsCycle := by
    apply (cons_isCycle_iff p e).mpr
    refine ⟨hp,fun u => ?_⟩
    have v := (d _ _ u).2
    rw [c.atIdx _ (by omega),c.atIdx _ (by omega)] at v
    omega
  have all (x) : x ∈ (cons e p).support := by
    have := c.bound x
    rw [support_cons,List.mem_cons,k]
    exact .inr (by omega)
  refine ⟨_,_,cy,all,sameTwo ?_ (usedTwo _ cy all) r.deg⟩
  intro x y u
  rw [used,edges_cons,List.mem_cons,Sym2.eq_iff] at u
  rcases u with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|l
  · exact c.last
  · exact r.sym c.last
  · exact (d _ _ l).1
theorem toTours [Fintype U] [Nonempty U] (h : Cycles G.Adj s) :
    Bermond.HamiltonDecomposition G s := by
  obtain ⟨p,h⟩ := h
  have t (i : Fin s) := orderTour ((h.pt.reg h.loop i).order (h.conn i)).some
    (h.pt.reg h.loop i) (h.pt.sub i)
  choose start tour cy all eq using t
  refine ⟨start,tour,fun i => ⟨cy i,all i⟩,?_⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    obtain ⟨i,k⟩ := (h.pt.exactEdges x y).mp (G.mem_edgeSet.mp he)
    have edge (j) : s(x,y) ∈ (tour j).edges ↔ p j x y := by
      change used _ x y ↔ _
      rw [eq]
    exact ⟨i,(edge i).mpr k,fun j l => h.pt.unique _ _ _ _ ((edge j).mp l) k⟩

def asGraph {X : Graph U} (h : Cycles X s) : SimpleGraph U where
  Adj := X
  symm := by
    intro x y e
    obtain ⟨p,t⟩ := h
    obtain ⟨i,k⟩ := (t.pt.exactEdges _ _).mp e
    exact t.pt.sub _ _ _ (t.pt.sym i k)
  loopless := h.choose_spec.loop

/-- The extra application in Section 6, using the earlier finite product theorem. -/
theorem finite_product [Finite U] [Finite V] [Nonempty U] [Nonempty V]
    {X : Graph U} {Y : Graph V} {t : ℕ} (a : Cycles X s) (b : Cycles Y t)
    (hs : 0 < s) (ht : 0 < t) : Cycles (cart X Y) (s+t) := by
  classical
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite V
  have h := Bermond.hamiltonDecomposition_boxProd hs ht
    (toTours (G := asGraph a) a) (toTours (G := asGraph b) b)
  have e : cart X Y = ((asGraph a).boxProd (asGraph b)).Adj := by
    funext x y
    apply propext
    rw [SimpleGraph.boxProd_adj]
    exact or_congr Iff.rfl and_comm
  rw [e]
  exact ofTours h
end Grid
