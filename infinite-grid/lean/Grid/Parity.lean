import Grid.Consequences
/-! The contrasting one-dimensional obstruction from the introduction. -/
namespace Grid.Parity
open Set
def switches (b : ℤ → Prop) := {i : ℤ | ¬ (b i ↔ b (i+1))}

theorem count (b : ℤ → Prop) (h : (switches b).Finite)
    (u : ∀ a : ℤ, ∃ i, (i < -a ∨ a < i) ∧ b i)
    (v : ∀ a : ℤ, ∃ i, (i < -a ∨ a < i) ∧ ¬b i) :
    Nat.card (switches b) % 2 = 1 := by
  classical
  obtain ⟨n,hn,k⟩ := boundFinite h id
  simp only [id] at k
  let F := h.toFinset
  have reg (z : ℤ) (l : z < -n ∨ n < z) : b z ↔ b (z+1) := by
    by_contra e
    have := k z e
    omega
  have ends (i : ℤ) (l : i < -(n+1) ∨ n+1 < i) :
      (b i ↔ b (-n)) ∨ (b i ↔ b (n+1)) := by
    rcases l with l|l
    · exact Or.inl (interval (P := b) (a := i) (b := -n)
        (fun z _ f => reg z (.inl f)) le_rfl (by omega) (by omega) le_rfl)
    · exact Or.inr (interval (P := b) (a := n+1) (b := i)
        (fun z w _ => reg z (.inr (by omega))) (by omega) le_rfl le_rfl (by omega))
  have diff : ¬(b (-n) ↔ b (n+1)) := by
    obtain ⟨a,t,w⟩ := u (n+1)
    obtain ⟨c,l,r⟩ := v (n+1)
    have := ends a t
    have := ends c l
    tauto
  let part (x : ℤ) := F.filter (fun i => i < x)
  have parity : ∀ x : ℤ, -n ≤ x → ((part x).card % 2 = 0 ↔ (b (-n) ↔ b x)) := by
    refine Int.le_induction (m := -n)
      (P := fun x => (part x).card % 2 = 0 ↔ (b (-n) ↔ b x)) ?_ ?_
    · have e : part (-n) = ∅ := by
        ext z
        simp only [part,F,Finset.mem_filter,Finite.mem_toFinset,Finset.not_mem_empty,iff_false]
        intro l
        have := k z l.1
        omega
      simp [e]
    intro x _ ih
    by_cases h' : x ∈ switches b
    · have e : part (x+1) = insert x (part x) := by
        ext z
        simp only [part,F,Finset.mem_filter,Finite.mem_toFinset,Finset.mem_insert]
        by_cases q : z = x
        · subst z;simp [h']
        · simp only [q,false_or,show z < x+1 ↔ z < x by omega]
      have ne : x ∉ part x := by simp [part]
      rw [e,Finset.card_insert_of_not_mem ne]
      have eq : ((part x).card + 1) % 2 = 0 ↔ ¬((part x).card % 2 = 0) := by omega
      rw [eq,ih]
      change ¬(b x ↔ b (x+1)) at h'
      tauto
    · have e : part (x+1) = part x := by
        ext z
        simp only [part,F,Finset.mem_filter,Finite.mem_toFinset]
        by_cases q : z = x
        · subst z; simp [h']
        · rw [show z < x+1 ↔ z < x by omega]
      rw [e,ih,not_not.mp (show ¬¬ (b x ↔ b (x+1)) from h')]
  have fs : part (n+1) = F := by
    ext z
    simp only [part,Finset.mem_filter]
    exact and_iff_left_of_imp (fun l => by
      have := k z (h.mem_toFinset.mp l)
      omega)
  have m := mt (parity (n+1) (by omega)).mp diff
  rw [fs] at m
  letI := h.fintype
  rw [Nat.card_eq_fintype_card]
  have eq : Fintype.card (switches b) = F.card := by
    simp [F]
  omega

variable {m : ℕ} {E : Graph (Fin m × ℤ)}
abbrev Slice (E : Graph (Fin m × ℤ)) := {x : Fin m // E (x,0) (x,1)}
theorem odd (l : Lines E Unit) (a : Fin m)
    (sub : ∀ x y, E x y → cart (C m) P x y) : Nat.card (Slice E) % 2 = 1 := by
  classical
  let f := l.f ()
  let b (i : ℤ) := (f i).2 ≤ 0
  have inv (i : ℤ) : l.pos (f i) = i := l.coord () _
  have move (i) := (l.adj () i _).mpr (Or.inr rfl)
  have cut (i : switches b) :
      let x := (f i.val).1
      (f i.val = (x,0) ∧ f (i.val+1) = (x,1)) ∨
      (f i.val = (x,1) ∧ f (i.val+1) = (x,0)) := by
    have e : cart (C m) P (f i.val) (f (i.val+1)) := sub _ _ (move _)
    have k : ¬((f i.val).2 ≤ 0 ↔ (f (i.val+1)).2 ≤ 0) := i.property
    rcases e with ⟨_,u⟩|⟨u,v⟩
    · exact (k (by rw [u])).elim
    · unfold P Step at v
      by_cases n : (f i.val).2 = 0
      · exact Or.inl ⟨Prod.ext rfl n, Prod.ext u.symm (by omega)⟩
      · exact Or.inr ⟨Prod.ext rfl (by omega), Prod.ext u.symm (by omega)⟩
  let g (i : switches b) : Slice E :=
    ⟨(f i.val).1,by
      have t : E (f i.val) (f (i.val+1)) := move _
      rcases cut i with ⟨u,v⟩|⟨u,v⟩
      · rw [u,v] at t; exact t
      · rw [u,v] at t; exact l.regular.sym t⟩
  have left (i) : min (l.pos ((g i).val,0)) (l.pos ((g i).val,1)) = i.val := by
    change min (l.pos ((f i.val).1,0)) (l.pos ((f i.val).1,1)) = _
    rcases cut i with ⟨u,v⟩|⟨u,v⟩ <;> rw [← u,← v,inv,inv] <;> omega
  have inj : Function.Injective g := fun i j h => Subtype.ext (by rw [← left i,← left j,h])
  have sur : Function.Surjective g := by
    rintro ⟨x,e⟩
    let i := l.pos (x,0)
    have u : f i = (x,0) := (l.point _).symm
    rcases (l.atPoint _ _).mp e with w|w
    · have v : f (i-1) = (x,1) := w.symm
      have h : i-1 ∈ switches b := by simp [switches,b,u,v]
      exact ⟨⟨_,h⟩,Subtype.ext (congrArg Prod.fst v)⟩
    · have v : f (i+1) = (x,1) := w.symm
      have h : i ∈ switches b := by simp [switches,b,u,v]
      exact ⟨⟨_,h⟩,Subtype.ext (congrArg Prod.fst u)⟩
  have fs : (switches b).Finite := Finite.of_injective g inj
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨inj,sur⟩)]
  apply count b fs
  · intro n
    obtain ⟨N,hN,bound⟩ := boundFinite (finite_Icc (-n) n) (fun i => (f i).2)
    let i := l.pos (a,-N-1)
    have e : f i = (a,-N-1) := (l.point _).symm
    refine ⟨i,?_,by change (f i).2 ≤ 0;rw [e];simp;omega⟩
    by_contra! h
    have k := bound i h
    rw [e] at k
    simp at k
  · intro n
    obtain ⟨N,hN,bound⟩ := boundFinite (finite_Icc (-n) n) (fun i => (f i).2)
    let i := l.pos (a,N+1)
    have e : f i = (a,N+1) := (l.point _).symm
    refine ⟨i,?_,by change ¬ (f i).2 ≤ 0;rw [e];simp;omega⟩
    by_contra! h
    have k := bound i h
    rw [e] at k
    simp at k

theorem cylinder_even (hm : 3 ≤ m) (h : Rays (cart (C m) P) 2) : m % 2 = 0 := by
  classical
  obtain ⟨p,pt,q⟩ := h
  let f : Slice (p 0) ⊕ Slice (p 1) → Fin m := Sum.elim Subtype.val Subtype.val
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · have k : a.val = b.val := e
      have v := a.property
      rw [k] at v
      exact absurd (pt.unique _ _ _ _ v b.property) (by decide)
    · have k : a.val = b.val := e
      have v := a.property
      rw [k] at v
      exact absurd (pt.unique _ _ _ _ v b.property) (by decide)
    · exact congrArg Sum.inr (Subtype.ext e)
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨i,e⟩ := (pt.exactEdges (x,0) (x,1)).mp (.inr ⟨rfl,Or.inr rfl⟩)
    have z : i = 0 ∨ i = 1 := by omega
    rcases z with rfl|rfl
    · exact ⟨.inl ⟨x,e⟩,rfl⟩
    · exact ⟨.inr ⟨x,e⟩,rfl⟩
  have k := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  have c (i) := odd (q i).some ⟨0,by omega⟩ (pt.sub i)
  have a := c 0
  have b := c 1
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin] at a b k
  omega
end Grid.Parity
