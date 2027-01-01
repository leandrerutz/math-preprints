import Grid.Gates
namespace Grid
open Set
variable {D : Type}

/-- Finite sets of grids can be joined using just finitely many of the available links. -/
structure Span (J : Graph D) (o : D) (T : Set D) where
  S : Set D
  fs : S.Finite
  start : o ∈ S
  hit : T ⊆ S
  E : Set (D × D)
  fe : E.Finite
  good : ∀ a ∈ E, a.1 ∈ S ∧ a.2 ∈ S ∧ J a.1 a.2
  tree : ∀ P : D → Prop, P o → (∀ a ∈ E, P a.1 ↔ P a.2) → ∀ d ∈ S, P d

namespace Span
variable {J : Graph D} {o : D} {T : Set D}

def trivial (J : Graph D) (o : D) : Span J o {o} :=
  ⟨{o},finite_singleton _,rfl,Subset.rfl,∅,finite_empty,by simp,
    fun _ h _ _ e => (show _ = o from e).symm ▸ h⟩

theorem point {d : D} (h : Reach J o d) : Nonempty (Span J o {d}) := by
  apply h.keep (P := fun x => Nonempty (Span J o {x})) _ ⟨trivial _ _⟩
  rintro a b e ⟨s⟩
  refine ⟨insert b s.S,s.fs.insert _,.inr s.start,singleton_subset_iff.mpr (.inl rfl),
    insert (a,b) s.E,s.fe.insert _,?_,?_⟩
  · rintro u (rfl|hu)
    · exact ⟨.inr (s.hit rfl),.inl rfl,e⟩
    obtain ⟨l,r,j⟩ := s.good _ hu
    exact ⟨.inr l,.inr r,j⟩
  intro P t u x hx
  have k := s.tree P t (fun z hz => u z (.inr hz))
  rcases hx with rfl|hx
  · exact (u _ (.inl rfl)).mp (k a (s.hit rfl))
  · exact k _ hx

theorem existsSpan (o : D) (h : ∀ d, Reach J o d) (f : T.Finite) :
    Nonempty (Span J o T) := by
  refine Set.Finite.induction_on (C := fun T => Nonempty (Span J o T)) f ?_ ?_
  · exact ⟨{ trivial J o with hit := empty_subset _ }⟩
  rintro a S _ _ ⟨u⟩
  obtain ⟨v⟩ := point (h a)
  refine ⟨u.S ∪ v.S,u.fs.union v.fs,.inl u.start,
    insert_subset (.inr (v.hit rfl)) (u.hit.trans (subset_union_left _ _)),
    u.E ∪ v.E,u.fe.union v.fe,?_,?_⟩
  · rintro z (e|e)
    · obtain ⟨l,r,j⟩ := u.good _ e
      exact ⟨.inl l,.inl r,j⟩
    obtain ⟨l,r,j⟩ := v.good _ e
    exact ⟨.inr l,.inr r,j⟩
  · rintro P x e d (k|k)
    · exact u.tree P x (fun z hz => e z (.inl hz)) d k
    · exact v.tree P x (fun z hz => e z (.inr hz)) d k
end Span

theorem boundFinite {V : Type} {S : Set V} (fs : S.Finite) (f : V → ℤ) :
    ∃ n : ℤ, 0 ≤ n ∧ ∀ x ∈ S, -n ≤ f x ∧ f x ≤ n := by
  obtain ⟨u,hu⟩ := (fs.image f).bddAbove
  obtain ⟨l,hl⟩ := (fs.image f).bddBelow
  refine ⟨max 0 (max u (-l)),by omega,?_⟩
  intro x hx
  have := hu (mem_image_of_mem f hx)
  have := hl (mem_image_of_mem f hx)
  omega
end Grid
