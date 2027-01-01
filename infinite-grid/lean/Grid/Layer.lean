import Grid.Serpent
import Grid.Product
namespace Grid.Cuts
variable {U V I : Type} {X : Graph U} {p : Paint U I} {r : I}
variable (s : Cuts p r) {E : Graph V} (l : Lines E Unit)

def pathPart : Paint U (Option I)
  | none => s.forest
  | some i => s.trail i

def gap (x : U) (n : ℤ) : Option I → Prop
  | none => alt s.source s.terminal x n
  | some i => alt (fun u => u = s.b i) (fun u => u = s.a i) x n

def layer : Paint (U × V) (Option I)
  | none => s.B l
  | some i => s.A l i

theorem assigned (pt : Partition X p) {x y : U} (i : I) (h : Link (s.a i) (s.b i) x y) :
    p i x y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact s.edge _
  · exact pt.sym _ (s.edge _)

theorem horizontal (pt : Partition X p) (x y : U) :
    X x y ↔ ∃ k, s.pathPart k x y := by
  rw [pt.exactEdges]
  constructor
  · rintro ⟨k,e⟩
    by_cases h : Link (s.a k) (s.b k) x y
    · exact ⟨none,k,h⟩
    · exact ⟨some k,e,h⟩
  · rintro ⟨_|i,h⟩
    · obtain ⟨k,e⟩ := h
      exact ⟨k,s.assigned pt _ e⟩
    · exact ⟨i,h.1⟩

theorem horizontal_unique (pt : Partition X p) (x y : U) :
    ∀ a b, s.pathPart a x y → s.pathPart b x y → a = b := by
  have no (i : I) (e : s.trail i x y) (f : s.forest x y) : False := by
    obtain ⟨j,l⟩ := f
    have := pt.unique _ _ _ _ e.1 (s.assigned pt _ l)
    subst j
    exact e.2 l
  rintro (_|a) (_|b) e f
  · rfl
  · exact (no b f e).elim
  · exact (no a e f).elim
  · exact congrArg some (pt.unique _ _ _ _ e.1 f.1)

theorem vertical (x : U) (n : ℤ) : ∃! a, s.gap x n a := by
  have choose (f : I → U) (hf : Function.Injective f) :
      ∃! a : Option I, a.elim (∀ i, f i ≠ x) (fun i => x = f i) := by
    by_cases h : ∀ i, f i ≠ x
    · refine ⟨none,h,?_⟩
      rintro (_|j) e
      · rfl
      · exact (h j (Eq.symm e)).elim
    push_neg at h
    obtain ⟨i,rfl⟩ := h
    refine ⟨some i,rfl,?_⟩
    rintro (_|j) e
    · exact (e i rfl).elim
    · exact congrArg some (hf (Eq.symm e))
  by_cases h : n%2 = 0
  · have eq : s.gap x n = fun a : Option I => a.elim (∀ i, s.b i ≠ x) (fun i => x = s.b i) := by
      funext a
      cases a <;> simp [gap,alt,h,source]
    rw [eq]
    exact choose _ s.head
  · have eq : s.gap x n = fun a : Option I => a.elim (∀ i, s.a i ≠ x) (fun i => x = s.a i) := by
      funext a
      cases a <;> simp [gap,alt,h,terminal]
    rw [eq]
    exact choose _ s.tail

theorem spec (a : Option I) (x y : U × V) :
    s.layer l a x y ↔ (s.pathPart a x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧
      ((Next l x.2 y.2 ∧ s.gap x.1 (l.pos x.2) a) ∨
       (Next l y.2 x.2 ∧ s.gap y.1 (l.pos y.2) a))) := by
  cases a <;> rfl

theorem layerPart (pt : Partition X p) : Partition (cart X E) (s.layer l) := by
  constructor
  · rintro (_|i)
    · exact Zig.sym _ s.forestSym
    · exact Zig.sym _ (s.symA _ pt)
  · rintro (_|i)
    · exact Zig.degree _ s.portsB
    · exact Zig.degree _ (s.portsA _ pt)
  · intro x y
    constructor
    · rintro (⟨e,h⟩|⟨h,e⟩)
      · obtain ⟨a,k⟩ := (s.horizontal pt _ _).mp e
        exact ⟨a,(s.spec l _ _ _).mpr (Or.inl ⟨k,h⟩)⟩
      · rcases next_cases l e with e|e
        · obtain ⟨a,k,_⟩ := s.vertical x.1 (l.pos x.2)
          exact ⟨a,(s.spec l _ _ _).mpr (Or.inr ⟨h,Or.inl ⟨e,k⟩⟩)⟩
        · obtain ⟨a,k,_⟩ := s.vertical y.1 (l.pos y.2)
          exact ⟨a,(s.spec l _ _ _).mpr (Or.inr ⟨h,Or.inr ⟨e,k⟩⟩)⟩
    · rintro ⟨a,k⟩
      rcases (s.spec l _ _ _).mp k with ⟨e,h⟩|⟨h,⟨e,_⟩|⟨e,_⟩⟩
      · exact Or.inl ⟨(s.horizontal pt _ _).mpr ⟨_,e⟩,h⟩
      · exact Or.inr ⟨h,e.edge⟩
      · exact Or.inr ⟨h,l.regular.sym e.edge⟩
  · intro a b x y h k
    rcases (s.spec l _ _ _).mp h with ⟨p,u⟩|⟨_,⟨v,q⟩|⟨v,q⟩⟩ <;>
      rcases (s.spec l _ _ _).mp k with ⟨m,w⟩|⟨_,⟨z,t⟩|⟨z,t⟩⟩
    · exact s.horizontal_unique pt _ _ _ _ p m
    · exact (z.ne u).elim
    · exact (z.ne u.symm).elim
    · exact (v.ne w).elim
    · exact (s.vertical _ _).unique q t
    · exact (v.asymm z).elim
    · exact (v.ne w.symm).elim
    · exact (v.asymm z).elim
    · exact (s.vertical _ _).unique q t
end Grid.Cuts
