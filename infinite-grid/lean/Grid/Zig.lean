import Grid.Forest
import Grid.Factors
/-! A row graph with two possible missing incidences. Replace them by
vertical links of opposite parities. -/
namespace Grid
variable {U V : Type} {E : Graph V} (l : Lines E Unit)
def alt (P Q : U → Prop) (x : U) (n : ℤ) := if n % 2 = 0 then P x else Q x

def Next (l : Lines E Unit) (y z : V) := l.pos z = l.pos y + 1
theorem Next.ne {l : Lines E Unit} {y z : V} (h : Next l y z) : y ≠ z := by
  rintro rfl
  unfold Next at h
  omega
theorem Next.edge {l : Lines E Unit} {y z : V} (h : Next l y z) : E y z := by
  apply (l.atPoint y z).mpr
  exact Or.inr ((l.point z).trans (congrArg (l.f ()) h))
theorem next_cases {y z : V} (h : E y z) : Next l y z ∨ Next l z y := by
  rcases (l.atPoint y z).mp h with rfl|rfl <;> unfold Next <;> rw [l.coord] <;> omega
theorem Next.asymm {l : Lines E Unit} {y z : V} (h : Next l y z) (u : Next l z y) : False := by
  unfold Next at *
  omega

def Zig (l : Lines E Unit) (H : Graph U) (P Q : U → Prop) : Graph (U × V) :=
  fun x y => (H x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧
    ((Next l x.2 y.2 ∧ alt P Q x.1 (l.pos x.2)) ∨
     (Next l y.2 x.2 ∧ alt P Q y.1 (l.pos y.2))))

def Ports (H : Graph U) (P Q : U → Prop) := ∀ x, ∃ a b,
  (¬ P x → ¬ Q x → a ≠ b) ∧ ∀ y, H x y ↔ (¬P x ∧ y = a) ∨ (¬Q x ∧ y = b)

namespace Zig
variable {H : Graph U} {P Q : U → Prop}

theorem sym (s : Symmetric H) : Symmetric (Zig l H P Q) := by
  rintro x y (⟨a,b⟩|⟨a,b⟩)
  · exact Or.inl ⟨s a,b.symm⟩
  · exact Or.inr ⟨a.symm,b.symm⟩
theorem above (x : U) (z : ℤ) (e : alt P Q x z) :
    Zig l H P Q (x,l.f () z) (x,l.f () (z+1)) :=
  Or.inr ⟨rfl,Or.inl ⟨by simp [Next],by simpa⟩⟩

theorem nbr (x : U) (z : ℤ) (v : U × V) : Zig l H P Q (x,l.f () z) v ↔
    (H x v.1 ∧ v.2 = l.f () z) ∨
    (alt P Q x z ∧ v = (x,l.f () (z+1))) ∨ (alt P Q x (z-1) ∧ v = (x,l.f () (z-1))) := by
  constructor
  · rintro (⟨a,b⟩|⟨a,⟨n,k⟩|⟨n,k⟩⟩)
    · exact Or.inl ⟨a,b.symm⟩
    · simp only [Next,l.coord] at n k
      exact Or.inr (Or.inl ⟨k,Prod.ext a.symm ((l.point v.2).trans (congrArg (l.f ()) n))⟩)
    · simp only [Next,l.coord] at n k
      have u : l.pos v.2 = z-1 := by omega
      exact Or.inr (Or.inr ⟨by rwa [← a,u] at k,Prod.ext a.symm ((l.point v.2).trans
        (congrArg (l.f ()) u))⟩)
  · rintro (⟨a,b⟩|⟨h,rfl⟩|⟨h,rfl⟩)
    · exact Or.inl ⟨a,b.symm⟩
    · exact above _ _ _ h
    · exact Or.inr ⟨rfl,Or.inr ⟨by simp [Next],by simpa⟩⟩

theorem degree (k : Ports H P Q) : ∀ v, Two (Zig l H P Q) v := by
  classical
  rintro ⟨x,u⟩
  obtain ⟨_,z,rfl⟩ := l.onto u
  obtain ⟨a,b,n,e⟩ := k x
  let m := if z%2 = 0 then z+1 else z-1
  let t := if z%2 = 0 then z-1 else z+1
  have pm : l.f () m ≠ l.f () z := fun w => by
    have := (l.inj w).2; dsimp [m] at this;split at this <;> omega
  have pt : l.f () t ≠ l.f () z := fun w => by
    have := (l.inj w).2; dsimp [t] at this;split at this <;> omega
  have mt : l.f () m ≠ l.f () t := fun w => by
    have := (l.inj w).2; dsimp [m,t] at this;split at this <;> omega
  have form (v : U × V) : Zig l H P Q (x,l.f () z) v ↔
      (H x v.1 ∧ v.2 = l.f () z) ∨ (P x ∧ v = (x,l.f () m)) ∨ (Q x ∧ v = (x,l.f () t)) := by
    rw [nbr]
    by_cases h : z % 2 = 0
    · have h' : (z-1)%2 ≠ 0 := by omega
      simp [alt,h,h',m,t]
    · have h' : (z-1)%2 = 0 := by omega
      simp [alt,h,h',m,t,or_comm]
  by_cases u : P x <;> by_cases v : Q x
  · exact ⟨(x,l.f () m),(x,l.f () t),fun h => mt (congrArg Prod.snd h),
      fun y => by simp [form,e,u,v]⟩
  · exact ⟨(b,l.f () z),(x,l.f () m),fun h => pm (congrArg Prod.snd h.symm),
      fun y => by rcases y with ⟨c,d⟩;simp [form,e,u,v]⟩
  · exact ⟨(a,l.f () z),(x,l.f () t),fun h => pt (congrArg Prod.snd h.symm),
      fun y => by rcases y with ⟨c,d⟩;simp [form,e,u,v]⟩
  · exact ⟨(a,l.f () z),(b,l.f () z),fun h => n u v (congrArg Prod.fst h),
      fun y => by rcases y with ⟨c,d⟩;simp [form,e,u,v,or_and_right]⟩

theorem row (y : V) {a b : U} (h : Reach H a b) :
    Reach (Zig l H P Q) (a,y) (b,y) := by
  obtain ⟨n,t⟩ := h
  exact ⟨n,t.map (fun x => (x,y)) (fun _ _ e => Or.inl ⟨e,rfl⟩)⟩

theorem lift (s : Symmetric H) (x : U)
    (h : ∀ z, ∃ a, alt P Q a z ∧ Reach H x a) (y t : V) :
    Reach (Zig l H P Q) (x,y) (x,t) := by
  have step (z : ℤ) : Reach (Zig l H P Q) (x,l.f () z) (x,l.f () (z+1)) := by
    obtain ⟨a,e,k⟩ := h z
    exact (row l _ k).trans ((edge (above l _ _ e)).trans (row l _ (k.rev s)))
  obtain ⟨_,u,rfl⟩ := l.onto y
  obtain ⟨_,v,rfl⟩ := l.onto t
  have walk : ∀ n : ℤ, Reach (Zig l H P Q) (x,l.f () u) (x,l.f () (u+n)) := by
    intro n
    induction n using Int.induction_on with
    | hz => simpa using self (Zig l H P Q) (x,l.f () u)
    | hp n ih => rw [← add_assoc]; exact ih.trans (step _)
    | hn n ih =>
      have k := (step (u+(-n-1))).rev (sym l s)
      rw [show u+(-(n:ℤ)-1)+1 = u+ -n by omega] at k
      exact ih.trans k
  simpa using walk (v-u)
end Zig
end Grid
