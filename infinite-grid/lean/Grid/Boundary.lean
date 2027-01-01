import Grid.Layout
namespace Grid
open Set
variable {V D I L : Type}

namespace Strip.Job
variable {w : Strip D} (a : w.Job)
theorem pair (h : a.k = true) :
    w.Row (a.y+1) ∧ w.radius (a.y+1) = w.radius a.y := by
  have t := a.even h
  have r := a.row
  unfold Strip.Row Strip.low Strip.top at *
  unfold Strip.radius
  omega

theorem bounds (h : a.k = true) {y : ℤ} (e : y = a.y ∨ y = a.y+1) :
    w.Within a.x y ∧ ¬ w.Within a.z y := by
  obtain ⟨r,k⟩ := a.pair h
  have w0 := w.nonneg
  have t := w.room a.row
  have u := a.row
  unfold Strip.Within
  simp only [x,z,Strip.slot,h,if_true,Strip.dir]
  rcases e with rfl|rfl <;> split <;> first | exact ⟨⟨by assumption,by omega⟩,by omega⟩
end Strip.Job

namespace Layout
variable (g : Layout V D I L)
def cuts : Set (g.w.Job ⊕ L) := {a | ∃ b, a = Sum.inl b ∧ b.k = true}
def box := Region g.f g.w.Within
def core := Remain g.batch g.cuts
theorem inner {a} (h : a ∈ g.cuts) : (g.batch.q a).a ∈ g.box ∧ (g.batch.q a).c ∈ g.box := by
  obtain ⟨b,rfl,hb⟩ := h
  exact ⟨g.mem.mpr (b.bounds hb (.inl rfl)).1,g.mem.mpr (b.bounds hb (.inr rfl)).1⟩
theorem outer {a} (h : a ∈ g.cuts) : (g.batch.q a).b ∉ g.box ∧ (g.batch.q a).d ∉ g.box := by
  obtain ⟨b,rfl,hb⟩ := h
  exact ⟨mt g.mem.mp (b.bounds hb (.inl rfl)).2,mt g.mem.mp (b.bounds hb (.inr rfl)).2⟩

theorem survives {x y : V} (e : g.p g.i x y) (s : x ∈ g.box ↔ y ∈ g.box) :
    g.core x y := by
  refine ⟨e,?_⟩
  intro a ha u
  obtain ⟨i,j⟩ := g.inner ha
  obtain ⟨k,l⟩ := g.outer ha
  rcases u with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact k (s.mp i)
  · exact k (s.mpr i)
  · exact l (s.mp j)
  · exact l (s.mpr j)

theorem smallIn : Region g.f g.w.Small ⊆ g.box := by
  rintro _ ⟨d,x,y,rfl,h⟩
  exact g.mem.mpr (g.w.smallIn h)

theorem bounded : Closed g.core g.box := by
  rintro _ ⟨d,x,y,rfl,r,hx,k⟩ u ⟨e,t⟩
  by_contra n
  have p := (g.std d x y u (.inr (fun h => n (g.smallIn h)))).mp e
  have fail (s : Bool) (x0 : x = Strip.dir s (g.w.radius y))
      (u0 : u = g.f d (Strip.dir s (g.w.radius y+1)) y) : False := by
    let a := g.w.cap d s y r
    have eq : a.x = Strip.dir s (g.w.radius y) := by
      simp only [a,Strip.cap,Strip.Job.x,Strip.slot,if_true,Strip.radius]
      congr 1; omega
    have eq' : a.z = Strip.dir s (g.w.radius y+1) := by
      simp only [a,Strip.cap,Strip.Job.z,Strip.slot,if_true,Strip.radius]
      congr 1; omega
    apply t (.inl a) ⟨a,rfl,rfl⟩
    change (g.tile a).side _ _
    have w : y = a.y ∨ y = a.y+1 := by simp only [a,Strip.cap]; omega
    rcases w with w|w
    · exact Or.inl (Or.inl ⟨congrArg₂ (g.f d) (x0.trans eq.symm) w,
        u0.trans (congrArg₂ (g.f d) eq'.symm w)⟩)
    · exact Or.inr (Or.inl ⟨congrArg₂ (g.f d) (x0.trans eq.symm) w,
        u0.trans (congrArg₂ (g.f d) eq'.symm w)⟩)
  rcases p with rfl|rfl
  · have l : ¬g.w.Within (x-1) y := mt g.mem.mpr n
    have l := mt (fun t => show g.w.Within _ y from ⟨r,t⟩) l
    apply fail false
    · simp [Strip.dir]; omega
    · simp only [Strip.dir,Bool.false_eq_true,if_false]; congr 1; omega
  · have l : ¬g.w.Within (x+1) y := mt g.mem.mpr n
    have l := mt (fun t => show g.w.Within _ y from ⟨r,t⟩) l
    apply fail true
    · simp [Strip.dir]; omega
    · simp only [Strip.dir,if_true]; congr 1; omega

theorem escapes (d : D) (y : ℤ) (s : Bool) (n : ℤ) (big : g.w.radius y < n)
    (_r : g.w.Row y) {U : Set V} (fin : U.Finite) (cl : Closed g.core U) :
    g.f d (Strip.dir s n) y ∉ U := by
  intro h
  let f := fun t => g.f d (Strip.dir s t) y
  have hf : Function.Injective f := by
    intro x z w
    have e := (g.inj w).2.1
    unfold Strip.dir at e
    split at e <;> omega
  obtain ⟨b,hb⟩ := (fin.preimage (hf.injOn _)).bddAbove
  have t : ∀ m : ℤ, n ≤ m → f m ∈ U := by
    refine Int.le_induction (m := n) (P := fun m => f m ∈ U) h ?_
    intro m l ih
    apply cl _ ih
    have out (u : ℤ) (hu : n ≤ u) : f u ∉ g.box := by
      apply mt g.mem.mp
      unfold Strip.Within Strip.dir
      split <;> omega
    apply g.survives _ (iff_of_false (out m l) (out _ (by omega)))
    apply (g.std d (Strip.dir s m) y (g.f d (Strip.dir s (m+1)) y) (.inr (fun h => out (m+1) (by omega) (g.smallIn h)))).mpr
    unfold Strip.dir
    split
    · exact .inr rfl
    · exact .inl (by congr 1; omega)
  have := hb (show max n (b+1) ∈ f ⁻¹' U from t _ (le_max_left _ _))
  omega

theorem escape {U : Set V} (fin : U.Finite) (cl : Closed g.core U)
    (a) (ha : a ∈ g.cuts) : (g.batch.q a).b ∉ U ∧ (g.batch.q a).d ∉ U := by
  obtain ⟨b,rfl,k⟩ := ha
  obtain ⟨r,e⟩ := b.pair k
  change g.f b.d b.z b.y ∉ U ∧ g.f b.d b.z (b.y+1) ∉ U
  simp only [Strip.Job.z,Strip.slot,k,if_true]
  exact ⟨g.escapes _ _ _ _ (by omega) b.row fin cl,g.escapes _ _ _ _ (by omega) r fin cl⟩
end Layout
end Grid
