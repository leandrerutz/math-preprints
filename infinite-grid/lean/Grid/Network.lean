import Grid.Boundary
/-! Connectivity of the strip network, including the reserved clean rows. -/
namespace Grid
open Set
variable {V D I L : Type}

theorem interval {P : ℤ → Prop} {a b : ℤ} (h : ∀ t, a ≤ t → t < b → (P t ↔ P (t+1)))
    {u v : ℤ} (l : a ≤ u) (k : u ≤ b) (l' : a ≤ v) (k' : v ≤ b) : P u ↔ P v := by
  have t : ∀ z, a ≤ z → z ≤ b → (P a ↔ P z) := by
    refine Int.le_induction (m := a) (P := fun z => z ≤ b → (P a ↔ P z)) (fun _ => Iff.rfl) ?_
    intro z az ih zb
    exact (ih (by omega)).trans (h _ az (by omega))
  exact (t u l k).symm.trans (t v l' k')

namespace Layout
variable (g : Layout V D I L) {U : Set V}

theorem runRow (cl : Closed g.core U) (d : D) (y : ℤ) (r : g.w.Row y)
    (a b : ℤ) (ha : -g.w.radius y ≤ a) (hb : b ≤ g.w.radius y)
    (edges : ∀ x, a ≤ x → x < b → g.p g.i (g.f d x y) (g.f d (x+1) y))
    {u v : ℤ} (l : a ≤ u) (k : u ≤ b) (l' : a ≤ v) (k' : v ≤ b) :
    g.f d u y ∈ U ↔ g.f d v y ∈ U := by
  refine interval (P := fun x => g.f d x y ∈ U) ?_ l k l' k'
  intro x ax xb
  have f : g.f d x y ∈ g.box := g.mem.mpr ⟨r,by omega⟩
  have h : g.f d (x+1) y ∈ g.box := g.mem.mpr ⟨r,by omega⟩
  have e := edges x ax xb
  exact ⟨fun z => cl _ z _ (g.survives e (iff_of_true f h)),
    fun z => cl _ z _ (g.survives (g.part.sym _ e) (iff_of_true h f))⟩

def mark (d : D) (s : Bool) (y : ℤ) := g.f d (Strip.dir s (g.w.M+1)) y

theorem strip (cl : Closed g.core U) (d : D) (s : Bool) (y : ℤ) (r : g.w.Row y)
    (n : ℤ) (l : g.w.M < n) (k : n ≤ g.w.radius y) :
    g.mark d s y ∈ U ↔ g.f d (Strip.dir s n) y ∈ U := by
  have := g.w.room r
  have := g.w.nonneg
  cases s
  · apply g.runRow cl d y r (-g.w.radius y) (-(g.w.M+1)) le_rfl (by omega)
    · intro x _ h
      exact (g.std _ _ _ _ (.inl (by unfold Strip.Small; omega))).mpr (.inr rfl)
    all_goals simp only [Strip.dir,Bool.false_eq_true,if_false]; omega
  · apply g.runRow cl d y r (g.w.M+1) (g.w.radius y) (by omega) le_rfl
    · intro x h _
      exact (g.std _ _ _ _ (.inl (by unfold Strip.Small; omega))).mpr (.inr rfl)
    all_goals simp [Strip.dir] <;> omega

def Links (U : Set V) := ∀ a : g.w.Job ⊕ L, a ≠ Sum.inl g.w.last →
  ((g.batch.q a).a ∈ U ↔ (g.batch.q a).c ∈ U)

theorem up (cl : Closed g.core U) (links : g.Links U)
    (d : D) (s : Bool) (y : ℤ) (r : g.w.Row y) :
    g.mark d s y ∈ U ↔ g.mark d s g.w.top ∈ U := by
  refine interval (P := fun z => g.mark d s z ∈ U) ?_ r.1 r.2 g.w.rowTop.1 le_rfl
  intro t l k
  let a := g.w.between d s t ⟨l,k.le⟩ k
  have ne : a ≠ g.w.last := fun e => k.ne (congrArg Strip.Job.y e)
  have link := links (.inl a) (fun e => ne (Sum.inl.inj e))
  let n := g.w.slot false t
  have h (z : ℤ) (u : g.w.Row z) : g.w.M < n ∧ n ≤ g.w.radius z := by
    have := g.w.pos
    have low := l
    have hi := k
    simp only [n,Strip.slot,Strip.radius,Strip.Row,Strip.top,Strip.low,Bool.false_eq_true,if_false] at *
    omega
  have u : g.w.Row t := ⟨l,k.le⟩
  have v : g.w.Row (t+1) := ⟨by omega,by omega⟩
  exact (g.strip cl d s _ u n (h t u).1 (h t u).2).trans
    (link.trans (g.strip cl d s _ v n (h _ v).1 (h _ v).2).symm)

theorem horizontal (cl : Closed g.core U) (d : D) (y : ℤ) (r : g.w.Row y)
    (h : ∀ z, g.p g.i (g.f d z y) (g.f d (z+1) y))
    (x : ℤ) (k : -g.w.radius y ≤ x ∧ x ≤ g.w.radius y) :
    g.f d x y ∈ U ↔ g.mark d true y ∈ U := by
  have := g.w.room r
  have := g.w.nonneg
  exact g.runRow cl d y r _ _ le_rfl le_rfl (fun z _ _ => h z)
    k.1 k.2 (by simp [Strip.dir];omega) (by simp [Strip.dir];omega)

theorem network (cl : Closed g.core U) (links : g.Links U)
    (start : (g.tile g.w.last).a ∈ U) (a) (ha : a ∈ g.cuts) : (g.batch.q a).a ∈ U := by
  let P (d : D) := g.mark d true g.w.top ∈ U
  have atTop (d : D) (x : ℤ) (k : -g.w.radius g.w.top ≤ x ∧ x ≤ g.w.radius g.w.top) :
      g.f d x g.w.top ∈ U ↔ P d :=
    g.horizontal cl _ _ g.w.rowTop
      (fun z => (g.std _ _ _ _ (.inl (fun h => lt_irrefl _ h.2.1))).mpr (.inr rfl)) x k
  have root : P g.w.root := (atTop _ _ (g.w.last.inside rfl g.w.rowTop).1).mp start
  have joins (b : L) (s : Bool) :
      (if s then (g.Q b).a else (g.Q b).c) ∈ U ↔ P (if s then g.src b else g.dst b) := by
    obtain ⟨x,y,k,e,h⟩ := g.clean b s
    rw [e]
    have w := g.w.smallIn k
    exact (g.horizontal cl _ _ w.1 h x w.2).trans (g.up cl links _ true _ w.1)
  have all := g.tree P root (fun b => (joins b true).symm.trans
    ((links (.inr b) (by simp)).trans (joins b false)))
  obtain ⟨b,rfl,hb⟩ := ha
  have top : g.mark b.d b.s g.w.top ∈ U := by
    apply (atTop _ _ _).mpr (all _)
    have := g.w.room g.w.rowTop
    have := g.w.nonneg
    unfold Strip.dir
    split <;> omega
  have u := (g.up cl links b.d b.s b.y b.row).mpr top
  have z := (g.strip cl b.d b.s b.y b.row _ (by have := g.w.room b.row; exact
    (show g.w.M < g.w.radius b.y from by omega)) le_rfl).mp u
  change g.f b.d b.x b.y ∈ U
  simpa only [Strip.Job.x,Strip.slot,hb,if_true] using z

theorem rest (a : g.w.Job ⊕ L) (n : a ∉ g.cuts) (k : a ≠ .inl g.w.last)
    (u : V) (h : (g.batch.q a).touches u) : u ∈ g.box := by
  rcases a with a|a
  · have f : a.k = false := Bool.eq_false_iff.mpr (fun e => n ⟨a,rfl,e⟩)
    have l : a.y ≠ g.w.top := by
      intro q
      obtain ⟨d,s⟩ := a.final f q
      exact k (congrArg Sum.inl (a.eq d f s q))
    have r := a.row
    have t : g.w.Row (a.y+1) := by unfold Strip.Row at *; omega
    rcases h with rfl|rfl|rfl|rfl
    · exact g.mem.mpr ⟨r,(a.inside f r).1⟩
    · exact g.mem.mpr ⟨r,(a.inside f r).2⟩
    · exact g.mem.mpr ⟨t,(a.inside f t).1⟩
    · exact g.mem.mpr ⟨t,(a.inside f t).2⟩
  · exact g.smallIn (g.reserved _ _ h)

def frame [Finite D] : Frame g.batch where
  S := g.box
  fin := by
    have t (d : D) : {u | ∃ x y, u = g.f d x y ∧ g.w.Within x y}.Finite := by
      apply (g.w.finite.image (fun z => g.f d z.1 z.2)).subset
      rintro _ ⟨x,y,rfl,h⟩
      exact ⟨(x,y),h,rfl⟩
    apply (finite_iUnion t).subset
    rintro u ⟨d,h⟩
    exact mem_iUnion.mpr ⟨d,h⟩
  inside := g.small.trans g.smallIn
  C := g.cuts
  exit := .inl g.w.last
  fresh := by
    rintro ⟨a,h,l⟩
    have := Sum.inl.inj h
    subst a
    contradiction
  old := g.free _
  inner := fun _ h => g.inner h
  outer := fun _ h => g.outer h
  bounded := g.bounded
  escape := fun _ => g.escape
  join := g.rest
  source := g.mem.mpr ⟨g.w.rowTop,(g.w.last.inside rfl g.w.rowTop).1⟩
  outside := by
    intro h
    have t : g.w.Within g.w.last.x (g.w.top+1) := g.mem.mp h
    exact (not_lt_of_ge t.1.2) (by omega)
  network := fun _ => g.network

theorem cover [Finite D] [Finite L] :
    ∃ d, Reach (Move g.W) g.p d ∧ Partition g.X d ∧ (∀ i, Free (d i)) ∧ Agree g.p d g.W ∧
      (∃ S : Set V, S.Finite ∧ Agree g.p d Sᶜ) ∧
      ∀ x ∈ g.W, ∀ y ∈ g.W, Reach (d g.i) x y := g.frame.cover
end Layout
end Grid
