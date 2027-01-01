import Grid.Retention

/-! A Cantor family, distinguished by profiles of bounded walks. -/
namespace Grid
open Set
variable {V I : Type} {X : Graph V} {c d e : Paint V I}

structure Iso (X : Graph V) (c d : Paint V I) where
  f : V ≃ V
  j : I ≃ I
  graph : ∀ x y, X x y ↔ X (f x) (f y)
  colors : ∀ i x y, c i x y ↔ d (j i) (f x) (f y)

def Iso.id (X : Graph V) (c : Paint V I) : Iso X c c :=
  ⟨Equiv.refl _,Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
def Iso.comp (a : Iso X c d) (b : Iso X d e) : Iso X c e :=
  ⟨a.f.trans b.f,a.j.trans b.j,fun x y => (a.graph x y).trans (b.graph _ _),
    fun i x y => (a.colors i x y).trans (b.colors _ _ _)⟩
def Iso.inv (a : Iso X c d) : Iso X d c :=
  ⟨a.f.symm,a.j.symm,fun x y => by simpa using (a.graph (a.f.symm x) (a.f.symm y)).symm,
    fun i x y => by simpa using (a.colors (a.j.symm i) (a.f.symm x) (a.f.symm y)).symm⟩

variable {g : Scheme V I}
theorem Iso.preserve {r N : ℕ} (a : Iso g.X c d) (ho : a.f g.root = g.root)
    (b : Bounds g c univ r N) : Bounds g d univ r N := by
  have invroot : a.f.symm g.root = g.root := a.f.symm_apply_eq.mpr ho.symm
  have back : ∀ x ∈ Ball g.X g.root r, a.f.symm x ∈ Ball g.X g.root r := by
    intro x h
    have k := (show Walk g.X g.root r x from h).map a.f.symm
      (D := g.X) (fun u v => (a.inv.graph u v).mp)
    rw [invroot] at k
    exact k
  intro i _ x hx y hy
  have k := (b (a.j.symm i) (mem_univ _) _ (back x hx) _ (back y hy)).map a.f
    (D := d (a.j (a.j.symm i))) (fun u v => (a.colors _ u v).mp)
  simpa using k

def Bits := ℕ → Bool
variable [Finite I]
noncomputable def branch (p : Node g) (m : ℕ) (b : Bool) : Node g :=
  if b then (split p m).choose else (split p m).choose_spec.choose

theorem branchSpec (p : Node g) (m : ℕ) :
    (∀ b, AtStage p (branch p m b) m) ∧
    ∃ r N, Forces (branch p m true) (fun d => Bounds g d univ r N) ∧
      Forces (branch p m false) (fun d => ¬ Bounds g d univ r N) := by
  obtain ⟨r,N,a,b,h,k⟩ := (split p m).choose_spec.choose_spec
  exact ⟨by intro z; cases z; exact b; exact a, r,N,h,k⟩

noncomputable def path (p : Node g) (b : Bits) : ℕ → Node g
  | 0 => p
  | m+1 => branch (path p b m) m (b m)

theorem pathStep (p : Node g) (b : Bits) (m : ℕ) :
    AtStage (path p b m) (path p b (m+1)) m := by
  rw [path]
  exact (branchSpec _ _).1 _
theorem pathMono (p : Node g) (b : Bits) {m n} (l : m ≤ n) :
    Ext (path p b m) (path p b n) := by
  induction l with
  | refl => exact Ext.refl _
  | step _ ih => exact ih.trans (pathStep _ _ _).1
theorem pathEq (p : Node g) {b a : Bits} (n : ℕ) (l : ∀ m < n, b m = a m) :
    path p b n = path p a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,path,ih (fun m h => l m (by omega)),l n (by omega)]

theorem pathFull (p : Node g) (b : Bits) (x : V) :
    ∃ n, x ∈ (path p b n).fixed := by
  obtain ⟨m,h⟩ := g.conn g.root x
  exact ⟨m+1,(pathStep p b m).2.1 h⟩

noncomputable def lim (p : Node g) (b : Bits) : Paint V I :=
  fun i x y => (path p b (pathFull p b x).choose).c i x y

theorem limAgree (p : Node g) (b : Bits) (n : ℕ) :
    Agree (path p b n).c (lim p b) (path p b n).fixed := by
  intro x hx i y
  rcases le_total n (pathFull p b x).choose with h|h
  · exact (pathMono p b h).2 x hx i y
  · exact ((pathMono p b h).2 x (pathFull p b x).choose_spec i y).symm

theorem limPart (p : Node g) (b : Bits) : Partition g.X (lim p b) := by
  have k (n : ℕ) := g.part _ (path p b n).valid
  constructor
  · intro i x y h
    obtain ⟨m,u⟩ := pathFull p b x
    obtain ⟨n,v⟩ := pathFull p b y
    have a := limAgree p b (max m n)
    exact (a y ((pathMono p b (le_max_right m n)).1 v) i x).mp
      ((k _).sym i ((a x ((pathMono p b (le_max_left m n)).1 u) i y).mpr h))
  · intro i x
    obtain ⟨n,h⟩ := pathFull p b x
    obtain ⟨u,v,w,t⟩ := (k n).deg i x
    exact ⟨u,v,w,fun y => (limAgree p b n x h i y).symm.trans (t y)⟩
  · intro x y
    obtain ⟨n,h⟩ := pathFull p b x
    exact ((k n).exactEdges x y).trans (exists_congr (fun i => limAgree p b n x h i y))
  · intro i j x y e f
    obtain ⟨n,h⟩ := pathFull p b x
    exact (k n).unique i j x y ((limAgree p b n x h i y).mpr e)
      ((limAgree p b n x h j y).mpr f)

theorem limHamilton (p : Node g) (b : Bits) : Hamilton g.X (lim p b) := by
  refine ⟨limPart _ _,?_⟩
  intro i x y
  obtain ⟨m,u⟩ := g.conn g.root x
  obtain ⟨n,v⟩ := g.conn g.root y
  exact (pathStep p b (max m n)).2.2 _ (limPart p b) (limAgree _ _ _) i x
    (u.mono (le_max_left m n)) y (v.mono (le_max_right m n))

theorem limRooted (p : Node g) {a b : Bits} (e : Iso g.X (lim p a) (lim p b))
    (h : e.f g.root = g.root) : a = b := by
  classical
  by_contra hn
  have q : ∃ n, a n ≠ b n := by
    by_contra! h'
    exact hn (funext h')
  let n := Nat.find q
  have ne : a n ≠ b n := Nat.find_spec q
  have same := pathEq p (b := a) (a := b) n (fun m l => not_not.mp (Nat.find_min q l))
  obtain ⟨r,N,yes,no⟩ := (branchSpec (path p a n) n).2
  have u := limAgree p a (n+1)
  have v := limAgree p b (n+1)
  rw [path] at u v
  rw [← same] at v
  cases ha : a n <;> cases hb : b n <;> try exact ne (ha.trans hb.symm)
  · rw [ha] at u
    rw [hb] at v
    exact no _ (limPart _ _) u (e.inv.preserve (e.f.symm_apply_eq.mpr h.symm)
      (yes _ (limPart _ _) v))
  · rw [ha] at u
    rw [hb] at v
    exact no _ (limPart _ _) v (e.preserve h (yes _ (limPart _ _) u))
end Grid
