import Grid.Cut
/-! An actual switching operation on edge sets. -/
namespace Grid
open Set
variable {V I : Type} {X E F : Graph V} {p : Paint V I} {i j : I}
structure Quad (V : Type) where
  a : V
  b : V
  c : V
  d : V

namespace Quad
variable (q : Quad V)
def t : Quad V := ⟨q.a,q.c,q.b,q.d⟩
@[simp] theorem tt : q.t.t = q := rfl
def side (x y : V) := Link q.a q.b x y ∨ Link q.c q.d x y
def touches (x : V) := x = q.a ∨ x = q.b ∨ x = q.c ∨ x = q.d
def support (x y : V) := q.side x y ∨ q.t.side x y
def Fits (E : Graph V) := E q.a q.b ∧ E q.c q.d
def Valid (p : Paint V I) (i j : I) := i ≠ j ∧ q.Fits (p i) ∧ q.t.Fits (p j)
def Distinct := q.a ≠ q.b ∧ q.a ≠ q.c ∧ q.a ≠ q.d ∧ q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d

theorem hits {x y : V} (h : q.support x y) : q.touches x := by
  simp only [support,side,t,Link] at h
  unfold touches
  tauto
theorem sym : Symmetric q.support := by
  intro x y h
  exact h.imp (fun u => u.imp Link.rev Link.rev) (fun u => u.imp Link.rev Link.rev)
theorem side_of (s : Symmetric E) (f : q.Fits E) {x y} (h : q.side x y) : E x y := by
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact f.1
  · exact s f.1
  · exact f.2
  · exact s f.2
variable {q}
theorem Valid.rot (h : q.Valid p i j) : q.t.Valid p j i := ⟨Ne.symm h.1,h.2.2,h.2.1⟩
theorem Valid.distinct (h : q.Valid p i j) (pt : Partition X p) (nl : ∀ x, ¬X x x) :
    q.Distinct := by
  obtain ⟨ij,⟨ab,cd⟩,ac,bd⟩ := h
  change p j q.a q.c at ac
  change p j q.b q.d at bd
  have ne {i : I} {x y} (e : p i x y) : x ≠ y :=
    fun l => nl _ (pt.sub _ _ _ (l ▸ e : p i y y))
  exact ⟨ne ab,ne ac,fun e => ij (pt.unique _ _ _ _ (pt.sym _ ab) (e.symm ▸ bd)),
    fun e => ij (pt.unique _ _ _ _ ab (e.symm ▸ ac)),ne bd,ne cd⟩

theorem Distinct.matching (h : q.Distinct) (x : V) (hx : q.touches x) :
    ∃ a b, (∀ y, q.side x y ↔ y = a) ∧ (∀ y, q.t.side x y ↔ y = b) := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨q.b,q.c,by simp [side,Link,ab,ac,ad], by simp [t,side,Link,ab,ac,ad]⟩
  · exact ⟨q.a,q.d,by simp [side,Link,Ne.symm ab,bc,bd],by simp [t,side,Link,Ne.symm ab,bc,bd]⟩
  · exact ⟨q.d,q.a,by simp [side,Link,Ne.symm ac,Ne.symm bc,cd],
      by simp [t,side,Link,Ne.symm ac,Ne.symm bc,cd]⟩
  · exact ⟨q.c,q.b,by simp [side,Link,Ne.symm ad,Ne.symm bd,Ne.symm cd],
      by simp [t,side,Link,Ne.symm ad,Ne.symm bd,Ne.symm cd]⟩

open Classical
noncomputable def swap (q : Quad V) (p : Paint V I) (i j : I) : Paint V I :=
  fun k x y => if q.support x y then p (Equiv.swap i j k) x y else p k x y

theorem rot_swap (q : Quad V) (p : Paint V I) (i j : I) :
    q.t.swap p j i = q.swap p i j := by
  funext k x y
  simp only [swap,support,tt,Equiv.swap_comm j i,or_comm]
  split_ifs <;> rfl

theorem off {x : V} (h : ¬ q.touches x) (p : Paint V I) (i j k : I) (y : V) :
    q.swap p i j k x y ↔ p k x y := if_neg (fun e => h (q.hits e)) |> Iff.of_eq
theorem other (q : Quad V) (p : Paint V I) {i j k : I} (u : k ≠ i) (v : k ≠ j) :
    q.swap p i j k = p k := by
  funext x y
  simp [swap,Equiv.swap_apply_of_ne_of_ne u v]

theorem Valid.cut (h : q.Valid p i j) (pt : Partition X p) :
    Cut (p i) (q.swap p i j i) q.a q.b q.c q.d := by
  refine ⟨h.2.1.1,h.2.1.2,?_⟩
  intro x y e
  by_cases u : q.support x y
  · rcases u with g|g
    · exact .inr g
    · exact (h.1 (pt.unique i j x y e (q.t.side_of (pt.sym j) h.2.2 g))).elim
  · exact .inl (by simp [swap,u,e])
theorem Valid.add (h : q.Valid p i j) : q.t.Fits (q.swap p i j i) := by
  have f {x y} (s : q.t.side x y) (e : p j x y) : q.swap p i j i x y := by
    have z : q.support x y := Or.inr s
    simp [swap,z,e]
  exact ⟨f (.inl (.inl ⟨rfl,rfl⟩)) h.2.2.1,f (.inr (.inl ⟨rfl,rfl⟩)) h.2.2.2⟩

theorem Valid.two (h : q.Valid p i j) (pt : Partition X p) (nl : ∀ x, ¬X x x)
    (x : V) : Two (q.swap p i j i) x := by
  by_cases hx : q.touches x
  · obtain ⟨a,b,u,v⟩ := (h.distinct pt nl).matching x hx
    have ea := q.side_of (pt.sym _) h.2.1 ((u a).mpr rfl)
    have eb := q.t.side_of (pt.sym _) h.2.2 ((v b).mpr rfl)
    have nb : ¬ p i x b := fun e => h.1 (pt.unique _ _ _ _ e eb)
    obtain ⟨z,k,t⟩ := (pt.deg i x).other ea
    have ez := (t z).mpr (Or.inr rfl)
    have zb : z ≠ b := fun e => nb (e ▸ ez)
    refine ⟨b,z,Ne.symm zb,?_⟩
    intro y
    by_cases w : y = b
    · subst y
      have s : q.support x b := .inr ((v _).mpr rfl)
      simp [swap,s,eb]
    by_cases l : y = a
    · subst y
      have s : q.support x a := .inl ((u _).mpr rfl)
      have n : ¬ p j x a := fun e => h.1 (pt.unique _ _ _ _ ea e)
      simp [swap,s,n,w,Ne.symm k]
    have s : ¬q.support x y := not_or.mpr ⟨mt (u _).mp l,mt (v _).mp w⟩
    simp [swap,s,t,l,w]
  · simpa only [Two,off hx] using pt.deg i x

theorem Valid.partition (h : q.Valid p i j) (pt : Partition X p) (nl : ∀ x, ¬X x x) :
    Partition X (q.swap p i j) := by
  constructor
  · intro k x y e
    by_cases w : q.support x y
    · simp only [swap,if_pos w,if_pos (q.sym w)] at e ⊢
      exact pt.sym _ e
    · have l : ¬q.support y x := fun z => w (q.sym z)
      simp only [swap,if_neg w,if_neg l] at e ⊢
      exact pt.sym _ e
  · intro k x
    by_cases u : k = i
    · subst k
      exact h.two pt nl x
    by_cases v : k = j
    · subst k
      rw [← rot_swap]
      exact h.rot.two pt nl x
    rw [other _ _ u v]
    exact pt.deg k x
  · intro x y
    rw [pt.exactEdges]
    by_cases w : q.support x y
    · simp only [swap,if_pos w]
      exact ⟨fun ⟨k,e⟩ => ⟨Equiv.swap i j k,by simpa⟩,
        fun ⟨_,e⟩ => ⟨_,e⟩⟩
    · simp only [swap,if_neg w]
  · intro k l x y e f
    by_cases w : q.support x y
    · simp only [swap,if_pos w] at e f
      exact (Equiv.swap i j).injective (pt.unique _ _ _ _ e f)
    · simp only [swap,if_neg w] at e f
      exact pt.unique _ _ _ _ e f

theorem Valid.newEdge (h : q.Valid p i j) (pt : Partition X p) {x y}
    (e : q.swap p i j i x y) : p i x y ∨ q.t.side x y := by
  by_cases w : q.support x y
  · simp only [swap,if_pos w,Equiv.swap_apply_left] at e
    rcases w with l|l
    · exact (h.1 (pt.unique _ _ _ _ (q.side_of (pt.sym _) h.2.1 l) e)).elim
    · exact .inr l
  · simp only [swap,if_neg w] at e
    exact .inl e

theorem Valid.absent (h : q.Valid p i j) (pt : Partition X p) {x y}
    (u : q.side x y) : ¬ q.swap p i j i x y := by
  have w : q.support x y := Or.inl u
  simp only [swap,if_pos w,Equiv.swap_apply_left]
  exact fun e => h.1 (pt.unique _ _ _ _ (q.side_of (pt.sym _) h.2.1 u) e)

theorem Valid.closed (h : q.Valid p i j) (pt : Partition X p) {S : Set V}
    (cl : Closed (p i) S) (inc : ∀ x, q.touches x → x ∈ S) :
    Closed (q.swap p i j i) S := by
  intro x hx y e
  rcases h.newEdge pt e with u|u
  · exact cl _ hx _ u
  · exact inc y (q.hits (q.sym (.inr u)))
end Quad

theorem Partition.reg (pt : Partition X p) (nl : ∀ x, ¬X x x) (i : I) : Regular (p i) :=
  ⟨pt.sym i,fun x e => nl x (pt.sub _ _ _ e),pt.deg i⟩
end Grid
