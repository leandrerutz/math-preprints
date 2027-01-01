import Grid.Ends
import Grid.Rigidity
namespace Grid
open Set
abbrev Zvec (n : ℕ) := Fin n → ℤ
variable {n : ℕ}
def basis (i : Fin n) : Zvec n := fun j => if j = i then 1 else 0
def UnitStep (x y : Zvec n) := ∃ i : Fin n, y = x + basis i
def standard (n : ℕ) : Graph (Zvec n) := fun x y => UnitStep x y ∨ UnitStep y x

def headTail (n : ℕ) : Zvec (n+1) ≃ ℤ × Zvec n where
  toFun x := (x 0,fun j => x j.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv := by
    intro x
    funext j
    cases j using Fin.cases <;> simp
  right_inv := by rintro ⟨x,y⟩;simp

theorem unitSplit (x y : Zvec (n+1)) :
    UnitStep x y ↔
    (y 0 = x 0 + 1 ∧ (headTail n x).2 = (headTail n y).2) ∨
    (x 0 = y 0 ∧ UnitStep (headTail n x).2 (headTail n y).2) := by
  change _ ↔ (y 0 = x 0 + 1 ∧ (fun j : Fin n => x j.succ) = fun j => y j.succ) ∨
    (x 0 = y 0 ∧ UnitStep (fun j => x j.succ) (fun j => y j.succ))
  unfold UnitStep
  rw [Fin.exists_fin_succ]
  have eq {m : ℕ} (a b : Zvec m) : a = b ↔ ∀ i, a i = b i := ⟨congrFun,funext⟩
  simp only [eq,Pi.add_apply,Fin.forall_fin_succ,basis]
  simp [eq_comm,and_comm,exists_and_left,exists_and_right]
  have ns : ∀ i : Fin n, i.succ ≠ 0 := fun i h => by have := congrArg Fin.val h; simp at this
  simp only [ns,if_false,add_zero,exists_and_left,eq_comm (a := y 0) (b := x 0)]
  have e : (∀ i : Fin n, y i.succ = x i.succ) ↔ ∀ i : Fin n, x i.succ = y i.succ :=
    forall_congr' (fun _ => eq_comm)
  rw [e]

theorem standard_split (x y : Zvec (n+1)) :
    standard _ x y ↔ cart P (standard n) (headTail n x) (headTail n y) := by
  change (UnitStep x y ∨ UnitStep y x) ↔
    (Step (x 0) (y 0) ∧ (headTail n x).2 = (headTail n y).2) ∨
    (x 0 = y 0 ∧ standard n (headTail n x).2 (headTail n y).2)
  rw [unitSplit,unitSplit]
  have e : y 0 = x 0-1 ↔ x 0 = y 0+1 := by omega
  unfold Step standard
  rw [e,eq_comm (a := y 0) (b := x 0),eq_comm (a := (headTail n y).2) (b := (headTail n x).2)]
  tauto

theorem coords (n : ℕ) : ∃ f : Zvec (n+1) ≃ (lattice (n+1)).1,
    ∀ x y, standard _ x y ↔ (lattice (n+1)).2 (f x) (f y) := by
  induction n with
  | zero =>
    let e : Zvec 1 ≃ ℤ := ⟨fun x => x 0,fun a _ => a,fun x => by
      funext i; rw [Subsingleton.elim i 0],fun _ => rfl⟩
    refine ⟨e,?_⟩
    intro x y
    change standard _ x y ↔ Step (x 0) (y 0)
    rw [standard_split]
    have n : ∀ u v, ¬standard 0 u v := by
      rintro u v (⟨i,_⟩|⟨i,_⟩) <;> exact Fin.elim0 i
    simp [cart,n,headTail,P,Subsingleton.elim (α := Zvec 0)]
    exact fun _ => Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨(headTail _).trans ((Equiv.refl ℤ).prodCongr f),?_⟩
    intro x y
    rw [standard_split]
    change _ ↔ cart P (lattice (n+1)).2
      ((headTail _ x).1,f (headTail _ x).2) ((headTail _ y).1,f (headTail _ y).2)
    simp only [cart,h,f.injective.eq_iff]

variable {A : Type} [AddCommGroup A]

def cayley (S : Set A) : Graph A := fun x y => ∃ a ∈ S, y = x+a ∨ x = y+a
def steps (S : Set A) (d : ℕ) : Set (A × Zvec d) :=
  {u | (u.1 ∈ S ∧ u.2 = 0) ∨ (u.1 = 0 ∧ ∃ i, u.2 = basis i)}

theorem steps_eq (S : Set A) (d : ℕ) :
    cayley (steps S d) = cart (cayley S) (standard d) := by
  funext x y
  apply propext
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  constructor
  · rintro ⟨⟨t,z⟩,h,k⟩
    change (t ∈ S ∧ z = 0) ∨ (t = 0 ∧ ∃ i, z = basis i) at h
    simp only [Prod.mk_add_mk,Prod.mk.injEq] at k
    rcases h with ⟨s,rfl⟩|⟨rfl,i,rfl⟩
    · simp only [add_zero] at k
      rcases k with ⟨e,u⟩|⟨e,u⟩
      · exact Or.inl ⟨⟨t,s,.inl e⟩,u.symm⟩
      · exact Or.inl ⟨⟨t,s,.inr e⟩,u⟩
    · simp only [add_zero] at k
      rcases k with ⟨e,u⟩|⟨e,u⟩
      · exact Or.inr ⟨e.symm,Or.inl ⟨i,u⟩⟩
      · exact Or.inr ⟨e,Or.inr ⟨i,u⟩⟩
  · intro h
    change ((∃ t ∈ S, y = x+t ∨ x = y+t) ∧ a=b) ∨
      (x=y ∧ (UnitStep a b ∨ UnitStep b a)) at h
    rcases h with ⟨⟨t,s,e⟩,rfl⟩|⟨rfl,⟨i,h⟩|⟨i,h⟩⟩
    · exact ⟨(t,0),Or.inl ⟨s,rfl⟩,by simpa using e⟩
    · exact ⟨(0,basis i),Or.inr ⟨rfl,i,rfl⟩,Or.inl (by simp [h])⟩
    · exact ⟨(0,basis i),Or.inr ⟨rfl,i,rfl⟩,Or.inr (by simp [h])⟩
theorem fromRays {V : Type} {E : Graph V} {p : ℕ} (h : Rays E p) (e : 0 < p) :
    Connected E ∧ Symmetric E := by
  obtain ⟨w,rfl,l⟩ := h.world
  refine ⟨w.conn ((l ⟨0,e⟩).some.connected),?_⟩
  intro x y k
  obtain ⟨i,a⟩ := (w.part.exactEdges _ _).mp k
  exact w.part.sub _ _ _ (w.part.sym i a)

/-- Section 6, for ordinary integer vectors and the actual coordinate generators.
The simple-graph formulation does not require the redundant-step exclusion. -/
theorem cayley_application [Finite A] {S : Set A} {s : ℕ} (hs : 0 < s) (c : Cycles (cayley S) s)
    (d : ℕ) (hd : 2 ≤ d) :
    Continuum (cayley (steps S d)) (s+d) ∧ OneEnded (cayley (steps S d)) := by
  rw [steps_eq]
  match d with
  | 0 | 1 => omega
  | n+2 =>
    obtain ⟨b,hb⟩ := coords n
    let l := lattice (n+1)
    let e : Zvec (n+2) ≃ ℤ × l.1 := (headTail _).trans ((Equiv.refl ℤ).prodCongr b)
    have h (x y) : standard (n+2) x y ↔ cart P l.2 (e x) (e y) := by
      rw [standard_split]
      change _ ↔ cart P (lattice (n+1)).2
        ((headTail _ x).1,b (headTail _ x).2) ((headTail _ y).1,b (headTail _ y).2)
      simp only [cart,hb,b.injective.eq_iff]
    let f := (Equiv.refl A).prodCongr e
    have m (x y) : cart (cayley S) (standard (n+2)) x y ↔
        cart (cayley S) (cart P l.2) (f x) (f y) := by
      simp only [cart,f,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.refl_apply,
        e.injective.eq_iff,h]
    have ray := lattice_rays n
    haveI : Infinite l.1 := (ray.size (Nat.succ_pos n)).1
    haveI : Countable l.1 := (ray.size (Nat.succ_pos n)).2
    haveI : Infinite (A × Zvec (n+2)) := Infinite.of_injective _ f.symm.injective
    haveI : Countable (A × Zvec (n+2)) :=
      Set.countable_univ_iff.mp ((Set.countable_range f.symm).mono (by
        intro x _
        exact ⟨f x,f.symm_apply_apply _⟩))
    obtain ⟨pc,ps⟩ := fromRays integer_ray (by decide)
    obtain ⟨lc,ls⟩ := fromRays ray (Nat.succ_pos n)
    have one := oneEnd (c.connected hs) pc lc (asGraph c).symm ps ls
    refine ⟨?_,one.move f m⟩
    rw [show s + (n+2) = s+1+(n+1) by omega]
    apply mixedVia hs (by decide : 0 < 1) (Nat.succ_pos n) c integer_ray ray
      (f.trans (Equiv.prodAssoc A ℤ _).symm)
    intro x y
    rw [m]
    have assoc (u v : A × ℤ × l.1) : cart (cayley S) (cart P l.2) u v ↔
        cart (cart (cayley S) P) l.2 ((Equiv.prodAssoc _ _ _).symm u)
          ((Equiv.prodAssoc _ _ _).symm v) := by
      rcases u with ⟨a,b,c⟩
      rcases v with ⟨p,q,r⟩
      simp only [cart,Equiv.prodAssoc_symm_apply,Prod.mk.injEq]
      tauto
    exact assoc (f x) (f y)
end Grid
