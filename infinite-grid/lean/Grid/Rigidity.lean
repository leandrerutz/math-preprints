import Grid.Example
namespace Grid
variable {U V : Type} {X : Graph U} {Y : Graph V} {s : ℕ}

theorem Cycles.degree (h : Cycles X s) (x : U) : Nat.card {y // X x y} = s*2 := by
  classical
  obtain ⟨p,h⟩ := h
  choose a b n e using fun i => h.pt.deg i x
  let f (z : Fin s × Bool) : {y // X x y} :=
    if z.2 then ⟨a z.1,h.pt.sub _ _ _ ((e _ _).mpr (.inl rfl))⟩
    else ⟨b z.1,h.pt.sub _ _ _ ((e _ _).mpr (.inr rfl))⟩
  have t (z) : p z.1 x (f z).val := by
    rcases z with ⟨i,_|_⟩
    · exact (e _ _).mpr (.inr rfl)
    · exact (e _ _).mpr (.inl rfl)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h'
      have k : i = j := h.pt.unique _ _ _ _ (t (i,u)) (h'.symm ▸ t (j,v))
      subst j
      cases u <;> cases v <;> simp [f,n,Ne.symm (n i)] at *
    · rintro ⟨y,k⟩
      obtain ⟨i,q⟩ := (h.pt.exactEdges x y).mp k
      rcases (e i y).mp q with rfl|rfl
      · exact ⟨(i,true),rfl⟩
      · exact ⟨(i,false),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij)]
  simp [Nat.card_eq_fintype_card]

theorem Cycles.connected (h : Cycles X s) (hs : 0 < s) : Connected X := by
  obtain ⟨c,k⟩ := h
  intro x y
  obtain ⟨n,l⟩ := k.conn ⟨0,hs⟩ x y
  exact ⟨n,l.sub (k.pt.sub _)⟩

theorem finiteBijection [Finite U] [Finite V] {f : U → V} (h : Function.Injective f)
    (e : Nat.card U = Nat.card V) : Function.Bijective f := by
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite V
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨h,by simpa only [Nat.card_eq_fintype_card] using e⟩

namespace Example
variable {m r : ℕ} [Finite U] [Finite V]
abbrev Disk (x : Fin 11) := {y // J x y}

theorem triangleDirection {x y z : U × V} (h : cart X Y x y) (k : cart X Y x z)
    (t : cart X Y y z) (nl : ∀ a, ¬X a a) (ml : ∀ b, ¬Y b b) :
    (x.2 = y.2 ↔ x.2 = z.2) := by
  have f {a b} (e : X a b) : a ≠ b := fun u => nl _ (u ▸ e : X b b)
  have g {a b} (e : Y a b) : a ≠ b := fun u => ml _ (u ▸ e : Y b b)
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rcases k with ⟨c,d⟩|⟨c,d⟩
  · exact iff_of_true b d
  · rcases t with ⟨_,u⟩|⟨u,_⟩
    · exact (g d (b.trans u)).elim
    · exact (f a (c.trans u.symm)).elim
  · rcases t with ⟨_,u⟩|⟨u,_⟩
    · exact (g b (d.trans u.symm)).elim
    · exact (f c (a.trans u)).elim
  · exact iff_of_false (g b) (g d)

/-- Factor ranks and orders in any two-factor Cartesian representation,
with the smaller rank first. -/
theorem rigidity (hm : 3 ≤ m) (hr : 0 < r) (le : r ≤ s)
    (u : Cycles X r) (v : Cycles Y s) (e : (Fin m × Fin 11) ≃ U × V)
    (iso : ∀ x y, cart (C m) J x y ↔ cart X Y (e x) (e y)) :
    r = 1 ∧ s = 4 ∧ Nat.card U = m ∧ Nat.card V = 11 := by
  classical
  let a : Fin m := ⟨0,by omega⟩
  let f (x : Fin 11) := e (a,x)
  haveI : Nonempty (Fin m) := ⟨a⟩
  haveI : Nonempty U := ⟨(f 0).1⟩
  haveI : Nonempty V := ⟨(f 0).2⟩
  have total : r+s = 5 := by
    have d := (finite_product (cycle_input m hm) input (by decide) (by decide)).degree (a,0)
    have k := (finite_product u v hr (hr.trans_le le)).degree (e (a,0))
    let l : {z // cart (C m) J (a,0) z} ≃ {z // cart X Y (e (a,0)) z} :=
      e.subtypeEquiv (fun z => iso _ _)
    have := Nat.card_congr l
    omega
  have jn (x y) (h : J x y) : cart X Y (f x) (f y) := (iso _ _).mp (.inr ⟨rfl,h⟩)
  have jinj : Function.Injective f := fun _ _ h => (Prod.mk.inj (e.injective h)).2
  have un := u.choose_spec.loop
  have vn := v.choose_spec.loop
  have direction (x y) (h : J x y) : (f x).1 = (f y).1 ∧ Y (f x).2 (f y).2 := by
    rcases jn _ _ h with ⟨_,k⟩|p
    · exfalso
      have same (z : Disk x) : (f x).2 = (f z.val).2 := by
        obtain ⟨t,xt,yt,zt⟩ := common x y z.val h z.property
        exact (triangleDirection (jn _ _ z.property) (jn _ _ xt) (jn _ _ zt) un vn).mpr
          ((triangleDirection (jn _ _ h) (jn _ _ xt) (jn _ _ yt) un vn).mp k)
      let t (z : Disk x) : {y // X (f x).1 y} := ⟨(f z.val).1,by
        rcases jn _ _ z.property with g|g
        · exact g.1
        · exact (vn _ ((same z) ▸ g.2 : Y (f z.val).2 (f z.val).2)).elim⟩
      have it : Function.Injective t := fun z b h => Subtype.ext (jinj
        (Prod.ext (congrArg Subtype.val h) ((same z).symm.trans (same b))))
      have l := Nat.card_le_card_of_injective t it
      rw [input.degree,u.degree] at l
      omega
    · exact p
  let B (x : Fin 11) (z : Disk x) : {v // Y (f x).2 v} :=
    ⟨(f z.val).2,(direction _ _ z.property).2⟩
  have ij (x) : Function.Injective (B x) := fun y z h => Subtype.ext (jinj
    (Prod.ext ((direction _ _ y.property).1.symm.trans (direction _ _ z.property).1)
      (congrArg Subtype.val h)))
  have count := Nat.card_le_card_of_injective _ (ij 0)
  rw [input.degree,v.degree] at count
  have got : s = 4 := by omega
  have fix (x) : (f x).1 = (f 0).1 :=
    (input.connected (by decide) 0 x).keep (P := fun y => (f y).1 = (f 0).1)
      (fun _ _ h k => (direction _ _ h).1.symm.trans k) rfl
  have onto : Function.Surjective (fun x => (f x).2) := by
    intro b
    apply (v.connected (hr.trans_le le) (f 0).2 b).keep
      (P := fun y => ∃ x, (f x).2 = y) _ ⟨0,rfl⟩
    rintro _ y k ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := (finiteBijection (ij x) (by rw [input.degree,v.degree,got])).2 ⟨y,k⟩
    exact ⟨z.val,congrArg Subtype.val hz⟩
  have inj : Function.Injective (fun x => (f x).2) :=
    fun x y h => jinj (Prod.ext ((fix x).trans (fix y).symm) h)
  have nv : Nat.card V = 11 := by
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨inj,onto⟩)]
    simp [Nat.card_eq_fintype_card]
  refine ⟨by omega,got,?_,nv⟩
  have eq := Nat.card_congr e
  rw [Nat.card_prod,Nat.card_prod,nv] at eq
  have c (n : ℕ) : Nat.card (Fin n) = n := by simp [Nat.card_eq_fintype_card]
  rw [c,c] at eq
  omega
end Example
end Grid
