import Grid.Consequences
namespace Grid
open Set
variable {U V W A : Type} {F : Graph U} {G : Graph V} {H : Graph W} {s : ℕ}

def Avoid (E : Graph U) (S : Set U) : Graph U := fun x y => E x y ∧ x ∉ S ∧ y ∉ S

/-- After deletion, all but finitely many vertices are in one component. -/
def OneEnded (E : Graph U) := Infinite U ∧ Connected E ∧
  ∀ S : Set U, S.Finite → ∃ T : Set U, T.Finite ∧ S ⊆ T ∧
    ∀ x ∉ T, ∀ y ∉ T, Reach (Avoid E S) x y

theorem Reach.send {E : Graph V} {D : Graph W} {x y : V}
    (k : Reach E x y) (f : V → W) (h : ∀ a b, E a b → D (f a) (f b)) :
    Reach D (f x) (f y) := by
  obtain ⟨_,u⟩ := k
  exact ⟨_,u.map f h⟩

theorem oneEnd [Finite U] [Nonempty U] [Infinite V] [Infinite W]
    (k : Connected F) (e : Connected G) (d : Connected H) (sf : Symmetric F)
    (sg : Symmetric G) (sh : Symmetric H) : OneEnded (cart F (cart G H)) := by
  refine ⟨inferInstance,k.prod (e.prod d),?_⟩
  intro S fs
  let R := Avoid (cart F (cart G H)) S
  let B := (fun x : U × V × W => x.2.1) '' S
  let C := (fun x : U × V × W => x.2.2) '' S
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  have fb : B.Finite := fs.image _
  have fc : C.Finite := fs.image _
  obtain ⟨v,hv⟩ := fb.exists_not_mem
  obtain ⟨w,hw⟩ := fc.exists_not_mem
  have br (a : U) {b} (h : b ∉ B) (c : W) : (a,b,c) ∉ S :=
    fun ht => h ⟨_,ht,rfl⟩
  have cr (a : U) (b : V) {c} (h : c ∉ C) : (a,b,c) ∉ S :=
    fun ht => h ⟨_,ht,rfl⟩
  have bv (a : U) (b : V) {c} (h : c ∉ C) : Reach R (a,b,c) (a,v,c) :=
    (e b v).send (fun y => (a,y,c)) (fun _ _ t =>
      ⟨Or.inr ⟨rfl,Or.inl ⟨t,rfl⟩⟩,cr _ _ h,cr _ _ h⟩)
  have cw (a : U) {b} (h : b ∉ B) (c : W) : Reach R (a,b,c) (a,b,w) :=
    (d c w).send (fun y => (a,b,y)) (fun _ _ t =>
      ⟨Or.inr ⟨rfl,Or.inr ⟨rfl,t⟩⟩,br _ h _,br _ h _⟩)
  let T := (univ : Set U) ×ˢ (B ×ˢ C)
  have path : ∀ x ∉ T, Reach R x (u,v,w) := by
    rintro ⟨a,b,c⟩ out
    have m : Reach R (a,v,w) (u,v,w) := (k a u).send (fun z => (z,v,w))
      (fun _ _ t => ⟨Or.inl ⟨t,rfl⟩,br _ hv _,br _ hv _⟩)
    by_cases q : b ∈ B
    · have h : c ∉ C := fun l => out ⟨mem_univ _,q,l⟩
      exact ((bv a b h).trans (cw a hv c)).trans m
    · exact ((cw a q c).trans (bv a b hw)).trans m
  have sym : Symmetric R := by
    rintro x y ⟨t,a,b⟩
    refine ⟨?_,b,a⟩
    rcases t with ⟨u,v⟩|⟨u,⟨v,t⟩|⟨v,t⟩⟩
    · exact .inl ⟨sf u,v.symm⟩
    · exact .inr ⟨u.symm,Or.inl ⟨sg v,t.symm⟩⟩
    · exact .inr ⟨u.symm,Or.inr ⟨v.symm,sh t⟩⟩
  exact ⟨T,finite_univ.prod (fb.prod fc),fun _ h => ⟨mem_univ _,⟨_,h,rfl⟩,⟨_,h,rfl⟩⟩,
    fun x hx y hy => (path x hx).trans ((path y hy).rev sym)⟩

theorem OneEnded.move {Y : Graph V} (h : OneEnded F) (f : V ≃ U)
    (e : ∀ a b, Y a b ↔ F (f a) (f b)) : OneEnded Y := by
  have tr : ∀ a b, F a b → Y (f.symm a) (f.symm b) := fun a b u => (e _ _).mpr (by simpa)
  haveI := h.1
  refine ⟨Infinite.of_injective _ f.symm.injective,?_,?_⟩
  · intro x y
    simpa using (h.2.1 (f x) (f y)).send f.symm tr
  intro S fs
  obtain ⟨T,ft,inc,t⟩ := h.2.2 _ (fs.image f)
  refine ⟨f ⁻¹' T,ft.preimage (f.injective.injOn _),fun x hx => inc ⟨_,hx,rfl⟩,?_⟩
  intro x hx y hy
  have p := (t (f x) hx (f y) hy).send f.symm (D := Avoid Y S)
    (fun a b k => ⟨tr _ _ k.1,fun v => k.2.1 ⟨_,v,f.apply_symm_apply a⟩,
      fun v => k.2.2 ⟨_,v,f.apply_symm_apply b⟩⟩)
  simpa using p
end Grid
