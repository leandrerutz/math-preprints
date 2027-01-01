import Grid.Connect
import Grid.Selection
import Grid.Transport

/-!
Theorems 1.1 and 1.2. Graphs are undirected loop-free adjacency relations.
All three palettes have positive finite size. The count is taken after
quotienting by simultaneous vertex automorphisms and colour permutations.
-/
namespace Grid
variable {U V W Z : Type} {F : Graph U} {G : Graph V} {H : Graph W} {s p q : ℕ}

def Cycles (F : Graph U) (s : ℕ) :=
  ∃ c : Paint U (Fin s), FinitePart F c

def Rays (G : Graph V) (p : ℕ) :=
  ∃ c : Paint V (Fin p), Partition G c ∧ ∀ i, DoubleRay (c i)

theorem Rays.world (a : Rays G p) :
    ∃ w : World V (Fin p), w.X = G ∧ ∀ i, DoubleRay (w.std i) := by
  obtain ⟨c,k,t⟩ := a
  refine ⟨⟨G,?_,c,k,fun i => (t i).some.free⟩,rfl,t⟩
  intro x e
  obtain ⟨i,u⟩ := (k.exactEdges _ _).mp e
  exact (t i).some.regular.loop x u

theorem Rays.size (hp : 0 < p) (a : Rays G p) : Infinite V ∧ Countable V := by
  obtain ⟨g,_,t⟩ := a.world
  obtain ⟨l⟩ := t ⟨0,hp⟩
  exact ⟨Cuts.inf l, Set.countable_univ_iff.mp
    ((Set.countable_range (l.f ())).mono (show Set.univ ⊆ Set.range (l.f ()) from
      fun x _ => ⟨l.pos x,(l.point x).symm⟩))⟩

theorem Cycles.choose [Finite U] [Nonempty U] (hp : 0 < s) (a : Cycles F s) :
    ∃ c : Paint U (Option (Fin (s-1))), FinitePart F c ∧ Nonempty (Cuts c none) := by
  classical
  obtain ⟨c,h⟩ := a
  let e : Option (Fin (s-1)) ≃ Fin s := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin,Fintype.card_option];omega)
  let d := pull (Equiv.refl U) e c
  have t : Hamilton F d := Hamilton.pullback (X := F) (c := c) ⟨h.pt,h.conn⟩ _ _ (fun _ _ => Iff.rfl)
  obtain ⟨o⟩ := (t.1.reg h.loop none).order (t.2 none)
  exact ⟨d,⟨h.loop,t.1,t.2⟩,selection t.1 h.loop o⟩

theorem mixedVia [Finite U] [Nonempty U] [Infinite Z] [Countable Z]
    (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (a : Cycles F s) (b : Rays G p) (c : Rays H q)
    {Y : Graph Z} (f : Z ≃ ((U × V) × W))
    (hf : ∀ x y, Y x y ↔ cart (cart F G) H (f x) (f y)) :
    Continuum Y (s+p+q) := by
  classical
  obtain ⟨d,part,⟨cuts⟩⟩ := a.choose hs
  obtain ⟨g,rfl,t⟩ := b.world
  obtain ⟨h,rfl,u⟩ := c.world
  let j : Fin p := ⟨0,hp⟩
  obtain ⟨l⟩ := t j
  have ready := cuts.criterion l part t
  have many := World.product_criterion ⟨0,hq⟩ ready u
  apply World.transfer _ many f hf
  unfold Palette
  have n : Fintype.card {a : Fin p // a ≠ j} = p-1 := by
    simp
  simp only [Fintype.card_sum,Fintype.card_option,n,Fintype.card_fin]
  omega

/-- Theorem 1.2. -/
theorem infinite_product [Finite U] [Nonempty U] (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (a : Cycles F s) (b : Rays G p) (c : Rays H q) :
    Continuum (cart (cart F G) H) (s+p+q) := by
  haveI := (b.size hp).1
  haveI := (b.size hp).2
  haveI := (c.size hq).1
  haveI := (c.size hq).2
  exact mixedVia hs hp hq a b c (Equiv.refl _) (fun _ _ => Iff.rfl)

def P : Graph ℤ := Step
def L : Graph (ℤ × ℤ) := cart P P

theorem integer_ray : Rays P 1 := by
  let l : Lines P Unit := ⟨fun _ n => n,fun h => ⟨rfl,h⟩,fun x => ⟨(),x,rfl⟩,fun _ _ _ => Iff.rfl⟩
  exact ⟨fun _ => P,⟨fun _ => l.regular.sym,fun _ => l.regular.deg,
    fun _ _ => ⟨fun h => ⟨0,h⟩,fun h => h.choose_spec⟩,fun i j _ _ _ _ => Subsingleton.elim i j⟩,
    fun _ => ⟨l⟩⟩

/-- Theorem 1.1 with the unlabelled multiplicity. -/
theorem infinite_grid [Finite U] [Nonempty U] (hs : 0 < s) (a : Cycles F s) :
    Continuum (cart F L) (s+2) := by
  apply mixedVia hs (by decide : 0 < 1) (by decide : 0 < 1) a integer_ray integer_ray
    (Equiv.prodAssoc U ℤ ℤ).symm
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩
  simp only [L,cart,Equiv.prodAssoc_symm_apply,Prod.mk.injEq]
  tauto

theorem grid_existence [Finite U] [Nonempty U] (hs : 0 < s) (a : Cycles F s) :
    Rays (cart F L) (s+2) := (infinite_grid hs a).exists
end Grid
