import Grid.Limit

/-! Unrooted decompositions, including an arbitrary initial finite constraint. -/
namespace Grid
open Set Cardinal
variable {V I : Type}
def isoSetoid (X : Graph V) (P : Paint V I → Prop) : Setoid {c // Hamilton X c ∧ P c} where
  r c d := Nonempty (Iso X c.val d.val)
  iseqv := ⟨fun _ => ⟨Iso.id _ _⟩,fun ⟨a⟩ => ⟨a.inv⟩,fun ⟨a⟩ ⟨b⟩ => ⟨a.comp b⟩⟩

abbrev Classes (X : Graph V) (P : Paint V I → Prop) := Quotient (isoSetoid X P)

theorem upper [Finite I] [Countable V] (X : Graph V) (P : Paint V I → Prop) :
    #(Classes X P) ≤ 𝔠 := by
  let code : Paint V I → Set (I × V × V) := fun c a => c a.1 a.2.1 a.2.2
  have inj : Function.Injective code := by
    intro c d h
    funext i x y
    exact congrFun h (i,x,y)
  refine mk_quotient_le.trans ((mk_subtype_le _).trans ((mk_le_of_injective inj).trans ?_))
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left (by simp) mk_le_aleph0

theorem stripCount [Countable V] {A : Type} {f : Bits → A × V} (hf : Function.Injective f) :
    𝔠 ≤ #A := by
  have lower := mk_le_of_injective hf
  unfold Bits at lower
  rw [mk_arrow, mk_bool, mk_nat, mk_prod] at lower
  simp only [lift_id, two_power_aleph0] at lower
  let a := max #A ℵ₀
  have bound : #A * #V ≤ a * a :=
    mul_le_mul' (le_max_left _ _) (mk_le_aleph0.trans (le_max_right _ _))
  have ha : ℵ₀ ≤ a := le_max_right _ _
  rw [mul_eq_max ha ha, max_self] at bound
  exact (le_max_iff.mp (lower.trans bound)).resolve_right (not_le_of_gt aleph0_lt_continuum)

variable {g : Scheme V I} [Finite I]
theorem continuum_of_cover (p : Node g) (P : Paint V I → Prop)
    (h : ∀ c, Agree p.c c p.fixed → P c) :
    #(Classes g.X P) = 𝔠 := by
  classical
  haveI : Countable V := countable_univ_iff.mp (by
    apply (countable_iUnion (fun n => (finiteB p n).countable)).mono
    intro x _
    exact mem_iUnion.mpr (g.conn g.root x))
  let D := {c // Hamilton g.X c ∧ P c}
  letI : Setoid D := isoSetoid g.X P
  let w : Bits → D := fun b => ⟨lim p b,limHamilton p b,h _ (limAgree p b 0)⟩
  let q : Bits → Quotient (isoSetoid g.X P) := fun b => ⟦w b⟧
  have rep (b : Bits) : Nonempty (Iso g.X (lim p b) (q b).out.val) :=
    Quotient.exact (show ⟦w b⟧ = ⟦(q b).out⟧ from (q b).out_eq.symm)
  let t (b : Bits) := (rep b).some
  let f : Bits → Classes g.X P × V := fun b => (q b,(t b).f g.root)
  refine le_antisymm (upper _ _) (stripCount (f := f) ?_)
  intro b a eq
  have u : q b = q a := congrArg Prod.fst eq
  have v : (t b).f g.root = (t a).f g.root := congrArg Prod.snd eq
  have k : (q b).out.val = (q a).out.val := congrArg (fun z => z.out.val) u
  have aux {c d : Paint V I} (r : Iso g.X (lim p b) c) (s : Iso g.X (lim p a) d)
      (j : c = d) (l : r.f g.root = s.f g.root) : b = a := by
    subst d
    apply limRooted p (r.comp s.inv)
    exact s.f.symm_apply_eq.mpr l
  exact aux (t b) (t a) k v
end Grid
