import Grid.Main

namespace Grid
variable {U V : Type} {F : Graph U} {s : ℕ}

def C (n : ℕ) : Graph (Fin n) := fun x y =>
  x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
    (x.val = 0 ∧ y.val+1 = n) ∨ (y.val = 0 ∧ x.val+1 = n)

theorem cycle_connected (n : ℕ) (hn : 3 ≤ n) : Connected (C n) := by
  let z : Fin n := ⟨0,by omega⟩
  have t (x : Fin n) : Reach (C n) z x := by
    rcases x with ⟨x,h⟩
    induction x with
    | zero => exact self _ _
    | succ x ih =>
      exact (ih (by omega)).trans (edge (Or.inl rfl))
  have sym : Symmetric (C n) := by intro x y;unfold C;tauto
  exact fun x y => ((t x).rev sym).trans (t y)

theorem cycle_input (n : ℕ) (hn : 3 ≤ n) : Cycles (C n) 1 := by
  have sym : Symmetric (C n) := by intro x y;unfold C;tauto
  refine ⟨fun _ => C n,fun x => by unfold C;omega,⟨fun _ => sym,?_,?_,?_⟩,
    fun _ => cycle_connected n hn⟩
  · intro _ x
    let a : Fin n := ⟨if x.val = 0 then n-1 else x.val-1,by split <;> omega⟩
    let b : Fin n := ⟨if x.val+1 = n then 0 else x.val+1,by split <;> omega⟩
    refine ⟨a,b,?_,?_⟩
    · simp only [a,b,Ne,Fin.mk.injEq];split_ifs <;> omega
    · intro z
      simp only [C,Fin.ext_iff,a,b]
      split_ifs <;> omega
  · exact fun _ _ => ⟨fun e => ⟨0,e⟩,fun e => e.choose_spec⟩
  · exact fun i j _ _ _ _ => Subsingleton.elim i j

/-- All cycle lengths, including the odd lengths. -/
theorem cycle_grid (n : ℕ) (hn : 3 ≤ n) : Continuum (cart (C n) L) 3 := by
  haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact infinite_grid (by decide : 0 < 1) (cycle_input n hn)

theorem three_rays (n : ℕ) (hn : 3 ≤ n) : Rays (cart (C n) L) 3 :=
  (cycle_grid n hn).exists

theorem Rays.product {G : Graph U} {H : Graph V} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (a : Rays G p) (b : Rays H q) : Continuum (cart G H) (p+q) := by
  haveI := (a.size hp).1
  haveI := (a.size hp).2
  haveI := (b.size hq).1
  haveI := (b.size hq).2
  obtain ⟨w,rfl,e⟩ := a.world
  obtain ⟨v,rfl,t⟩ := b.world
  have h : Criterion w ⟨0,hp⟩ := ⟨e _,fun i => (e i).some.connected.joined⟩
  have m := World.product_criterion ⟨0,hq⟩ h t
  exact (w.product v).transfer m (Equiv.refl _) (fun _ _ => Iff.rfl) (by simp)

def lattice : ℕ → Σ T : Type, Graph T
  | 0 => ⟨Unit,fun _ _ => False⟩
  | 1 => ⟨ℤ,P⟩
  | n+2 => ⟨ℤ × (lattice (n+1)).1,cart P (lattice (n+1)).2⟩

theorem lattice_rays (n : ℕ) : Rays (lattice (n+1)).2 (n+1) := by
  induction n with
  | zero => exact integer_ray
  | succ n ih =>
    have t := (Rays.product (by decide : 0 < 1) (Nat.succ_pos n) integer_ray ih).exists
    rw [show 1+(n+1) = n+1+1 by omega] at t
    exact t

/-- Corollary 6.1 for standard integer lattices in all dimensions at least two. -/
theorem lattice_product [Finite U] [Nonempty U] (hs : 0 < s) (a : Cycles F s)
    (d : ℕ) (hd : 2 ≤ d) : Continuum (cart F (lattice d).2) (s+d) := by
  match d with
  | 0 | 1 => omega
  | n+2 =>
    have ray := lattice_rays n
    haveI := (ray.size (Nat.succ_pos n)).1
    haveI := (ray.size (Nat.succ_pos n)).2
    rw [show s + (n+2) = s+1+(n+1) by omega]
    change Continuum (cart F (cart P (lattice (n+1)).2)) _
    apply mixedVia hs (by decide : 0 < 1) (Nat.succ_pos n) a integer_ray ray
      (Equiv.prodAssoc U ℤ _).symm
    rintro ⟨x,y,z⟩ ⟨a,b,c⟩
    simp only [cart,Equiv.prodAssoc_symm_apply,Prod.mk.injEq]
    tauto
end Grid
