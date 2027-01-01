import Grid.Core
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
/-! Handshaking on finite subsets of an infinite 2-factor. -/
namespace Grid
open Set
variable {V : Type} {E F : Graph V} {x y a b c d : V} {S : Set V}

def Closed (E : Graph V) (S : Set V) := ∀ x ∈ S, ∀ y, E x y → y ∈ S
def Free (E : Graph V) := ∀ S : Set V, S.Finite → Closed E S → ∀ x, x ∉ S

theorem Closed.keep (h : Closed E S) (hx : x ∈ S) (r : Reach E x y) : y ∈ S :=
  r.keep (P := fun z => z ∈ S) (fun u v e hu => h u hu v e) hx

theorem closedReach (E : Graph V) (x : V) : Closed E {u | Reach E x u} :=
  fun _ h _ e => Reach.trans h (edge e)

structure Regular (E : Graph V) : Prop where
  sym : Symmetric E
  loop : ∀ x, ¬ E x x
  deg : ∀ x, Two E x

theorem Two.other (t : Two E x) (h : E x y) :
    ∃ z, z ≠ y ∧ ∀ u, E x u ↔ u = y ∨ u = z := by
  obtain ⟨a,b,k,p⟩ := t
  rcases (p y).mp h with rfl|rfl
  · exact ⟨b,Ne.symm k,p⟩
  · exact ⟨a,k,fun u => (p u).trans or_comm⟩

theorem Regular.no_single_exit (r : Regular E) (fs : S.Finite)
    (hx : x ∈ S) (hy : y ∉ S) (e : E x y)
    (only : ∀ u ∈ S, ∀ v, E u v → v ∉ S → u = x ∧ v = y) : False := by
  classical
  let G : SimpleGraph S := ⟨fun u v => E u v,fun _ _ h => r.sym h,fun u => r.loop u⟩
  letI : Fintype S := fs.fintype
  let i : S := ⟨x,hx⟩
  obtain ⟨b,k,p⟩ := (r.deg x).other e
  have hb : b ∈ S := by
    by_contra h
    exact k (only x hx b ((p b).mpr (.inr rfl)) h).2
  have hi : G.neighborFinset i = {⟨b,hb⟩} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    change E x v.val ↔ _
    rw [p,Subtype.ext_iff]
    exact or_iff_right (fun he => hy (he ▸ v.property))
  have di : Odd (G.degree i) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,hi,Finset.card_singleton]
    exact ⟨0,rfl⟩
  obtain ⟨j,hj,dj⟩ := G.exists_ne_odd_degree_of_exists_odd_degree i di
  obtain ⟨u,v,ne,t⟩ := r.deg j
  have mem : ∀ z, E j z → z ∈ S := by
    intro z ez
    by_contra h
    exact hj (Subtype.ext (only _ j.property _ ez h).1)
  let l : S := ⟨u,mem u ((t u).mpr (.inl rfl))⟩
  let m : S := ⟨v,mem v ((t v).mpr (.inr rfl))⟩
  have hm : l ≠ m := fun q => ne (congrArg Subtype.val q)
  have he : G.neighborFinset j = {l,m} := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff,Subtype.ext_iff]
    exact t _
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he,Finset.card_pair hm] at dj
  obtain ⟨w,hw⟩ := dj
  omega

def Link (a b x y : V) := x = a ∧ y = b ∨ x = b ∧ y = a
theorem Link.rev (h : Link a b x y) : Link a b y x := by
  rcases h with ⟨i,j⟩|⟨i,j⟩
  · exact .inr ⟨j,i⟩
  · exact .inl ⟨j,i⟩

/-- Only the two designated edges may disappear. -/
structure Cut (E F : Graph V) (a b c d : V) : Prop where
  first : E a b
  second : E c d
  rest : ∀ x y, E x y → F x y ∨ Link a b x y ∨ Link c d x y

theorem Cut.flip (k : Cut E F a b c d) : Cut E F c d a b :=
  ⟨k.second,k.first,fun x y h => (k.rest x y h).imp_right Or.symm⟩
theorem Cut.back (k : Cut E F a b c d) (r : Regular E) : Cut E F b a c d :=
  ⟨r.sym k.first,k.second,fun x y h => (k.rest x y h).imp_right (fun l => l.imp_left Or.symm)⟩

theorem Cut.restore (k : Cut E F a b c d) (r : Regular E) (sep : ¬ Reach E a c)
    (cl : Closed F S) (fin : (S ∩ {v | Reach E a v}).Finite) (ha : a ∈ S) : b ∈ S := by
  by_contra hb
  refine r.no_single_exit fin ⟨ha,self _ _⟩ (fun h => hb h.1) k.first ?_
  intro u hu v e hv
  have t : Reach E a u := hu.2
  have no : v ∉ S := fun h => hv ⟨h,t.trans (edge e)⟩
  rcases k.rest _ _ e with w | (⟨p,q⟩|⟨_,q⟩) | (⟨p,_⟩|⟨p,_⟩)
  · exact (no (cl u hu.1 _ w)).elim
  · exact ⟨p,q⟩
  · exact (no (q.symm ▸ ha)).elim
  · exact (sep (p ▸ t)).elim
  · exact (sep ((p ▸ t : Reach E a d).trans (edge (r.sym k.second)))).elim

theorem Cut.oldClosed (k : Cut E F a b c d) (r : Regular E) (sep : ¬ Reach E a c)
    (cl : Closed F S) (fs : S.Finite) : Closed E S := by
  intro u hu v e
  have bc : ¬ Reach E b c := fun t => sep ((edge k.first).trans t)
  have da : ¬ Reach E d a := fun t => sep (((edge k.second).trans t).rev r.sym)
  rcases k.rest _ _ e with w | (⟨rfl,rfl⟩|⟨rfl,rfl⟩) | (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact cl _ hu _ w
  · exact k.restore r sep cl (fs.inter_of_left _) hu
  · exact (k.back r).restore r bc cl (fs.inter_of_left _) hu
  · exact k.flip.restore r (fun t => sep (t.rev r.sym)) cl (fs.inter_of_left _) hu
  · exact (k.flip.back r).restore r da cl (fs.inter_of_left _) hu

theorem Cut.free (k : Cut E F a b c d) (r : Regular E) (sep : ¬ Reach E a c)
    (f : Free E) : Free F :=
  fun _ fs cl => f _ fs (k.oldClosed r sep cl fs)

theorem Cut.preserve (k : Cut E F a b c d) (r : Regular E) (sep : ¬ Reach E a c)
    (_s : Symmetric F) (fs : S.Finite) (cl : Closed E S) (ha : a ∈ S) :
    Reach F a b := by
  exact k.restore r sep (closedReach _ a)
    (fs.subset (fun _ h => cl.keep ha h.2)) (self _ _)

theorem Cut.merge (k : Cut E F a b c d) (r : Regular E) (sep : ¬ Reach E a c)
    (s : Symmetric F) (fs : S.Finite) (cl : Closed E S) (ha : a ∈ S) (hc : c ∈ S)
    (h : Reach E x y) : Reach F x y := by
  have t := k.preserve r sep s fs cl ha
  have u := k.flip.preserve r (fun e => sep (e.rev r.sym)) s fs cl hc
  apply h.keep (P := fun z => Reach F x z) _ (self _ _)
  intro z w e hz
  apply hz.trans
  rcases k.rest _ _ e with f | (⟨rfl,rfl⟩|⟨rfl,rfl⟩) | (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact edge f
  · exact t
  · exact t.rev s
  · exact u
  · exact u.rev s

/-- Only the component containing a may be finite. Joining it to the component
of c eliminates every finite component. -/
theorem Cut.opening (k : Cut E F a b c d) (r : Regular E) (sep : ¬ Reach E a c)
    (ac : F a c)
    (outside : ∀ U : Set V, U.Finite → Closed E U → c ∉ U)
    (unique : ∀ U : Set V, U.Finite → Closed E U → ∀ x ∈ U, a ∈ U) :
    Free F := by
  intro U f t x h
  have l := k.oldClosed r sep t f
  exact outside U f l (t a (unique U f l x h) _ ac)

end Grid
