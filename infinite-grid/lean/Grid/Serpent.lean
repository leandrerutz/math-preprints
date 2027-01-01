import Grid.Zig
import Grid.Switch
namespace Grid.Cuts
open Set
variable {U V I : Type} {X : Graph U} {p : Paint U I} {r : I}
variable (s : Cuts p r) {E : Graph V} (l : Lines E Unit)
def A (i : I) := Zig l (s.trail i) (fun x => x = s.b i) (fun x => x = s.a i)
def B := Zig l s.forest s.source s.terminal

theorem portsA (i : I) (pt : Partition X p) :
    Ports (s.trail i) (fun x => x = s.b i) (fun x => x = s.a i) := by
  intro x
  have ab := s.ne i
  by_cases a : x = s.a i
  · subst x
    obtain ⟨z,k,h⟩ := (pt.deg i _).other (s.edge i)
    refine ⟨z,z,fun _ n => (n rfl).elim,?_⟩
    intro y
    simp only [trail,Path,h,Link]
    have : y = z → y ≠ s.b i := fun e => e.symm ▸ k
    tauto
  by_cases b : x = s.b i
  · subst x
    obtain ⟨z,k,h⟩ := (pt.deg i _).other (pt.sym _ (s.edge i))
    refine ⟨z,z,fun n => (n rfl).elim,?_⟩
    intro y
    simp only [trail,Path,h,Link]
    have : y = z → y ≠ s.a i := fun e => e.symm ▸ k
    tauto
  obtain ⟨u,v,n,h⟩ := pt.deg i x
  exact ⟨u,v,fun _ _ => n,fun y => by simp [trail,Path,Link,h,a,b]⟩

theorem portsB : Ports s.forest s.source s.terminal := by
  classical
  intro x
  have witness (a b : I → U) (j : Function.Injective a) :
      ∃ z, (∀ y, (∃ i, x = a i ∧ y = b i) ↔ ¬ (∀ i, a i ≠ x) ∧ y = z) ∧
        (¬ (∀ i, a i ≠ x) → ∃ i, x = a i ∧ z = b i) := by
    by_cases h : ∀ i, a i ≠ x
    · exact ⟨x,fun y => ⟨fun ⟨i,e,_⟩ => (h i e.symm).elim,fun k => (k.1 h).elim⟩,
        fun u => (u h).elim⟩
    have e := h
    push_neg at e
    obtain ⟨i,rfl⟩ := e
    refine ⟨b i,?_,fun _ => ⟨i,rfl,rfl⟩⟩
    intro y
    constructor
    · rintro ⟨k,t,u⟩
      exact ⟨h,u.trans (congrArg b (j t).symm)⟩
    · exact fun t => ⟨i,rfl,t.2⟩
  obtain ⟨a,u,w⟩ := witness s.b s.a s.head
  obtain ⟨b,v,z⟩ := witness s.a s.b s.tail
  refine ⟨a,b,?_,?_⟩
  · intro l m
    obtain ⟨i,ii,ia⟩ := w l
    obtain ⟨j,jj,jb⟩ := z m
    intro eq
    have e := s.rise i
    have f := s.rise j
    rw [← ii,← ia] at e
    rw [← jj,← jb,← eq] at f
    omega
  · intro y
    unfold source terminal
    rw [← u,← v]
    simp only [forest,Link,exists_or,or_comm]

theorem symA (i : I) (pt : Partition X p) : Symmetric (s.trail i) :=
  fun _ _ h => ⟨pt.sym _ h.1,fun v => h.2 v.rev⟩

theorem connA [Finite U] (i : I) (pt : Partition X p) (nl : ∀ x, ¬X x x)
    (conn : Connected (p i)) : Connected (s.A l i) := by
  have path : Connected (s.trail i) := pathConnected (pt.reg nl i) conn (s.edge i)
  rintro ⟨x,y⟩ ⟨z,t⟩
  have h (n : ℤ) : ∃ a, alt (fun u => u = s.b i) (fun u => u = s.a i) a n ∧
      Reach (s.trail i) x a := by
    by_cases k : n % 2 = 0
    · exact ⟨s.b i,by simp [alt,k],path _ _⟩
    · exact ⟨s.a i,by simp [alt,k],path _ _⟩
  exact (Zig.lift l (s.symA _ pt) x h y t).trans (Zig.row _ _ (path _ _))

theorem liftB [Finite U] (x : U) (y t : V) : Reach (s.B l) (x,y) (x,t) := by
  apply Zig.lift l s.forestSym
  intro n
  obtain ⟨⟨a,u,v⟩,⟨b,h,k⟩⟩ := s.ends x
  by_cases q : n % 2 = 0
  · exact ⟨b,by simpa [alt,q],k⟩
  · exact ⟨a,by simpa [alt,q],v⟩

theorem freeB [Finite U] : Free (s.B l) := by
  rintro S f c ⟨x,y⟩ h
  obtain ⟨n,k⟩ := (f.image (fun z => l.pos z.2)).exists_not_mem
  exact k ⟨_,c.keep h (s.liftB l x y (l.f () n)),l.coord _ _⟩
end Grid.Cuts
