import Grid.Layer
import Grid.Criterion
namespace Grid
variable {U V I J : Type} {X : Graph U} {p : Paint U I} {r : I}

abbrev Palette (I : Type) {J : Type} (j : J) := Option I ⊕ {a : J // a ≠ j}

structure FinitePart (X : Graph U) (p : Paint U I) : Prop where
  loop : ∀ x, ¬X x x
  pt : Partition X p
  conn : ∀ i, Connected (p i)

theorem productLoop {Y : Graph V} (lx : ∀ x, ¬X x x) (ly : ∀ y, ¬Y y y) :
    ∀ z, ¬cart X Y z z :=
  fun _ e => e.elim (fun h => lx _ h.1) (fun h => ly _ h.2)

namespace Cuts
variable (s : Cuts p r) {g : World V J} {j : J} (l : Lines (g.std j) Unit)

def paint : Paint (U × V) (Palette I j) :=
  Sum.elim (s.layer l) (fun a => second U (g.std a.val))

theorem partition (pt : Partition X p) (nl : ∀ x, ¬X x x) :
    Partition (cart X g.X) (s.paint l) := by
  have t := s.layerPart l pt
  have no (a : Option I) (b : {a : J // a ≠ j}) (x y : U × V) (h : s.layer l a x y)
      (k : second U (g.std b.val) x y) : False := by
    rcases t.sub _ _ _ h with ⟨e,_⟩|⟨_,e⟩
    · exact nl _ (k.1 ▸ e : X y.1 y.1)
    · exact b.property (g.part.unique _ _ _ _ k.2 e)
  constructor
  · rintro (a|a)
    · exact t.sym a
    · exact fun _ _ e => ⟨e.1.symm,g.part.sym _ e.2⟩
  · rintro (a|a)
    · exact t.deg a
    · rintro ⟨x,y⟩
      obtain ⟨u,v,n,h⟩ := g.part.deg a.val y
      refine ⟨(x,u),(x,v),fun e => n (congrArg Prod.snd e),?_⟩
      rintro ⟨z,w⟩
      change x = z ∧ g.std a.val y w ↔ _
      simp only [h,Prod.mk.injEq,and_or_left,eq_comm (a := x)]
  · intro x y
    constructor
    · rintro (h|⟨e,u⟩)
      · obtain ⟨a,k⟩ := (t.exactEdges x y).mp (.inl h)
        exact ⟨.inl a,k⟩
      · obtain ⟨a,k⟩ := (g.part.exactEdges _ _).mp u
        by_cases f : a = j
        · subst a
          obtain ⟨a,w⟩ := (t.exactEdges x y).mp (.inr ⟨e,k⟩)
          exact ⟨.inl a,w⟩
        · exact ⟨.inr ⟨a,f⟩,e,k⟩
    · rintro ⟨a|a,h⟩
      · rcases t.sub a x y h with k|⟨e,k⟩
        · exact Or.inl k
        · exact Or.inr ⟨e,g.part.sub _ _ _ k⟩
      · exact Or.inr ⟨h.1,g.part.sub a.val _ _ h.2⟩
  · rintro (a|a) (b|b) x y h k
    · exact congrArg Sum.inl (t.unique _ _ _ _ h k)
    · exact (no a b _ _ h k).elim
    · exact (no b a _ _ k h).elim
    · exact congrArg Sum.inr (Subtype.ext (g.part.unique _ _ _ _ h.2 k.2))

theorem inf (l : Lines (g.std j) Unit) : Infinite V :=
  Infinite.of_injective (l.f ()) (fun _ _ h => (l.inj h).2)

def mixed [Finite U] [Nonempty U] (q : FinitePart X p) : World (U × V) (Palette I j) where
  X := cart X g.X
  loop := productLoop q.loop g.loop
  std := s.paint l
  part := s.partition l q.pt q.loop
  free := by
    haveI := inf l
    rintro ((_|a)|a)
    · exact s.freeB l
    · exact connected_free (s.connA l a q.pt q.loop (q.conn _))
    · exact (g.free a.val).second U

end Cuts
end Grid
