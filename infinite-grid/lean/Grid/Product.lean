import Grid.Factors
import Grid.World
namespace Grid
variable {U V I J : Type} {E : Graph U} {F : Graph V}

def cart (E : Graph U) (F : Graph V) : Graph (U × V) :=
  fun x y => (E x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ F x.2 y.2)
def first (E : Graph U) (V : Type) : Graph (U × V) :=
  fun x y => E x.1 y.1 ∧ x.2 = y.2
def second (U : Type) (F : Graph V) : Graph (U × V) :=
  fun x y => x.1 = y.1 ∧ F x.2 y.2

theorem Connected.prod (e : Connected E) (f : Connected F) : Connected (cart E F) := by
  rintro ⟨x,y⟩ ⟨z,t⟩
  obtain ⟨_,u⟩ := e x z
  obtain ⟨_,v⟩ := f y t
  exact ⟨_,(u.map (fun a => (a,y)) (D := cart E F) (fun _ _ h => .inl ⟨h,rfl⟩)).join
    (v.map (fun b => (z,b)) (fun _ _ h => .inr ⟨rfl,h⟩))⟩

theorem Free.first (h : Free E) (V : Type) : Free (Grid.first E V) := by
  rintro S fs cl ⟨x,y⟩ e
  apply h _ (fs.image Prod.fst) _ x (Set.mem_image_of_mem Prod.fst e)
  rintro _ ⟨⟨a,b⟩,s,rfl⟩ z l
  exact ⟨(z,b),cl _ s _ ⟨l,rfl⟩,rfl⟩

theorem Free.second (h : Free F) (U : Type) : Free (Grid.second U F) := by
  rintro S fs cl ⟨x,y⟩ e
  apply h _ (fs.image Prod.snd) _ y (Set.mem_image_of_mem Prod.snd e)
  rintro _ ⟨⟨a,b⟩,s,rfl⟩ z l
  exact ⟨(a,z),cl _ s _ ⟨rfl,l⟩,rfl⟩

namespace World
variable (w : World U I) (v : World V J)
def product : World (U × V) (I ⊕ J) where
  X := cart w.X v.X
  loop := fun x e => e.elim (fun h => w.loop _ h.1) (fun h => v.loop _ h.2)
  std := Sum.elim (fun i => first (w.std i) V) (fun j => second U (v.std j))
  part := by
    constructor
    · rintro (i|j) x y h
      · exact ⟨w.part.sym i h.1,h.2.symm⟩
      · exact ⟨h.1.symm,v.part.sym j h.2⟩
    · rintro (i|j) ⟨x,y⟩
      · obtain ⟨a,b,n,k⟩ := w.part.deg i x
        refine ⟨(a,y),(b,y),fun e => n (congrArg Prod.fst e),?_⟩
        rintro ⟨z,t⟩
        change w.std i x z ∧ y = t ↔ _
        simp only [k, Prod.mk.injEq,or_and_right,eq_comm (a := y)]
      · obtain ⟨a,b,n,k⟩ := v.part.deg j y
        refine ⟨(x,a),(x,b),fun e => n (congrArg Prod.snd e),?_⟩
        rintro ⟨z,t⟩
        change x = z ∧ v.std j y t ↔ _
        simp only [k, Prod.mk.injEq,and_or_left,eq_comm (a := x)]
    · intro x y
      constructor
      · rintro (⟨e,h⟩|⟨h,e⟩)
        · obtain ⟨i,k⟩ := (w.part.exactEdges _ _).mp e
          exact ⟨.inl i,k,h⟩
        · obtain ⟨j,k⟩ := (v.part.exactEdges _ _).mp e
          exact ⟨.inr j,h,k⟩
      · rintro ⟨i|j,h⟩
        · exact .inl ⟨w.part.sub i _ _ h.1,h.2⟩
        · exact .inr ⟨h.1,v.part.sub j _ _ h.2⟩
    · rintro (i|j) (a|b) x y h k
      · exact congrArg Sum.inl (w.part.unique _ _ _ _ h.1 k.1)
      · exact ((w.part.reg w.loop i).loop _ (k.1 ▸ h.1 : w.std i y.1 y.1)).elim
      · exact ((w.part.reg w.loop a).loop _ (h.1 ▸ k.1 : w.std a y.1 y.1)).elim
      · exact congrArg Sum.inr (v.part.unique _ _ _ _ h.2 k.2)
  free := by
    rintro (i|j)
    · exact (w.free i).first V
    · exact (v.free j).second U

theorem conn {i : I} (e : Connected (w.std i)) : Connected w.X := by
  intro a b
  obtain ⟨n,h⟩ := e a b
  exact ⟨_,h.sub (w.part.sub i)⟩

variable {w v} {D : Type} {i : I} {j : J}
def rows (l : Lines (w.std i) D) (b : Lines (v.std j) Unit) :
    Plane (w.product v) (.inl i) D where
  j := .inr j
  ne := by simp
  f := fun d x y => (l.f d x,b.f () y)
  inj := fun h =>
    ⟨(l.inj (congrArg Prod.fst h)).1,(l.inj (congrArg Prod.fst h)).2,(b.inj (congrArg Prod.snd h)).2⟩
  onto := by
    rintro ⟨a,c⟩
    obtain ⟨d,x,rfl⟩ := l.onto a
    obtain ⟨_,y,rfl⟩ := b.onto c
    exact ⟨d,x,y,rfl⟩
  row := by
    rintro d x y ⟨u,z⟩
    change w.std i (l.f d x) u ∧ b.f () y = z ↔ _
    simp only [l.adj,Prod.mk.injEq,or_and_right,eq_comm (a := z)]
  col := by
    rintro d x y ⟨u,z⟩
    change l.f d x = u ∧ v.std j (b.f () y) z ↔ _
    simp only [b.adj,Prod.mk.injEq,and_or_left,eq_comm (a := u)]

def cols (l : Lines (v.std j) Unit) (b : Lines (w.std i) Unit) :
    Plane (w.product v) (.inr j) Unit where
  j := .inl i
  ne := by simp
  f := fun _ x y => (b.f () y,l.f () x)
  inj := fun h =>
    ⟨rfl,(l.inj (congrArg Prod.snd h)).2,(b.inj (congrArg Prod.fst h)).2⟩
  onto := by
    rintro ⟨a,c⟩
    obtain ⟨_,x,rfl⟩ := l.onto c
    obtain ⟨_,y,rfl⟩ := b.onto a
    exact ⟨(),x,y,rfl⟩
  row := by
    rintro d x y ⟨u,z⟩
    change b.f () y = u ∧ v.std j (l.f () x) z ↔ _
    simp only [l.adj,Prod.mk.injEq,and_or_left,eq_comm (a := u)]
  col := by
    rintro d x y ⟨u,z⟩
    change w.std i (b.f () y) u ∧ l.f () x = z ↔ _
    simp only [b.adj,Prod.mk.injEq,or_and_right,eq_comm (a := z)]
end World
end Grid
