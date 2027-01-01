import Grid.Tree

/-! The covering lemma for an atlas whose component graph is connected by
arbitrarily fresh red separators. -/
namespace Grid
open Set
namespace Plane
variable {V D I : Type} {w : World V I} {i : I} (g : Plane w i D)
set_option maxHeartbeats 1500000

theorem cover (o : D) (connected : ∀ d, Reach g.CanJoin o d) : w.Cover i := by
  intro p hp W fw
  obtain ⟨S,fs,ag⟩ := hp.edit
  obtain ⟨t⟩ := Span.existsSpan o connected ((fs.union fw).image g.idx)
  obtain ⟨c,B,ok,hist,same,agree,b⟩ := g.reserve p hp W fw t.fe (fun e he => (t.good e he).2.2)
  obtain ⟨T,ft,edit⟩ := ok.edit
  have fq : ∀ a ∈ B, {x | a.q.touches x}.Finite :=
    fun a _ => (((finite_singleton a.q.d).insert a.q.c).insert a.q.b).insert a.q.a
  have fk := ((fs.union fw).union ft).union (b.fin.biUnion fq)
  obtain ⟨M,hm,xbound⟩ := boundFinite fk g.pos
  obtain ⟨N,hn,ybound⟩ := boundFinite fk g.lev
  let r : Strip t.S := ⟨⟨o,t.start⟩,N+2,M,by omega,hm⟩
  let f : t.S → ℤ → ℤ → V := fun d => g.f d.val
  have small : ∀ u ∈ ((S ∪ W) ∪ T) ∪ ⋃ a ∈ B, {x | a.q.touches x},
      r.Small (g.pos u) (g.lev u) := by
    intro u hu
    have := ybound u hu
    have := xbound u hu
    simp only [Strip.Small,Strip.low,Strip.top,r]
    omega
  have inc : S ∪ W ⊆ Region f r.Small := by
    intro x h
    exact ⟨⟨_,t.hit (mem_image_of_mem g.idx h)⟩,_,_,g.point x,small _ (.inl (.inl h))⟩
  have both (a : B) : a.val.src ∈ t.S ∧ a.val.dst ∈ t.S :=
    ((t.good _ (b.only _ a.property)).imp_right fun z => z.1)
  let src : B → t.S := fun a => ⟨_,(both a).1⟩
  let dst : B → t.S := fun a => ⟨_,(both a).2⟩
  have memQ (a : B) (x : V) (h : a.val.q.touches x) : r.Small (g.pos x) (g.lev x) :=
    small x (.inr (mem_biUnion a.property h))
  have miss (a z : B) (n : a ≠ z) (x : V) (h : g.lev x ∈ a.val.H)
      (k : z.val.q.touches x) : False :=
    Set.disjoint_left.mp (b.disj _ a.property _ z.property (fun e => n (Subtype.ext e))) h
      (z.val.touched _ k)
  have st : ∀ d x y u, (¬r.Small x y ∨ u ∉ Region f r.Small) →
      (c i (f d x y) u ↔ u = f d (x-1) y ∨ u = f d (x+1) y) := by
    intro d x y u e
    rw [← same,← show w.std i (f d x y) u ↔ _ from g.row d.val x y u]
    rcases e with e|e
    · have h : f d x y ∉ S := by
        intro h
        have v := small _ (.inl (.inl (.inl h)))
        exact e (by simpa only [f,coord,height] using v)
      exact (ag _ h _ _).symm
    · have h : u ∉ S := fun k => e (inc (.inl k))
      exact ⟨fun l => w.part.sym i ((ag _ h _ _).mpr (hp.pt.sym i l)),
        fun l => hp.pt.sym i ((ag _ h _ _).mp (w.part.sym i l))⟩
  have aux : ∀ d x y u, (x < -r.M ∨ r.M < x) →
      (c g.j (f d x y) u ↔ u = f d x (y-1) ∨ u = f d x (y+1)) := by
    intro d x y u e
    have h : f d x y ∉ T := by
      intro h
      have l := (small _ (.inl (.inr h))).2.2
      simp only [f,coord,r] at l e
      omega
    exact (edit _ h _ _).symm.trans (g.col _ _ _ _)
  have tree : ∀ P : t.S → Prop, P r.root → (∀ a, P (src a) ↔ P (dst a)) → ∀ d, P d := by
    intro P h l d
    let R : D → Prop := fun u => ∀ h : u ∈ t.S, P ⟨u,h⟩
    have link (a : D × D) (ha : a ∈ t.E) : R a.1 ↔ R a.2 := by
      obtain ⟨u,k,rfl⟩ := b.all _ ha
      let z : B := ⟨u,k⟩
      exact ⟨fun j _ => (l z).mp (j (both z).1),fun j _ => (l z).mpr (j (both z).2)⟩
    exact t.tree R (fun _ => h) link d d.property d.property
  haveI := t.fs.to_subtype
  haveI := b.fin.to_subtype
  let L : Layout V t.S I B := {
    w := r
    X := w.X
    loop := w.loop
    p := c
    part := ok.pt
    free := ok.free
    W := W
    i := i
    j := g.j
    ne := g.ne
    f := f
    inj := fun e => (g.inj e).imp_left Subtype.ext
    small := fun _ h => inc (.inr h)
    std := st
    aux := aux
    Q := fun a => a.val.q
    red := fun a => a.val.red
    diff := fun a => a.val.ne
    valid := fun a => (b.live _ a.property).1
    avoid := fun a => a.val.avoid
    separate := fun a z n x h => miss a z n x (a.val.touched _ h)
    reserved := by
      intro a x h
      have l : g.idx x ∈ t.S := by
        rcases a.val.endpts _ h with k|k
        · exact k.symm ▸ (both a).1
        · exact k.symm ▸ (both a).2
      exact ⟨⟨_,l⟩,_,_,g.point x,memQ _ _ h⟩
    guard := fun a => a.val.G
    cl := fun a => (b.live _ a.property).2.1
    left := fun a => a.val.left
    right := fun a => a.val.right
    fresh := fun a z n _ x hx => miss a z n x (a.val.safe _ hx)
    src := src
    dst := dst
    tree := tree
    clean := by
      intro a s
      let u := if s then a.val.q.a else a.val.q.c
      have e : g.idx u = (if s then src a else dst a).val := by
        cases s
        · exact a.val.loc.2
        · exact a.val.loc.1
      have h : a.val.q.touches u := by
        cases s
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
      refine ⟨_,_,memQ a u h,?_,?_⟩
      · exact (g.point u).trans (by rw [e])
      · intro z
        have t := (b.live _ a.property).2.2 s z
        change c i (g.f (g.idx u) z (g.lev u)) (g.f (g.idx u) (z+1) (g.lev u)) at t
        rw [e] at t
        exact t }
  obtain ⟨d,after,part,free,fr,loc,k⟩ := L.cover
  exact ⟨d,⟨part,free,ok.edit.trans loc⟩,hist.trans after,agree.trans fr,k⟩

end Plane
end Grid
