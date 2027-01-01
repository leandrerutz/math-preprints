import Grid.Separator

namespace Grid.Red
open Set
variable {V D I : Type} {w : World V I} {i : I} {g : Plane w i D} (R : Red g)
set_option maxHeartbeats 900000

theorem join {a b} (adj : R.Adj a b) : g.CanJoin a b := by
  intro p hp W fw F ff
  obtain ⟨S,fs,ag⟩ := hp.edit
  obtain ⟨N,_,bnd⟩ := boundFinite fs R.pos
  obtain ⟨u,v,z,t,un,uz,vt,uv,ut,zv,zt,k⟩ :=
    adj _ (finite_Icc (-N-2) (N+2))
  obtain ⟨m,lo,hi,zside,tside,vs⟩ := between uz vt uv ut zv zt
  simp only [mem_Icc] at un
  obtain ⟨n,ln⟩ := (ff.union ((fs.union fw).image g.lev)).bddAbove
  let h := n+1
  let H : Set ℤ := {h,h+1}
  have fresh (x : ℤ) (hx : x ∈ H) : x ∉ F ∪ g.lev '' (S ∪ W) := by
    intro w
    have := ln w
    simp only [H,h,mem_insert_iff,mem_singleton_iff] at hx
    omega
  have hh : h ∈ H := Or.inl rfl
  have clean (x : V) (l : g.lev x ∈ H) : x ∉ S ∪ W :=
    fun e => fresh _ l (.inr (mem_image_of_mem _ e))
  have clear : R.Clear p m h := by
    intro x y l
    apply ag
    intro k
    rcases l with l|l
    · have r := bnd _ k
      rw [R.col] at r
      omega
    · exact clean _ (by rw [R.lev]; exact l) (.inl k)
  let c := (R.panel m h).swap p R.k g.j
  have target : p i = c i := ((R.panel m h).other p R.nt g.ne).symm
  let q : Quad V := ⟨R.f u h,R.f v h,R.f z h,R.f t h⟩
  obtain ⟨e,f,ua,va,zb,tb⟩ := k h
  have high (x : V) (s : q.touches x) : g.lev x ∈ H := by
    rcases s with rfl|rfl|rfl|rfl <;> simp only [q,R.lev] <;> exact hh
  let l : g.Gate W := {
    src := a
    dst := b
    q := q
    red := R.k
    ne := R.na
    G := R.zone u m h
    H := H
    fin := (finite_singleton _).insert _
    safe := by
      rintro _ ⟨x,y,rfl,s,_⟩
      rw [R.lev]
      exact s
    touched := high
    avoid := fun x r s => clean x (high _ s) (.inr r)
    left := ⟨u,h,rfl,.inl rfl,Iff.rfl⟩
    right := by
      rintro ⟨x,y,k,_,l⟩
      exact vs ((R.coord k).1.symm ▸ l)
    loc := ⟨ua,zb⟩
    endpts := by
      rintro x (rfl|rfl|rfl|rfl)
      · exact .inl ua
      · exact .inl va
      · exact .inr zb
      · exact .inr tb }
  have hold (x : V) (l : g.lev x ∉ H) : ∀ j y, p j x y ↔ c j x y :=
    fun j y => (Quad.off (q := R.panel m h)
      (fun t => l (R.on_panel t).2) p R.k g.j j y).symm
  have fixed (x : V) (l : g.lev x ∈ H) (y : V) (u : w.std i x y) : c i x y := by
    rw [← target]
    exact (ag _ (show x ∉ S from fun r => clean x l (.inl r)) _ _).mp u
  have red (x y : ℤ) (adj : Step x y) (ss : x ≤ m ↔ y ≤ m) :
      c R.k (R.f x h) (R.f y h) := by
    have old : p R.k (R.f x h) (R.f y h) := by
      apply (clear x h (.inr (.inl rfl)) _ _).mp
      apply (R.horiz _ _ _).mpr
      exact adj.imp (fun a => by rw [a]) (fun a => by rw [a])
    rcases ((R.valid clear).cut hp.pt).rest _ _ old with r|
      (⟨a,b⟩|⟨a,b⟩)|(⟨a,b⟩|⟨a,b⟩)
    · exact r
    all_goals
      have u := (R.coord a).1
      have v := (R.coord b).1
      omega
  have move : Move W p c := ⟨_,_,_,(R.valid clear).distinct hp.pt w.loop,R.valid clear,
    fun x hx hx' => clean x (R.on_panel hx').2 (.inr hx),rfl⟩
  refine ⟨c,l,R.admissible hp clear,edge move,target,?_,?_,?_,rfl,rfl,?_,R.closed hp clear u,?_⟩
  · intro x hx
    exact hold _ (fun k => clean _ k (.inr hx))
  · intro x hx
    exact hold _ (fun k => fresh _ k (.inl hx))
  · exact Set.disjoint_left.mpr (fun x hx k => fresh _ hx (.inl k))
  · exact ⟨R.nt,⟨fixed _ (high _ (Or.inl rfl)) _ e,
      fixed _ (high _ (Or.inr (Or.inr (Or.inl rfl)))) _ f⟩,
      red _ _ uz zside.symm,red _ _ vt tside.symm⟩
  · intro s x
    apply fixed
    · rw [g.height]
      cases s
      · exact high _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact high _ (Or.inl rfl)
    · exact (g.row _ _ _ _).mpr (.inr rfl)

theorem cover (o : D) (h : ∀ d, Reach R.Adj o d) : w.Cover i := by
  apply g.cover o
  intro d
  obtain ⟨n,p⟩ := h d
  exact ⟨n,p.sub (fun _ _ => R.join)⟩
end Grid.Red
