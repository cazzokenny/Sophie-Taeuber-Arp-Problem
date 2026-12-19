import Plus.Step68Events
namespace Cut68
open Tile
set_option maxHeartbeats 1400000
variable {l : List Tile} {a b : Bar} {x y : Rat} {i j : Tile}

theorem single {E : Type} [DecidableEq E] {k : E} {s : List E}
    (nd : s.Nodup) (m : k∈s) (f : E → Rat) (v : Rat) :
    tot s (fun j => if j=k then f j+v else f j)=tot s f+v := by
  induction s with
  | nil => simp at m
  | cons j s ih =>
    rw [List.nodup_cons] at nd
    rw [add,add]
    by_cases h : j=k
    · subst j
      rw [if_pos rfl,rewriteSum (l:=s) (g:=f) (by
        intro i n
        have a : i≠k := by grind
        exact if_neg a)]
      grind
    rw [if_neg h,ih nd.2 ((List.mem_cons.mp m).resolve_left (Ne.symm h))]
    grind

theorem upper (p : Network l a b) (nd : l.Nodup) (m : i∈l) (d : i.live y)
    (f : Tile → Rat) (h : ∀ j∈l, f j≤if j.live y then j.w else 0)
    (k : ∀ j∈l, 0<f j → place l j≤place l i) :
    tot l f≤place l i+i.w := by
  rw [fixed p m d,←single nd m]
  apply mono
  intro j n
  have t := h j n
  have g := (p.individual j n).hor
  by_cases c : j=i
  · subst j;unfold part;grind
  rw [if_neg c]
  by_cases v : 0<f j
  · have r := k j n v
    have e : j.live y := by grind
    rcases compare p.toFamily n m c e d with u|u
    · unfold part;grind
    have := orderedPlace p m n d e u
    have := (p.individual i m).hor
    grind
  unfold part;grind

theorem first (p : Network l a b) (dy : a.y≤y ∧ y<b.y) (pos : 0<flux l a) :
    ∃ i∈l, i.live y ∧ place l i=0 := by
  have occ : ∃ j∈l, j.live y := by
    apply Classical.byContradiction;intro h
    have v : width l y=0 := by
      apply zeroSum
      intro j n
      exact if_neg (fun a => h ⟨j,n,a⟩)
    rw [widthCycle p,if_pos dy] at v;grind
  obtain ⟨i,m,d,k⟩ := chooseMin (place l) occ
  refine ⟨i,m,d,?_⟩
  rw [fixed p m d]
  apply zeroSum
  intro j n
  unfold part
  split
  · rename_i z
    have := orderedPlace p n m z.1 d z.2
    have := (p.individual j n).hor;have := k j n z.1;grind
  rfl

theorem sectionCover (p : Network l a b) (nd : l.Nodup) (pos : 0<flux l a)
    (dy : a.y≤y ∧ y<b.y) (dx : 0≤x ∧ x≤flux l a) :
    ∃ i∈l, i.live y ∧ place l i≤x ∧ x≤place l i+i.w := by
  obtain ⟨j,n,e,s⟩ := first p dy pos
  have h : ∃ i∈l, i.live y ∧ place l i≤x := ⟨j,n,e,by grind⟩
  obtain ⟨i,m,⟨d,f⟩,last⟩ := chooseMin (fun v => -place l v) h
  have u (k : Tile) (t : k∈l) (z : k.live y) (r : place l k≤x) : place l k≤place l i := by
    have a := last k t ⟨z,r⟩;grind
  refine ⟨i,m,d,f,?_⟩
  by_cases q : ∃ k∈l, k.live y ∧ x<place l k
  · obtain ⟨k,t,⟨z,r⟩,next⟩ := chooseMin (place l) q
    have lte : place l k≤place l i+i.w := by
      rw [fixed p t z]
      apply upper p nd m d
      · intro v w;have := (p.individual v w).hor
        unfold part;grind
      intro v w g
      unfold part at g
      split at g
      · rename_i a
        have := orderedPlace p w t a.1 z a.2
        have := (p.individual v w).hor
        apply u v w a.1
        by_cases hv : x<place l v
        · have := next v w ⟨a.1,hv⟩;grind
        grind
      grind
    grind
  have lte : width l y≤place l i+i.w := by
    apply upper p nd m d
    · intro v w;exact Rat.le_refl
    intro v w g
    change 0<(if v.live y then v.w else 0) at g
    have z : v.live y := by grind
    apply u v w z
    by_cases hv : x<place l v
    · exact False.elim (q ⟨v,w,z,hv⟩)
    grind
  rw [widthCycle p,if_pos dy] at lte;grind

-- At the top take the last slab. Finiteness substitutes for a limit argument.
theorem lastSlab (p : Network l a b) (ne : l≠[]) :
    ∃ z, (a.y≤z ∧ z<b.y) ∧ ∀ i∈l, i.live z → i.hi=b.y := by
  have h := (terminalsStrict p ne).1
  by_cases q : ∃ i∈l, i.hi<b.y
  · obtain ⟨j,n,t,g⟩ := chooseMin (fun i => -i.hi) q
    have := (bounds p n).1;have := (p.individual j n).vert
    refine ⟨j.hi,⟨by grind,t⟩,?_⟩
    intro i m d
    have := (bounds p m).2.1
    by_cases v : i.hi<b.y
    · have := g i m v;unfold live at d;grind
    grind
  refine ⟨a.y,⟨Rat.le_refl,h⟩,?_⟩
  intro i m _
  have := (bounds p m).2.1
  have v : ¬i.hi<b.y := fun e => q ⟨i,m,e⟩
  grind

theorem fullCover (p : Network l a b) (nd : l.Nodup) (ne : l≠[])
    (dy : a.y≤y ∧ y≤b.y) (dx : 0≤x ∧ x≤flux l a) :
    ∃ i∈l, i.closed y ∧ place l i≤x ∧ x≤place l i+i.w := by
  have pos := (terminalsStrict p ne).2
  by_cases q : y=b.y
  · obtain ⟨z,r,k⟩ := lastSlab p ne
    obtain ⟨i,m,d,f,g⟩ := sectionCover p nd pos r dx
    have := k i m d
    exact ⟨i,m,by unfold live at d;unfold closed;grind,f,g⟩
  obtain ⟨i,m,d,f,g⟩ := sectionCover p nd pos ⟨dy.1,by grind⟩ dx
  exact ⟨i,m,closeOfLive d,f,g⟩
end Cut68
