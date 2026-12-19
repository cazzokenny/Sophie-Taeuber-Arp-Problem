import Plus.SplitStep
open Contact Peel Rect Rect.Slope
namespace Split20
set_option maxHeartbeats 1800000
variable {x y z a w h : Rat} {xs ys : List Box} {n m : Nat}

/-- A filling by equal rectangles with one repeated ordered shape
at the end. No width in the list is any height in that same list. -/
structure Strips (a x y : Rat) (n : Nat) (xs : List Box) : Prop where
  len : xs.length=n
  good : ∀ e∈xs,0≤e.l ∧ e.l<e.r ∧ e.r≤x ∧ 0≤e.b ∧ e.b<e.t ∧ e.t≤y ∧
    e.w*e.h=a ∧ e.w≤x ∧ e.h≤x
  fill : ∀ f g, total xs (weight f g)=(f x-f 0)*(g y-g 0)
  pair : ∃ w h,LastPair w h xs
  across : ∀ e∈xs,∀ d∈xs,e.w≠d.h

theorem base (s : State a x y 2) : ∃ xs, Strips a x y 2 xs := by
  obtain ⟨z,l,i,t,d⟩ := s.last
  let u : Box := ⟨0,x,z,y⟩
  let v : Box := ⟨0,x,0,z⟩
  refine ⟨[u,v],rfl,?_,?_,⟨x,z,.base u v ?_ ?_⟩,?_⟩
  · intro e m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> simp only [u,v,Box.w,Box.h] <;> grind
  · intro f g;simp only [u,v,cons,nil,weight];grind
  · simp only [Slope.shape,u,Box.w,Box.h,Prod.mk.injEq];grind
  · simp only [Slope.shape,v,Box.w,Box.h,Prod.mk.injEq];grind
  intro e m b n
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m n
  rcases m with rfl|rfl <;> rcases n with rfl|rfl <;>
    simp only [u,v,Box.w,Box.h] <;> grind

theorem extend (s : State a x y (n+2)) (l : 0<z) (i : z<x) (t : x*(y-z)=a)
    (r : Strips a z x (n+1) xs) : Strips a x y (n+2) (⟨0,x,z,y⟩::xs.map Box.flip) := by
  have p := s.pos
  have u : z<y := by have := s.order;grind
  have pa := s.area
  have e := s.product
  rw [Rat.natCast_add,show ((2:Nat):Rat)=2 by decide] at e
  have nn := Rat.mul_nonneg (show 0≤(n:Rat) from Rat.natCast_nonneg) (show 0≤a by grind)
  have hh : y-z<x := Rat.lt_of_mul_lt_mul_right (by have := s.bound;grind) (by grind : 0≤x)
  refine ⟨by rw [List.length_cons,List.length_map,r.len],?_,?_,?_,?_⟩
  · intro e m
    rcases List.mem_cons.mp m with rfl|h
    · simp only [Box.w,Box.h];grind
    obtain ⟨b,d,rfl⟩ := List.mem_map.mp h
    have f := r.good _ d
    simp only [Box.flip,Box.w,Box.h] at f ⊢;grind
  · intro f g
    rw [cons,flipped r.fill]
    dsimp only [weight];grind
  · obtain ⟨w,h,o⟩ := r.pair
    refine ⟨h,w,.add _ ?_ o.flip⟩
    intro e m eq
    obtain ⟨b,d,rfl⟩ := List.mem_map.mp m
    have f := r.good _ d
    have g := congrArg Prod.fst eq
    simp only [Slope.shape,Box.w,Box.h,Box.flip] at g f;grind
  intro e he b hb
  rcases List.mem_cons.mp he with rfl|e'
  · rcases List.mem_cons.mp hb with rfl|b'
    · simp only [Box.w,Box.h];grind
    obtain ⟨d,m,rfl⟩ := List.mem_map.mp b'
    have f := r.good _ m
    simp only [Box.flip,Box.w,Box.h] at f ⊢;grind
  obtain ⟨d,m,rfl⟩ := List.mem_map.mp e'
  rcases List.mem_cons.mp hb with rfl|b'
  · obtain ⟨_,_,_,_,v,_,h,c,_⟩ := r.good _ m
    have g := stepSmaller p i t c (show 0<d.h by unfold Box.h;grind) h
    change d.h≠y-z;grind
  obtain ⟨b,n,rfl⟩ := List.mem_map.mp b'
  exact Ne.symm (r.across _ n _ m)

theorem alternating (s : State a x y (n+2)) : ∃ xs,Strips a x y (n+2) xs := by
  induction n generalizing x y with
  | zero => exact base s
  | succ n ih =>
    obtain ⟨z,l,i,t,d⟩ := s.next
    obtain ⟨xs,r⟩ := ih d
    exact ⟨_,extend s l i t r⟩

theorem squares (l : 3≤m) :
    ∃ xs,Square m xs ∧ Square m (xs.map Box.flip) ∧ (∃ w h,LastPair w h xs) ∧
      ∀ e∈xs,∀ d∈xs.map Box.flip,e.w≠d.w := by
  have p := Rat.natCast_pos.mpr (show 0<m by omega)
  have pos := Rat.inv_pos.mpr p
  have g : (m:Rat)*(m:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (by grind)
  have j : State (m:Rat)⁻¹ 1 1 (m-2+2) := by
    rw [show m-2+2=m by omega];exact ⟨pos,by decide,by decide,by grind,by grind⟩
  obtain ⟨xs,f⟩ := alternating j
  have a : Square m xs := by
    refine ⟨l,by rw [f.len];omega,?_,?_,?_⟩
    · intro e h;unfold Box.ok;have := f.good e h;grind
    · intro e h;rw [Rat.mul_assoc,(f.good e h).2.2.2.2.2.2.1,g]
    intro u v;unfold mass;rw [f.fill];grind
  refine ⟨xs,a,a.flip,f.pair,?_⟩
  intro e h d u
  obtain ⟨b,bm,rfl⟩ := List.mem_map.mp u
  exact f.across _ h _ bm
end Split20
