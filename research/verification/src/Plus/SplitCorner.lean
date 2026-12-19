import Plus.SplitStep
open Contact Rect
namespace Split20
set_option maxHeartbeats 2500000
variable {x y z a b c S t w h : Rat} {xs ys : List Box} {n m : Nat}

/-- The origin of each column is the vertex to be clipped. The first
cut shortens y. At each subsequent step the roles are reversed. -/
inductive Column (a b : Rat) : Nat → Rat → Rat → List Box → Prop
  | cap (x y : Rat) (p : 0<x) (q : 0<y) (area : x*y=a+b) :
    Column a b 1 x y [⟨0,x,0,y⟩]
  | cut {x y z : Rat} {n : Nat} {xs : List Box} (p : 0<x) (q : z<y)
    (area : x*(y-z)=a) (tail : Column a b n z x xs) :
    Column a b (n+1) x y (⟨0,x,z,y⟩::xs.map Box.flip)

theorem Column.pos (v : Column a b n x y xs) : 0<x ∧ 0<y ∧ 0<n := by
  induction v with
  | cap _ _ p q _ => exact ⟨p,q,by decide⟩
  | cut p q _ _ ih => exact ⟨p,by grind,by omega⟩

theorem columns (la : 0<a) (lb : 0<b) (p : 0<x) (q : 0<y) (l : 0<n)
    (f : x*y=(n:Rat)*a+b) : ∃ xs,Column a b n x y xs := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    rw [Rat.natCast_add,show ((1:Nat):Rat)=1 by decide] at f
    by_cases h : n=0
    · subst n
      rw [show ((0:Nat):Rat)=0 by decide] at f
      exact ⟨_,.cap x y p q (by grind)⟩
    let z := y-a/x
    have i : x*(y-z)=a := by
      rw [show y-z=a/x by unfold z;grind,Rat.mul_comm,Rat.div_mul_cancel (by grind)]
    have d : z*x=(n:Rat)*a+b := by grind
    have u := Rat.mul_pos (Rat.natCast_pos.mpr (show 0<n by omega)) la
    have r : 0<z := Peel.small p (by grind)
    have j : z<y := Peel.small p (by grind)
    obtain ⟨xs,v⟩ := ih r p (by omega) d
    exact ⟨_,.cut p j i v⟩

def inside (x y : Rat) (e : Box) :=
  0≤e.l ∧ e.l<e.r ∧ e.r≤x ∧ 0≤e.b ∧ e.b<e.t ∧ e.t≤y

/-- The larger corner rectangle is the only one meeting the origin.
The excess area b is exactly the area later removed from that rectangle. -/
theorem Column.boxes (v : Column a b n x y xs) :
    xs.length=n ∧ ∀ e∈xs,inside x y e ∧
    ((e.l=0 ∧ e.b=0 ∧ e.w*e.h=a+b) ∨ ((0<e.l ∨ 0<e.b) ∧ e.w*e.h=a)) ∧
    (2≤n → e.h<y) := by
  induction v with
  | cap x y p q f =>
    refine ⟨rfl,?_⟩
    intro e u
    have : e=⟨0,x,0,y⟩ := by simpa using u
    subst e;simp only [inside,Box.w,Box.h];grind
  | cut p q f g ih =>
    refine ⟨by rw [List.length_cons,List.length_map,ih.1],?_⟩
    intro e u
    rcases List.mem_cons.mp u with rfl|k
    · have := g.pos
      simp only [inside,Box.w,Box.h];grind
    obtain ⟨d,h,rfl⟩ := List.mem_map.mp k
    have := ih.2 _ h
    simp only [inside,Box.w,Box.h,Box.flip] at this ⊢;grind

theorem Column.moment (v : Column a b n x y xs) (f g : Rat → Rat) :
    total xs (weight f g)=(f x-f 0)*(g y-g 0) := by
  induction v generalizing f g with
  | cap => simp only [cons,nil,weight];grind
  | cut _ _ _ _ ih => rw [cons,flipped ih];dsimp only [weight];grind

theorem Column.tip (v : Column a b n x y xs) :
    ∃ e∈xs,e.l=0 ∧ e.b=0 ∧ e.w*e.h=a+b := by
  induction v with
  | cap x y _ _ f => exact ⟨_,List.mem_cons_self,rfl,rfl,by simp only [Box.w,Box.h];grind⟩
  | cut _ _ _ _ ih =>
    obtain ⟨d,h,l,r,t⟩ := ih
    exact ⟨d.flip,List.mem_cons_of_mem _ (List.mem_map_of_mem h),r,l,by
      change d.h*d.w=a+b;grind⟩

theorem Column.fits (v : Column a b n x y xs) (hx : x≤S) (hy : y≤S)
    (hc : 0<c) (k : c*S<a+b) (e : Box) (u : e∈xs) (l : e.l=0) (r : e.b=0) :
    c<e.w ∧ c<e.h := by
  obtain ⟨z,g,_⟩ := v.boxes.2 _ u
  have d : e.w*e.h=a+b := by grind
  unfold inside at z
  have i := Rat.mul_le_mul_of_nonneg_left (show e.w≤S by unfold Box.w;grind) (show 0≤c by grind)
  have j := Rat.mul_le_mul_of_nonneg_left (show e.h≤S by unfold Box.h;grind) (show 0≤c by grind)
  exact ⟨Peel.small (show 0<e.h by unfold Box.h;grind) (by grind),
    Peel.small (show 0<e.w by unfold Box.w;grind) (by grind)⟩
end Split20
