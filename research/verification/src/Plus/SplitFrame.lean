import Plus.SplitSeam
import Plus.SplitPrime
open Contact Rect
namespace Split20
set_option maxHeartbeats 2500000
variable {x y z a b c S t w h : Rat} {xs ys : List Box} {n m : Nat}

def reflectY (S : Rat) (d : Box) : Box := ⟨d.l,d.r,S-d.t,S-d.b⟩
def reflectX (S : Rat) (d : Box) : Box := ⟨S-d.r,S-d.l,d.b,d.t⟩

def join (S : Rat) (xs ys : List Box) :=
  xs.map (reflectY S) ++ ys.map (reflectX S)

theorem sumJoin (f : Box → Rat) :
    total (join S xs ys) f=total xs (fun e => f (reflectY S e))+
      total ys (fun e => f (reflectX S e)) := by
  induction xs with
  | nil =>
    simp only [join,List.map_nil,List.nil_append,nil]
    simp [total,Function.comp_def,Rat.zero_add]
  | cons e xs ih =>
    rw [show join S (e::xs) ys=reflectY S e::join S xs ys by rfl,cons,cons,ih];grind

structure Frame (a b S x y : Rat) (n m : Nat) (xs ys : List Box) : Prop where
  first : Column a b n x S xs
  second : Column a b m y S ys
  sum : x+y=S
  wide : 2*a<x*S
  tall : 2*a<y*S
  many : 2≤n ∧ 2≤m

variable (H : Frame a b S x y n m xs ys)
include H

/-- Arbitrary endpoint functions. Taking two step functions proves
pointwise half-open coverage of the completed middle square. -/
theorem Frame.fill (f g : Rat → Rat) :
    total (join S xs ys) (weight f g)=(f S-f 0)*(g S-g 0) := by
  have i := H.first.moment f (fun t => -g (S-t))
  have j := H.second.moment (fun t => -f (S-t)) g
  have h := H.sum
  rw [sumJoin,show (fun e => weight f g (reflectY S e))=weight f (fun t => -g (S-t)) by
        funext e;simp only [weight,reflectY];grind,
      show (fun e => weight f g (reflectX S e))=weight (fun t => -f (S-t)) g by
        funext e;simp only [weight,reflectX];grind,i,j]
  grind

theorem Frame.vertical (l : 0<t) (r : t<S) :
    vert (join S xs ys) t ↔ t=x := by
  have k := H.sum
  constructor
  · intro v
    have h := H.first.noVertical (t:=t) (fun e u =>
      v (reflectY S e) (List.mem_append_left _ (List.mem_map_of_mem (f:=reflectY S) u)))
    have d := H.second.noVertical (t:=S-t) (by
      intro e u
      have i := v _ (List.mem_append_right _ (List.mem_map_of_mem (f:=reflectX S) u))
      dsimp only [reflectX] at i;grind)
    grind
  rintro rfl e m
  rcases List.mem_append.mp m with i|i
  · obtain ⟨d,u,rfl⟩ := List.mem_map.mp i
    exact .inl (H.first.boxes.2 _ u).1.2.2.1
  obtain ⟨d,u,rfl⟩ := List.mem_map.mp i
  have z := (H.second.boxes.2 _ u).1.2.2.1
  dsimp only [reflectX];grind

theorem Frame.noHorizontal (l : 0<t) (r : t<S) :
    ¬horiz (join S xs ys) t := by
  intro h
  have i : horiz xs (S-t) := by
    intro e u
    have v := h _ (List.mem_append_left _ (List.mem_map_of_mem (f:=reflectY S) u))
    dsimp only [reflectY] at v;grind
  have j : horiz ys t := fun e u =>
    h (reflectX S e) (List.mem_append_right _ (List.mem_map_of_mem (f:=reflectX S) u))
  obtain ⟨w,d,f⟩ := (H.first.horizontal H.many.1 (by grind) (by grind)).mp i
  obtain ⟨z,e,g⟩ := (H.second.horizontal H.many.2 l r).mp j
  rw [←d,show S-(S-t)=t by grind] at f
  rw [←e] at g
  have a1 := H.wide
  have a2 := H.tall
  have k : t<S-t := Peel.small H.first.pos.1 (by grind)
  have o : S-t<t := Peel.small H.second.pos.1 (by grind)
  grind
end Split20
