import Plus.RayRegions
open Poly Junction Peel Few
namespace HalfNet
open D
set_option maxHeartbeats 1800000
variable {s : Int} {m i : Nat} {ps : List Box} {v : V}

theorem castM {a : Int} (g : measure s m i a) :
    (m:Rat)*a=3*i*(s:Rat)^2 := by
  unfold measure at g
  have t := congrArg (fun x : Int => (x:Rat)) g
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_natCast,Rat.intCast_ofNat] at t;exact t

theorem Half.noFan (g : Half s m ps) (h : interior s v) (f : full ps v) : False := by
  obtain ⟨i,_,e⟩ := lowerW g h f
  have l := h
  unfold interior V.z at l
  have p := castPos g.pos
  let b := (v.y:Rat)/s
  let q := (v.z:Rat)/s
  have B : b*s=v.y := Rat.div_mul_cancel (by grind)
  have Q : q*s=v.z := Rat.div_mul_cancel (by grind)
  have x : (v.x:Rat)=q*s-b*s := by rw [Q,B];unfold V.z;rw [Rat.intCast_add];grind
  have b0 : 0<b := Peel.small p (by have := castPos (show 0<v.y by omega);grind)
  have M : m*b*(4-2*q+b)=3*(i:Rat) := by
    have t := castM e
    simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,x,←B] at t
    apply canc (Rat.mul_pos p p);grind
  have hi := g.hi
  by_cases k : s≤v.z
  · obtain ⟨j,_,r⟩ := upperW g h f k
    have b1 : b<1 := Peel.small p (by have := Rat.intCast_lt_intCast.mpr (show v.y<s by omega);grind)
    apply levelY (i:=j) (j:=i) (t:=2-q) g.lo (by omega) b0 b1 _ (by grind)
    have t := castM r
    simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat,←B,←Q] at t
    apply canc (Rat.mul_pos p p);grind
  obtain ⟨j,y,r⟩ := leftW g h f (by omega)
  have bq : b<q := Peel.small p (by
    have := Rat.intCast_lt_intCast.mpr (show v.y<v.z by unfold V.z;omega);grind)
  have q1 : q<1 := Peel.small p (by have := Rat.intCast_lt_intCast.mpr (show v.z<s by omega);grind)
  apply slopedY g.lo (by omega) y b0 bq q1 M
  have t := castM r
  simp only [Rat.intCast_sub,Rat.intCast_pow,←B,←Q] at t
  apply canc (Rat.mul_pos p p);grind

theorem Half.fromStar (g : Half s m ps) (a : interior s v) (h : star (runs ps v)) :
    required s m ps := by
  rcases h with h|h|h|h|h
  · exact g.chord (bar g.board a (.inl h))
  · exact g.chord (bar g.board a (.inr (.inl h)))
  · exact g.chord (bar g.board a (.inr (.inr h)))
  · exact False.elim (g.noFan a h)
  apply False.elim
  apply g.mirror.noFan (interiorM a)
  exact ⟨runsM s h.1,runsM s h.2.2,runsM s h.2.1⟩
#print axioms Half.fromStar
end HalfNet
