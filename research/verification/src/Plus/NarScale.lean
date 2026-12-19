import Plus.NarTree
open Poly
namespace Narrow
set_option maxHeartbeats 1900000
variable {p : Nat} {k R W L x y z m : Int}

structure Frame (p : Nat) (k R W L : Int) : Prop where
  hp : IsPrime p
  large : 11≤p
  kpos : 3<k
  rpos : 0<R
  narrow : 24*k^2<p
  width : W=48*k*R
  area : L=48*R^2

structure Small (p : Nat) (k R W L : Int) : Prop extends Frame p k R W L where
  low : 2*k*R<p

theorem interval (a : 0<x) (b : x<p) : ¬ (p:Int)∣x :=
  fun h => by have := Int.le_of_dvd a h;omega

theorem prod (h : IsPrime p) (a : ¬ (p:Int)∣x) (b : ¬ (p:Int)∣y) :
    ¬ (p:Int)∣x*y := fun d => b (Zig.remove h a d)

theorem Frame.light (s : Frame p k R W L) : 48*k<p ∧ 0<W ∧ 0<L ∧ W<R*p := by
  have h := s.narrow;have l := s.kpos;have r := s.rpos
  have y := Int.mul_pos (show 0<k-2 by omega) (show 0<k by omega)
  have a : 48*k<p := by grind
  have b := Int.mul_pos (show 0<k by omega) r
  have c := Int.mul_pos r r
  have d := Int.mul_lt_mul_of_pos_right a r
  rw [s.width,s.area]
  refine ⟨a,by grind,by grind,by grind⟩

theorem Frame.thin (s : Frame p k R W L) : W^2<2*(L*p) ∧ W*k<2*R*p := by
  have r := s.rpos
  have h := s.narrow
  have a := Int.mul_lt_mul_of_pos_right h r
  have b := Int.mul_lt_mul_of_pos_right a r
  rw [s.width,s.area];constructor <;> grind

theorem Frame.noSloping (s : Frame p k R W L) {w r : Int} (b : w≤W) :
    ¬SlopingAt (L*p) w r m := by
  rintro ⟨u,q,i,j,l,a,e,_,t,_,_,g⟩
  have c := s.light
  have d := s.thin
  have z := Int.mul_pos (show 0<W-q by omega) (show 0<W+q by omega)
  have v := Int.mul_pos l l
  have y := Int.mul_le_mul_of_nonneg_right (show 1≤j by omega)
    (Int.le_of_lt (Int.mul_pos c.2.2.1 (show 0<(p:Int) from by have := s.large;omega)))
  grind

theorem Frame.noTriangle (s : Frame p k R W L) (a : 0<x) (b : x<k)
    (q : y^2=2*x*(L*p)) : False := by
  have l := s.light
  have d : 2*x*(L*p)=(4*R)^2*(6*x*p) := by rw [s.area];grind
  have r := s.rpos
  let v := (y:Rat)/(4*R*p)
  have P : 0<(p:Int) := by have := s.large;omega
  have g : 0<(4*R*(p:Int) : Int) := Int.mul_pos (by omega) P
  have e : (4:Rat)*R*p≠0 := by
    have h := Rat.intCast_lt_intCast.mpr g
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat] at h;grind
  have E : v*(4*R*p)=y := Rat.div_mul_cancel e
  have u : (p:Rat)*v^2=6*x := by
    have h := congrArg (fun z : Int => (z:Rat)) (q.trans d)
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow] at h
    have w := Rat.mul_pos (show 0<(4:Rat)*R by
      have := Rat.intCast_lt_intCast.mpr r;grind) (Rat.natCast_pos.mpr (show 0<p by omega))
    apply Peel.canc w;apply Peel.canc w
    rw [show (p:Rat)*v^2*(4*R*p)*(4*R*p)=p*(v*(4*R*p))^2 by grind,E]
    grind
  have z := Rat.intCast_lt_intCast.mpr a
  have R0 : (↑x.toNat:Rat)=(x:Rat) := by rw [←Rat.intCast_natCast,Int.toNat_of_nonneg (by omega)]
  apply Trap.noTriangle s.hp s.large
  by_cases j : 0<v
  · exact ⟨x.toNat,v,by omega,by omega,j,by rw [R0];exact u⟩
  have nv : v≠0 := by intro h;rw [h] at u;grind
  exact ⟨x.toNat,-v,by omega,by omega,by grind,by rw [R0];grind⟩
end Narrow
