import Plus.NarShort
open Poly
namespace Narrow
set_option maxHeartbeats 2200000
variable {p : Nat} {k R W L w x y a b i j m r : Int}

theorem Small.factor (s : Small p k R W L)
    (l : 0<x) (t : 0<y) (h : x+y≤2*R*p) (e : x*y=2*m*(L*p)) :
    ∃ a : Int, 0<a ∧ a≤2*R ∧ a*(x+y-p*a)=2*m*L := by
  have P := s.large
  have main (z u : Int) (f : z*u=2*m*(L*p)) (d : (p:Int)∣z) (p1 : 0<z)
      (t1 : z+u=x+y) (h1 : z≤2*R*p) : ∃ a : Int, 0<a ∧ a≤2*R ∧ a*(x+y-p*a)=2*m*L := by
    obtain ⟨a,r⟩ := d
    refine ⟨a,Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega),?_,?_⟩
    · by_cases c : 2*R<a
      · have := Int.mul_lt_mul_of_pos_left c (show 0<(p:Int) by omega);grind
      omega
    rw [show x+y-p*a=u by grind]
    exact Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by grind)
  by_cases q : (p:Int)∣x
  · exact main x y e q l rfl (by omega)
  exact main y x (by rw [Int.mul_comm,e]) (s.other e q) t (by omega) (by omega)

theorem Small.matching (s : Small p k R W L) (t : 0<i) (v : i<m) (h : m≤k)
    (A : 0<a) (U : a≤2*R) (B : 0<b) (V : b≤2*R)
    (e : a*(2*r-p*a)=2*m*L) (f : b*(2*r-p*b)=2*i*L) : False := by
  have g := s.toFrame.light
  have P := s.large
  have q : (p:Int)∣(2*L)*(m*b-i*a) := by
    have d := congrArg (fun v : Int => v*b) e
    have c := congrArg (fun v : Int => v*a) f
    dsimp only at c d
    exact ⟨a*b*(b-a),by grind⟩
  have D := Zig.remove s.hp (prod s.hp (tiny P (by decide : (0:Int)<2) (by decide)) s.units.1) q
  have t1 := Int.mul_pos t A
  have t2 := Int.mul_pos (show 0<m by omega) B
  have b1 := Int.mul_le_mul_of_nonneg_left V (show 0≤m by omega)
  have b2 := Int.mul_le_mul_of_nonneg_left U (show 0≤i by omega)
  have b3 := Int.mul_le_mul_of_nonneg_right h (show 0≤R by have := s.rpos;omega)
  have b4 := Int.mul_le_mul_of_nonneg_right (show i≤k by omega) (show 0≤R by have := s.rpos;omega)
  have b5 := s.low
  have w1 : -(p:Int)<m*b-i*a := by grind
  have w2 : m*b-i*a<(p:Int) := by grind
  have M := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs D (by omega)
  have d := congrArg (fun v : Int => v*b) e
  have c := congrArg (fun v : Int => v*a) f
  have y := congrArg (fun v : Int => 2*L*v) M
  dsimp only at d c y
  have o := Int.mul_pos (Int.mul_pos A B) (show 0<(p:Int) by omega)
  have eq : a=b := Int.eq_of_mul_eq_mul_left (show a*b*p≠0 by omega) (by grind)
  subst b
  have z := Int.mul_pos (show 0<m-i by omega) A;grind

theorem Small.noBase (s : Small p k R W L) (t : 0<w) (h : m≤k) (g : 0<m)
    (d : r≤R*p) (e : w*(2*r-w)=2*m*(L*p)) : ¬Parallel (L*p) w r m := by
  rintro ⟨v,i,a,b,c,f,q⟩
  have P := s.large
  have y := Int.mul_pos (Int.mul_pos (show 0<2*m by omega) s.toFrame.light.2.2.1)
    (show 0<(p:Int) by omega)
  have r1 : 0<2*r-w := Int.lt_of_mul_lt_mul_left (a:=w) (by grind) (by omega)
  have z1 : 2*r≤2*R*p := by grind
  obtain ⟨u,U,T,J⟩ := s.factor t r1 (by omega) e
  obtain ⟨z,Z,H,G⟩ := s.factor a (by omega) (by omega) q
  exact s.matching (r:=r) c f h U T Z H (by rw [show 2*r=w+(2*r-w) by omega];exact J)
    (by rw [show 2*r=v+(2*r-v) by omega];exact G)
end Narrow
