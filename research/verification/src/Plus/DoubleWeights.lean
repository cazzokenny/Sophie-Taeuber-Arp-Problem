import Plus.DoubleGeometry
open Poly Contact Peel
namespace Fork
set_option maxHeartbeats 1600000
variable {k i j w : Nat} {h u v : Rat}

theorem formulas (b : Domain h u v) (e : u+v=h) :
    tip h u=2*(u-u*v) ∧ tip h v=2*(v-u*v) ∧ roof h u v=2*(u+v+u*v) := by
  obtain ⟨_,_,_,_,_⟩ := b
  unfold tip roof
  rw [show max (u-h) 0=0 by grind,show max (v-h) 0=0 by grind,
    show max (u-1) 0=0 by grind,show max (v-1) 0=0 by grind,←e];grind

theorem natEntry {x : Rat} (a : Int) (e : x=a) (p : 0<x) : ∃ n : Nat, x=n := by
  have y : (0:Int)<a := Rat.intCast_lt_intCast.mp (by grind)
  exact ⟨a.toNat,by rw [←Rat.intCast_natCast,Int.toNat_of_nonneg (by omega),←e]⟩

theorem naturalBranch (p : 0<k) (a : Fit k h u v i j w)
    (b : Domain h u v) (e : u+v=h) : Main k h u v := by
  obtain ⟨l,r,t⟩ := formulas b e
  obtain ⟨h1,h2,g1,g2,_⟩ := b
  obtain ⟨q,z,x⟩ := a
  rw [l] at q;rw [r] at z;rw [t] at x
  have kp := Rat.natCast_pos.mpr p
  have ku := Rat.mul_pos kp (show 0<u by grind)
  have kv := Rat.mul_pos kp g1
  obtain ⟨U,U1⟩ := natEntry (2*i-j+w) (by
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,
      Rat.intCast_ofNat];grind) ku
  obtain ⟨V,V1⟩ := natEntry (2*j-i+w) (by
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,
      Rat.intCast_ofNat];grind) kv
  obtain ⟨M,M1⟩ := natEntry (U-3*i) (by
    simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat];grind)
    (Rat.mul_pos ku g1)
  have i1 : U=M+3*i := Rat.natCast_inj.mp (by
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat];grind)
  have j1 : V=M+3*j := Rat.natCast_inj.mp (by
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat];grind)
  have le := Rat.mul_le_mul_of_nonneg_left g2 (Rat.le_of_lt kp)
  have m := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt kp)
  rw [←e] at m
  refine ⟨U,V,M,Rat.natCast_pos.mp (by grind),Rat.natCast_le_natCast.mp (by grind),
    Rat.natCast_le_natCast.mp (by rw [Rat.natCast_add,←U1,←V1];grind),?_,by omega,
    by omega,U1,V1,by rw [Rat.natCast_add,←U1,←V1,←e];grind⟩
  apply Rat.natCast_inj.mp
  rw [Rat.natCast_mul,Rat.natCast_mul,←U1,←V1,←M1];grind

theorem mainFit (p : 0<k) (b : Domain h u v) (a : Main k h u v) : Compatible k h u v := by
  obtain ⟨U,V,M,l,g,z,y,r,t,a1,a2,a3⟩ := a
  have pk := Rat.natCast_pos.mpr p
  rw [Rat.natCast_add] at a3
  have e : u+v=h := canc pk (by grind)
  obtain ⟨s1,s2,s3⟩ := formulas b e
  have f : M<V := by
    have w := Nat.mul_lt_mul_of_pos_right (show U<k by omega) l
    rw [y] at w
    exact Nat.lt_of_mul_lt_mul_left w
  let i := (U-M)/3
  let j := (V-M)/3
  let w := (U+V+M)/3
  have e1 : U=M+3*i := by unfold i;omega
  have e2 : V=M+3*j := by unfold j;omega
  have e3 : 3*w=U+V+M := by unfold w;omega
  have m : (k:Rat)*u*v=M := by
    apply canc pk
    have q := congrArg (fun x : Nat => (x:Rat)) y
    simp only [Rat.natCast_mul,←a1,←a2] at q;grind
  have d1 := congrArg (fun x : Nat => (x:Rat)) e1
  have d2 := congrArg (fun x : Nat => (x:Rat)) e2
  have d3 := congrArg (fun x : Nat => (x:Rat)) e3
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at d1 d2 d3
  exact ⟨i,j,w,by omega,by omega,by omega,by omega,
    ⟨by rw [s1];grind,by rw [s2];grind,by rw [s3];grind⟩⟩
end Fork
