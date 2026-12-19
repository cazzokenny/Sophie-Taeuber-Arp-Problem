import Plus.SmallDen
import Plus.Chord
open Poly Junction Peel
namespace Few
set_option maxHeartbeats 1500000

theorem root {x : Rat} {k : Nat} (l : 0<k) (r : k≤9) (p : 0≤x) (q : x<1)
    (i j : Int) (h : (k:Rat)*(x^3+x^2)=↑(8*k-6*j:Int)*x+↑(6*i:Int)) : x=0 := by
  obtain ⟨a,b,z,g,t⟩ := cubicDen p h
  by_cases s : 0<x
  · have B := Rat.natCast_pos.mpr z
    have X : 0<a := Rat.natCast_pos.mp (by rw [←t];exact Rat.mul_pos s B)
    have Y : a<b := Rat.natCast_lt_natCast.mp (by
      have := Rat.mul_lt_mul_of_pos_right q B;grind)
    refine False.elim (rootTest (i:=i) (j:=j) l r X Y (bound l (by omega) g) g ?_)
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_natCast,
      Rat.intCast_pow,Rat.intCast_ofNat,←t]
    have E := congrArg (fun y : Rat => y*(b:Rat)^3) h;dsimp only at E
    simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat] at E;grind
  grind
theorem chord {s r : Int} {k i : Nat} (l : 0<k) (b : k<24) (hr : 0<r) (rs : r≤s)
    (h : weight s k i (cap s r)) : r=s := by
  have eq : (k:Int)*r*(2*s+r)=6*i*s^2 := by unfold weight cap Box.area at h;dsimp at h;grind
  have a := congrArg (fun q : Int => (q:Rat)) eq
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_ofNat] at a
  have p := castPos hr
  have q := castPos (by omega : 0<s)
  have v := Rat.intCast_le_intCast.mpr rs
  let x := (r:Rat)/s
  have t : x*s=r := Rat.div_mul_cancel (by grind)
  have w : x=1 := by
    apply capSmall (i:=i) l b (small q (by grind)) (Rat.le_of_mul_le_mul_right (by grind) q)
    apply canc (Rat.mul_pos q q)
    rw [Rat.intCast_natCast]
    calc
      _ = (k:Rat)*(x*s)*(2*s+x*s) := by grind
      _ = _ := by rw [t];grind
  exact Rat.intCast_inj.mp (by grind : (r:Rat)=s)

theorem cubic {s v : Int} {k : Nat} (l0 : 0<k) (r0 : k≤9) (lo : 0≤v) (hi : v<s)
    (i j : Int) (h : (k:Int)*(v^3+v^2*s)=s^2*((8*k-6*j)*v+6*i*s)) : v=0 := by
  have q := castPos (by omega : 0<s)
  have a := congrArg (fun z : Int => (z:Rat)) h
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_sub,Rat.intCast_ofNat] at a
  have l : 0≤(v:Rat) := by simpa using Rat.intCast_le_intCast.mpr lo
  have u := Rat.intCast_lt_intCast.mpr hi
  let x := (v:Rat)/s
  have t : x*s=v := Rat.div_mul_cancel (by grind)
  have b : x=0 := by
    apply root l0 r0 (Rat.le_of_mul_le_mul_right (by grind) q) (small q (by grind)) i j
    apply canc (Rat.mul_pos (Rat.mul_pos q q) q)
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_sub]
    rw [←t] at a;grind
  have e : (v:Rat)=(↑(0:Int):Rat) := by grind
  exact Rat.intCast_inj.mp e

theorem fullY {s u v : Int} {k i j : Nat} (f : k≤9) (big : 0<k)
    (hu : 0≤u) (hv : 0≤v) (h : u+v<s)
    (a : weight s k i (north s u v)) (b : weight s k j (west s u v)) :
    v=0 ∧ 1≤i ∧ 3*i≤k ∧ (k:Int)*(s-u)=3*i*s ∧
    Cong (north s u v) (east s u v) ∧
    Cong (tile (s-u) s 0) (east s u v) := by
  obtain ⟨_,_,_,_,an,_,aw⟩ := rays hu hv h
  unfold weight at a b
  rw [an] at a;rw [aw] at b
  have zeroV : v=0 := by
    apply Few.cubic (s:=s) big f hv (by omega) (j+2*i-k:Int) j
    have e := congrArg (fun x : Int => x*s) a
    have t := congrArg (fun x : Int => x*(s-v)) b
    dsimp only at e t;grind
  subst v
  have ks := Int.mul_pos (by omega : (0:Int)<k) (show 0<s-u by omega)
  have p : (k:Int)*(s-u)=3*i*s :=
    Int.eq_of_mul_eq_mul_left (show (2:Int)*s≠0 by omega) (by grind)
  have q := Int.mul_nonneg (by omega : (0:Int)≤k) hu
  have x : (3:Int)*i*s≤(k:Int)*s := by grind
  have z := Int.le_of_mul_le_mul_right x (by omega)
  have g : 0<i := by
    by_cases e : i=0
    · rw [e] at p;simp at p;omega
    omega
  refine ⟨rfl,g,by omega,p,?_,?_⟩
  · have t : east s u 0=mirror (turn (north s u 0)) := by simp [north,east,mirror,turn]
    rw [t];exact .trans (.turn _) (.mirror _)
  · have t : east s u 0=move (tile (s-u) s 0) u (-s) := by simp [east,move,tile];omega
    rw [t];exact .move _ _ _

#print axioms Few.fullY
#print axioms Few.chord
end Few
