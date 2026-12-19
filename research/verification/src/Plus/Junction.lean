import Plus.SquareFree
import Plus.Rational
open Poly Peel
namespace Junction
set_option maxHeartbeats 1400000
/-! Studies 04 and 05, repeated as the first Y lemma of 06.
Integral coordinates are arbitrary common multiples of the rational
coordinates. The chosen rays have directions (1,0), (-1,1), (0,-1).
Their dihedral normal form takes the apex into u,v≥0, u+v<s. -/
def north (s u v : Int) : Box := ⟨u+v-s,s-v,v,s,u+v,s⟩
def east (s u v : Int) : Box := ⟨u,s,-s,v,u-s,s⟩
def west (s u v : Int) : Box := ⟨-s,u,-s,s,-s,u+v⟩
def cap (s r : Int) : Box := ⟨s-r,s,-s,r,-r,s⟩
def weight (s : Int) (k i : Nat) (p : Box) := (k:Int)*p.area=6*i*s^2

theorem rays {s u v : Int} (hu : 0≤u) (hv : 0≤v) (h : u+v<s) :
    (north s u v).ok ∧ (east s u v).ok ∧ (west s u v).ok ∧
    Covers (hex s) [north s u v,east s u v,west s u v] ∧
    (north s u v).area=2*(s-v)*(s-u-v) ∧
    (east s u v).area=2*(s-u)*(s+v)-v^2 ∧
    (west s u v).area=2*s^2+4*s*u+2*s*v-v^2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Box.ok,north];omega
  · simp [Box.ok,east];omega
  · simp [Box.ok,west];omega
  · intro q
    have := q.low;have := q.high
    simp only [mass,hex,north,east,west,Box.ind,Box.has];grind (splits:=40)
  all_goals simp only [north,east,west,Box.area];grind

theorem chord {s r : Int} {k i : Nat} (free : Free k) (hr : 0<r) (rs : r≤s)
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
    apply central free (small q (by grind)) (Rat.le_of_mul_le_mul_right (by grind) q) (6*i)
    apply canc (Rat.mul_pos q q)
    rw [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat]
    calc
      _ = (k:Rat)*(x*s)*(2*s+x*s) := by grind
      _ = _ := by rw [t];grind
  exact Rat.intCast_inj.mp (by grind : (r:Rat)=s)

theorem cubic {s v : Int} {k : Nat} (free : Free k) (lo : 0≤v) (hi : v<s)
    (i j : Int) (h : (k:Int)*(v^3+v^2*s)=s^2*(i*v+j*s)) : v=0 := by
  have q := castPos (by omega : 0<s)
  have a := congrArg (fun z : Int => (z:Rat)) h
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_add,Rat.intCast_natCast] at a
  have l : 0≤(v:Rat) := by simpa using Rat.intCast_le_intCast.mpr lo
  have u := Rat.intCast_lt_intCast.mpr hi
  let x := (v:Rat)/s
  have t : x*s=v := Rat.div_mul_cancel (by grind)
  have b : x=0 := by
    apply offset free (Rat.le_of_mul_le_mul_right (by grind) q) (small q (by grind)) i j
    apply canc (Rat.mul_pos (Rat.mul_pos q q) q)
    rw [←t] at a;grind
  have e : (v:Rat)=(↑(0:Int):Rat) := by grind
  exact Rat.intCast_inj.mp e

theorem fullY {s u v : Int} {k i j : Nat} (f : Free k) (big : 0<k)
    (hu : 0≤u) (hv : 0≤v) (h : u+v<s)
    (a : weight s k i (north s u v)) (b : weight s k j (west s u v)) :
    v=0 ∧ 1≤i ∧ 3*i≤k ∧ (k:Int)*(s-u)=3*i*s ∧
    Cong (north s u v) (east s u v) ∧
    Cong (tile (s-u) s 0) (east s u v) := by
  obtain ⟨_,_,_,_,an,_,aw⟩ := rays hu hv h
  unfold weight at a b
  rw [an] at a;rw [aw] at b
  have zeroV : v=0 := by
    apply cubic (s:=s) f hv (by omega) (8*k-6*j) (6*j+12*i-6*k)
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

theorem primeY {s u v : Int} {p i j : Nat} (hp : IsPrime p) (lo : 11≤p)
    (hu : 0≤u) (hv : 0≤v) (h : u+v<s)
    (a : weight s p i (north s u v)) (b : weight s p j (west s u v)) :
    v=0 ∧ 1≤i ∧ 3*i<p ∧ (p:Int)*(s-u)=3*i*s ∧
    Cong (north s u v) (east s u v) ∧ Cong (tile (s-u) s 0) (east s u v) := by
  obtain ⟨x,y,z,t⟩ := fullY (primeFree hp) (by omega) hu hv h a b
  have := hp.2 3 (by omega) (by omega)
  exact ⟨x,y,by omega,t⟩
#print axioms chord
#print axioms fullY
#print axioms primeY
end Junction
