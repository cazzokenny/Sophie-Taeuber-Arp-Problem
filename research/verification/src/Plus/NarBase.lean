import Plus.NarBasic
open Poly
namespace Narrow
set_option maxHeartbeats 2400000
variable {p : Nat} {n i k a v : Int}

theorem shortList (s : 3*k<n) (x : -3*k-n<v) (y : v<3*k)
    (e : v^2-9*k^2=n^2*a) : 0≤a ∧ a≤2 := by
  have w := Int.mul_pos (show 0<n-3*k by omega) (show 0<n+3*k by omega)
  have z := Int.mul_pos (show 0<3*k+n-v by omega) (show 0<3*k+n+v by omega)
  have u := Int.mul_lt_mul_of_pos_right s (show 0<n by omega)
  have t := Int.mul_pos (show 0<n by omega) (show 0<n by omega)
  have r : 0≤v*v := by
    rcases Int.le_total 0 v with h|h
    · exact Int.mul_nonneg h h
    have := Int.mul_nonneg (show 0≤ -v by omega) (show 0≤ -v by omega);grind
  have b : -1<a := Int.lt_of_mul_lt_mul_left (a:=n^2) (by grind) (by grind)
  have c : a<3 := Int.lt_of_mul_lt_mul_left (a:=n^2) (by grind) (by grind)
  omega

theorem noSquare (hp : IsPrime p) (lp : 11≤p) (w : n<p) (ev : 2∣n)
    (l : 0<i) (r : i<k) (s : 3*k<n)
    (e : (p:Int)*(9*k^2-v^2)=n^2*(v-3*k+6*i)) : False := by
  have g := between l r s w e
  have d : n^2 ∣ v^2-9*k^2 :=
    Zig.removeC (unit hp (by omega) w) (show n^2 ∣ (p:Int)*(v^2-9*k^2) from
      ⟨3*k-v-6*i,by grind⟩)
  obtain ⟨a,h⟩ := d
  have b := shortList s g.1 g.2 h
  have q := Int.mul_pos (show 0<n by omega) (show 0<n by omega)
  have f : (p:Int)*a=3*k-v-6*i := Int.eq_of_mul_eq_mul_left (show n^2≠0 by grind) (by grind)
  have t : 2∣v^2-9*k^2 := by
    obtain ⟨z,y⟩ := ev
    exact ⟨2*z^2*a,by rw [h,y];grind⟩
  have m : 2∣(p:Int)*a := by have := Zig.sq8 k;have := Zig.sq8 v;omega
  obtain ⟨u,o⟩ := prime23 hp lp
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with h0|h1|h2
  · rw [h0] at f h
    have b := Int.mul_pos (show 0<3*k-v by omega) (show 0<3*k+v by omega)
    grind
  · rw [h1] at m;omega
  rw [h2] at h f
  have := sq3 v;have := sq3 n;omega

theorem square (hp : IsPrime p) (lp : 11≤p) (w : n<p) (ev : 2∣n)
    (l : 0<i) (r : i<k) (s : 3*k<n) (q : Int)
    (h : q^2=(6*p*k+n^2)^2-24*p*i*n^2) : False := by
  obtain ⟨v,z⟩ := Trap.sign (d:=n^2) (a:=9*p*k^2+3*k*n^2-6*i*n^2)
    hp lp (show q^2-(n^2)^2=_ by rw [h];grind)
  exact noSquare (v:=v) hp lp w ev l r s
    (Int.eq_of_mul_eq_mul_left (show 4*(p:Int)≠0 by omega) (by grind))
end Narrow
