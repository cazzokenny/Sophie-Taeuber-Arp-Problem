import Plus.TrapBranch
open Poly Peel Trap
namespace Link
set_option maxHeartbeats 2100000
variable {p : Nat} {M A B X Y j n i : Int}
theorem apart (hp : IsPrime p) (lp : 11≤p) (l : 0<M) (w : 3*M<p)
    (J : 0<j) (small : j<p) (e : A*B=18*j*p*M^2)
    (c : (p:Int)∣A) (d : (p:Int)∣B) : False := by
  obtain ⟨L,h⟩ := c
  obtain ⟨Z,k⟩ := d
  have f : (p:Int)∣6*M^2*(3*j) :=
    ⟨L*Z,Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by rw [h,k] at e;grind)⟩
  have g := Zig.removeC (removeP hp lp l w).symm f
  have h1 := Zig.remove hp (a:=3) (fun t => by
    have := Int.le_of_dvd (by decide : (0:Int)<3) t;omega) g
  have := Int.le_of_dvd J h1
  omega

theorem wider (hp : IsPrime p) (lp : 11≤p) (l : 0<M) (w : 3*M<p)
    (J : 0<j) (small : j<p)
    (a : 0<X) (x : X<6*M^2) (b : 0<Y) (y : Y<9*M^2)
    (e : X*Y=18*j*p*M^2)
    (f : (3*X-Y)*(4*p*n+6*M^2-X-Y)=72*i*p*M^2) :
    (p:Int)∣X ∧ Y=6*M^2 := by
  have u := Int.mul_pos l l
  have d : (p:Int)∣X*Y := ⟨18*j*M^2,by grind⟩
  have c : (p:Int)∣(3*X-Y)*(4*p*n+6*M^2-X-Y) := ⟨72*i*M^2,by grind⟩
  have q : ¬(p:Int)∣3*X-Y := by
    intro k
    apply apart hp lp l w J small e
    · by_cases t : (p:Int)∣X
      · exact t
      have g := Zig.remove hp t d
      have s := Int.dvd_add k g
      rw [show 3*X-Y+Y=3*X by grind] at s
      exact Zig.remove hp (a:=3) (fun h => by
        have := Int.le_of_dvd (show (0:Int)<3 by decide) h;omega) s
    · by_cases t : (p:Int)∣X
      · have s := Int.dvd_sub (Int.dvd_mul_of_dvd_right t : (p:Int)∣3*X) k
        rw [show 3*X-(3*X-Y)=Y by grind] at s
        exact s
      exact Zig.remove hp t d
  have g := Zig.remove hp q c
  have z : (p:Int)∣X+Y-6*M^2 := by
    obtain ⟨v,v1⟩ := g
    exact ⟨4*n-v,by grind⟩
  by_cases r : (p:Int)∣X
  · exact ⟨r,force hp lp l w a (by grind) b y e r
      (by rw [show Y-6*M^2=X+Y-6*M^2-X by grind];exact Int.dvd_sub z r)⟩
  have g1 := force hp lp l w b y a (by grind) (j:=j) (by rw [Int.mul_comm Y X,e])
    (Zig.remove hp r d)
    (by rw [show X-6*M^2=X+Y-6*M^2-Y by grind];exact Int.dvd_sub z (Zig.remove hp r d))
  omega

theorem lastOdd (hp : IsPrime p) (l : 0<M) (w : 3*M<p)
    (N : 2*n<M) (odd : ¬2∣M) (J : 0<j) (k : j<n)
    (e : X*(6*M^2)=18*(4*j)*p*M^2)
    (f : (3*X-6*M^2)*(4*p*(4*n)+6*M^2-X-6*M^2)=72*(4*i)*p*M^2) : False := by
  have u := Int.mul_pos l l
  have g : X=12*p*j := Int.eq_of_mul_eq_mul_left (show 6*M^2≠0 by grind) (by grind)
  rw [g] at f
  have F : (6*p*j-M^2)*(4*n-3*j)=12*i*M^2 :=
    Int.eq_of_mul_eq_mul_left (show 24*(p:Int)≠0 by omega) (by grind)
  have prime2 : IsPrime 2 := by constructor;decide;intro a i j;omega
  have R : M^2∣3*j*(4*n-3*j) := Zig.removeC (a:=2*p)
    (by
      rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast]
      exact (((Junction.cop prime2 (show ¬2∣M.natAbs by omega)).mul_left
        (primeUnit hp (show 0<M.natAbs by omega) (by omega))).pow_right 2).symm)
    (show M^2∣2*(p:Int)*(3*j*(4*n-3*j)) from ⟨12*i+(4*n-3*j),by grind⟩)
  have h1 := Int.le_of_dvd (Int.mul_pos (show 0<3*j by omega) (show 0<4*n-3*j by omega)) R
  have h2 := Int.mul_pos (show 0<M-2*n by omega) (show 0<M+2*n by omega)
  have h3 : 0≤(2*n-3*j)*(2*n-3*j) := by
    rcases Int.le_total 0 (2*n-3*j) with h|h
    · exact Int.mul_nonneg h h
    have := Int.mul_nonneg (show 0≤3*j-2*n by omega) (show 0≤3*j-2*n by omega);grind
  grind
end Link
