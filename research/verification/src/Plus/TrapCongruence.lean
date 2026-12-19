import Plus.TrapProduct
open Poly
namespace Trap
set_option maxHeartbeats 1700000
variable {p : Nat} {M X Y j n i : Int}

theorem residues (hp : IsPrime p) (lp : 11≤p) (l : 0<M) (w : 3*M<p)
    (J : 0<j) (small : j<M)
    (a : 0<X) (x : X<6*M^2) (b : 0<Y) (y : Y<9*M^2)
    (e : X*Y=18*j*p*M^2)
    (f : (3*X-Y)*(4*p*n+6*M^2-X-Y)=72*i*p*M^2) :
    (p:Int)∣X ∧ Y=6*M^2 := by
  have u := Int.mul_pos l l
  have d : (p:Int)∣X*Y := ⟨18*j*M^2,by grind⟩
  have c : (p:Int)∣(3*X-Y)*(4*p*n+6*M^2-X-Y) := ⟨72*i*M^2,by grind⟩
  have q : ¬(p:Int)∣3*X-Y := by
    intro k
    apply notBoth hp lp l w J small e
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
#print axioms residues
end Trap
