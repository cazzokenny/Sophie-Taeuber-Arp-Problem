import Plus.NarLast
open Poly
namespace Narrow
set_option maxHeartbeats 2400000
variable {p : Nat} {n i j k X Y : Int}

theorem exit (hp : IsPrime p) (lp : 11≤p) (w : n<p) (m : 3*k<n)
    (l : 0<i) (r : 0<j) (s : j<k)
    (v : 0<X) (q : 0<Y) (a : Y<3*X) (b : 3*X+Y<6*n^2)
    (e : X*Y=18*j*p*n^2)
    (f : (3*X-Y)*(12*p*k+2*n^2-X-Y)=72*i*p*n^2) : False := by
  have u : 0<n := by omega
  rcases separate hp lp u w r (by omega) e f with ⟨⟨L,c⟩,⟨Z,d⟩⟩|⟨⟨L,c⟩,⟨Z,d⟩⟩
  · have t : Y=2*n^2-p*Z := by omega
    rw [c,t] at e
    rcases factors hp lp u w (by omega) (by omega) (.inl (by omega)) e with ⟨z,y⟩|⟨h,y⟩
    · rw [z] at t
      have q1 : Y=2*n^2 := by omega
      rw [q1] at f
      exact finalCase hp lp u w m l r (by omega) (by rw [c,y]) f
    exact mixed hp lp h y f (.inl ⟨c,t⟩)
  have t : X=2*n^2-p*Z := by omega
  rw [Int.mul_comm X Y,c,t] at e
  rcases factors hp lp u w (by omega) (by omega) (.inr (by omega)) e with ⟨z,y⟩|⟨h,y⟩
  · rw [z] at t;omega
  exact mixed hp lp h y f (.inr ⟨c,t⟩)
end Narrow
