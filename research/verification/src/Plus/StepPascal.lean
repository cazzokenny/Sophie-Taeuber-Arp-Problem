import Plus.ZigClear
import Plus.ZigHeight
open Poly
namespace Gaps05
set_option maxHeartbeats 1200000

/-- The n-th binomial transform evaluated at the origin. -/
def pas : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n+1, f => pas n (fun j => f j + f (j+1))

theorem linear (n : Nat) (f g : Nat → Int) (a : Int) :
    pas n (fun j => a*f j + g j) = a*pas n f + pas n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pas]
    rw [←ih]
    congr 1
    funext j
    dsimp only
    grind

theorem scalar (n : Nat) (f : Nat → Int) (a : Int) :
    pas n (fun j => a*f j) = a*pas n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [pas,←Int.mul_add]
    apply ih

theorem moment (n : Nat) (f : Nat → Int) :
    pas (n+1) (fun j => (j:Int)*f j) = ((n:Int)+1)*pas n (fun j => f (j+1)) := by
  induction n generalizing f with
  | zero => simp [pas]
  | succ n ih =>
    rw [pas]
    let g (j : Nat) := f j + f (j+1)
    have e : (fun j : Nat => (j:Int)*f j + (↑(j+1:Nat):Int)*f (j+1)) =
        fun j : Nat => 1*((j:Int)*g j) + f (j+1) := by
      funext j; simp only [g,Int.natCast_add,Int.natCast_one];grind
    rw [e,linear,ih]
    simp only [pas,g,Int.natCast_add,Int.natCast_one]
    grind

theorem restrict (n : Nat) (f g : Nat → Int) (e : ∀ j, j≤n → f j=g j) :
    pas n f=pas n g := by
  induction n generalizing f g with
  | zero => exact e 0 (by omega)
  | succ n ih =>
    apply ih
    intro j l;dsimp only;rw [e j (by omega),e (j+1) (by omega)]

theorem spike {p : Nat} (hp : IsPrime p) (k : Nat) (l : 0<k) (u : k<p) (v : Int) :
    (p:Int) ∣ pas p (fun j => if j=k then v else 0) := by
  let f (j : Nat) := if j=k then v else 0
  have e : (fun j : Nat => (j:Int)*f j) = fun j => (k:Int)*f j := by
    funext j;unfold f;split <;> grind
  have h := moment (p-1) f
  rw [show p-1+1=p by omega,e,scalar,show (↑(p-1:Nat):Int)+1=p by omega] at h
  exact Zig.remove hp (a:=k) (fun d => Junction.nondiv l u (Int.natCast_dvd_natCast.mp d))
    ⟨_,h⟩

theorem endpoints (n : Nat) (f : Nat → Int) (h : ∀ j, 0<j → j<n+1 → f j=0) :
    pas (n+1) f=f 0+f (n+1) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pas,ih]
    · simp only [h 1 (by omega) (by omega),h (n+1) (by omega) (by omega)];omega
    intro j l u
    dsimp only;rw [h j l (by omega),h (j+1) (by omega) (by omega)];omega

theorem freshman {p : Nat} (hp : IsPrime p) (f : Nat → Int) :
    (p:Int) ∣ pas p f - (f 0+f p) := by
  have b := hp.1
  suffices ∀ m, m<p → ∀ g : Nat → Int, (∀ j, m<j → j<p → g j=0) →
      (p:Int) ∣ pas p g - (g 0+g p) from this (p-1) (by omega) f (by intros;omega)
  intro m
  induction m with
  | zero =>
    intro _ g h
    have e := endpoints (p-1) g (by rw [show p-1+1=p by omega];exact h)
    rw [show p-1+1=p by omega] at e
    rw [e,Int.sub_self];exact Int.dvd_zero _
  | succ m ih =>
    intro u g h
    let s (j : Nat) := if j=m+1 then g (m+1) else 0
    let t (j : Nat) := g j - s j
    have e := ih (by omega) t (by
      intro j a c
      unfold t s;split
      · grind
      rw [h j (by omega) c];omega)
    have a : g = fun j => 1*s j+t j := by funext j;unfold t;grind
    have x := congrArg (pas p) a
    rw [linear,Int.one_mul] at x
    have t0 : t 0=g 0 := by simp [t,s]
    have tp : t p=g p := by simp [t,s,show p≠m+1 by omega]
    rw [t0,tp] at e
    exact Zig.viaD (Int.dvd_add (spike hp (m+1) (by omega) u (g (m+1))) e)
      (by change pas p s + _ = _;omega)
end Gaps05
