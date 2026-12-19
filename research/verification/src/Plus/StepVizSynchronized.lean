import Plus.StepVizTile
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly Exact
variable {p m r : Nat} {x y : Rat}
theorem denomUnit (h : IsPrime p) (l : 73≤p) : ¬(p:Int)∣side := by
  have n (a : Nat) (u : 0<a) (v : a≤30) := smallNat u (by omega : a<p)
  rw [show side=(24:Nat)*(24:Nat)*(7:Nat)*(10:Nat)*(10:Nat)*(11:Nat) by decide]
  repeat' first | apply Local05.unitMul h | exact n _ (by decide) (by decide)

theorem widthUnits (h : IsPrime p) (l : 73≤p) (i : Face) :
    ¬(p:Int)∣wide i ∧ ¬(p:Int)∣high i := by
  have u := denomUnit h l
  by_cases k : i=0
  · simp only [k,wide,high,if_true,Int.dvd_neg];exact ⟨u,u⟩
  have w := Local05.unitMul h u u
  rw [←(geometry i k).2.2] at w
  exact ⟨fun t => w (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right t)),
    fun t => w (Int.dvd_mul_of_dvd_right t)⟩

theorem scaledUnit (h : IsPrime p) (l : 73≤p) (t : LocalUnit p x) {a : Int}
    (v : ¬(p:Int)∣a) : LocalUnit p ((a:Rat)*(x/side)) := by
  have r : LocalUnit p ((a:Rat)/side) := by
    refine ⟨a,side,v,denomUnit h l,?_⟩
    have := sidePos;rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  rw [show (a:Rat)*(x/side)=x*(a/side) by simp only [Rat.div_def];grind]
  exact t.mul h r

theorem scaledPole (h : IsPrime p) (l : 73≤p) (t : LocalUnit p ((p:Rat)*x)) {a : Int}
    (v : ¬(p:Int)∣a) : LocalUnit p ((p:Rat)*((a:Rat)*(x/side))) := by
  rw [show (p:Rat)*((a:Rat)*(x/side))=a*((p*x)/side) by simp only [Rat.div_def];grind]
  exact scaledUnit h l t v

theorem allSpans (h : IsPrime p) (l : 73≤p) (t : Sync p x y) :
    (∀ i,LocalUnit p (template x y (i,false)) ∧ LocalUnit p ((p:Rat)*template x y (i,true))) ∨
    (∀ i,LocalUnit p ((p:Rat)*template x y (i,false)) ∧ LocalUnit p (template x y (i,true))) := by
  rcases t with ⟨u,v⟩|⟨u,v⟩
  · left;exact fun i => ⟨scaledUnit h l u (widthUnits h l i).1,scaledPole h l v (widthUnits h l i).2⟩
  right;exact fun i => ⟨scaledPole h l u (widthUnits h l i).1,scaledUnit h l v (widthUnits h l i).2⟩

theorem exactPole (hp : IsPrime p) (t : LocalUnit p ((p:Rat)*x)) : ¬ LocalUnit p x := by
  rintro ⟨a,b,_,g,y⟩
  obtain ⟨c,d,u,_,z⟩ := t
  have e : b*c=(p:Int)*(d*a) := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,←y,←z]
    grind
  exact u (by
    have h : (p:Int)∣b*c := ⟨_,e⟩
    exact Zig.remove hp g h)
end Frame09
