import Plus.StepLawWeights
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1600000
variable {q : Nat} {d e f i j X Y : Int}

def Regular (q : Nat) (x : Int) := x=0 ∨ ¬(q:Int)∣x

theorem move (q : Nat) (l : 4<q) (k : Small i j) (x : Int) :
    ∃ y : Int, (q:Int)∣y-x ∧ Regular q y ∧ Regular q (y+i) ∧ Regular q (y+(i+j)) := by
  unfold Small at k
  have good (a : Int) (u : -4≤a) (v : a≤4) : Regular q a := by
    by_cases w : (q:Int)∣a
    · exact .inl (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs w (by omega))
    exact .inr w
  by_cases a : (q:Int)∣x
  · exact ⟨0,by simpa using Int.dvd_neg.mpr a,good _ (by omega) (by omega),
      good _ (by omega) (by omega),good _ (by omega) (by omega)⟩
  by_cases b : (q:Int)∣x+i
  · exact ⟨-i,Zig.viaD (Int.dvd_neg.mpr b) (by grind),good _ (by omega) (by omega),
      good _ (by omega) (by omega),good _ (by omega) (by omega)⟩
  by_cases c : (q:Int)∣x+(i+j)
  · exact ⟨-(i+j),Zig.viaD (Int.dvd_neg.mpr c) (by grind),good _ (by omega) (by omega),
      good _ (by omega) (by omega),good _ (by omega) (by omega)⟩
  exact ⟨x,by simp,.inr a,.inr b,.inr c⟩

theorem restore (h : IsPrime q) (l : 2<q) (u : ¬(q:Int)∣d)
    (a : (q:Int)∣Y-X) (b : Regular q Y) (m : 1+chi q d*chi q X≠0) :
    AllPowers q d Y := by
  rcases b with rfl|b
  · exact trivialRoot _ _
  rw [←chiCongr h l a] at m
  apply chiLift h l b u
  rcases chiUnit u with g|g <;> rcases chiUnit b with f|f <;> rw [g,f] at m ⊢ <;> omega

theorem outside (h : IsPrime q) (l : 4<q) (k : Small i j)
    (u : ¬(q:Int)∣d) (v : ¬(q:Int)∣e) (w : ¬(q:Int)∣f) :
    Projective q d e f i j := by
  have m : 2<q := by omega
  by_cases g : chi q d=chi q e ∧ chi q d=chi q f
  · apply atOne h (t:=0) <;> simp only [Int.zero_pow (by decide : 2≠0),Int.mul_zero,Int.add_zero]
    · exact chiLift h m u v g.1
    exact chiLift h m u w g.2
  obtain ⟨x,t⟩ := mixed h l k (chiUnit u) (chiUnit v) (chiUnit w) g
  obtain ⟨y,r,a,b,c⟩ := move q l k x
  unfold weight at t;rw [Int.add_zero] at t
  have s (j : Int) : (q:Int)∣y+j-(x+j) := Zig.viaD r (by grind)
  apply projectAffine h
  apply toAffine
  refine ⟨y,restore h m u r a ?_,restore h m v (s i) b ?_,restore h m w (s (i+j)) c ?_⟩
  · intro z;rw [z,Int.zero_mul,Int.zero_mul] at t;omega
  · intro z;rw [z,Int.mul_zero,Int.zero_mul] at t;omega
  intro z;rw [z,Int.mul_zero] at t;omega
end Local05
