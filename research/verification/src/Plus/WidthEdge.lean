import Plus.WidthLocal
open Mixed Poly
namespace Drift
set_option maxHeartbeats 1800000

variable {m n p : Nat} {t : Six Rat} {N : Dir → Six Rat} {u w : V Int}

/-- Any integral common multiplier for the six sides is enough. -/
def ClearsSides (m : Nat) (t : Six Rat) :=
  ∀ i, ∃ a : Int, (m:Rat)*get (C t) i=a

theorem parity (a b c d k : Int)
    (e : (a+d)*(2*b+(a-d))+(2*b+(a-d))*(2*c+(a-d))+
      (2*c+(a-d))*(a+d)-(a-d)^2=4*k) : 2∣a-d := by
  by_cases h : 2∣a-d
  · exact h
  obtain ⟨z,l⟩ : ∃ z : Int, a-d=2*z+1 := ⟨(a-d)/2,by omega⟩
  have r : a=2*z+1+d := by omega
  rw [r] at e
  have j : 4*(b*c+b*d+c*d+2*z*(b+c+d+z)+b+c+d+2*z-k)= -2 := by grind
  omega

theorem integral (i : Dir) (a : ClearsSides m t) (v : sides (C t)) (e : area t=6*(p:Rat)) :
    ∃ u : V Int, Clear m (localZ t i) u := by
  obtain ⟨A,x⟩ := a i;obtain ⟨B,y⟩ := a (nxt i)
  obtain ⟨C',z⟩ := a (prev i);obtain ⟨D',l⟩ := a (opp i)
  have k := (slots t i v).2.2.2
  rw [e] at k
  have j : 2∣A-D' := by
    apply parity A B C' D' (3*(p:Int)*m^2)
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,
      Rat.intCast_pow,Rat.intCast_ofNat,←x,←y,←z,←l]
    have g := congrArg (fun r : Rat => (m:Rat)^2*r) k
    dsimp only [localZ,Q] at g;grind
  obtain ⟨r,q⟩ := j
  have f := congrArg (fun i : Int => (i:Rat)) q
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat] at f
  refine ⟨⟨A-r,B+r,C'+r,r⟩,?_⟩
  simp only [Clear,localZ,Rat.intCast_add,Rat.intCast_sub];grind

/-- Study 32. Use local cyclic coordinates at the common side of the centre
and the opposite side of the neighbour. The latter already incorporates R.
The conclusion is a half-turn followed by an explicit translation. -/
theorem congruent (hp : IsPrime p) (i : Dir) (h : Complete t N)
    (e : area t=6*(p:Rat)) (lo : 0<m) (no : 0<n)
    (a : Clear m (localZ t i) u) (b : Clear n (localZ (N i) (opp i)) w)
    (r : Multiple p u w)
    (small : 144*(Nat.gcd m n)^2*(m*n)<p ∨ (60*(m*n)<p ∧ UnitLength p (get (C t) i))) :
    related t (turn (N i)) 1 := by
  obtain ⟨va,sa,_,ea⟩ := slots t i h.good
  obtain ⟨vb,sb,_,eb⟩ := slots (N i) (opp i) (h.valid i)
  have f := commonLength h.toJunctions i
  rw [h.equal i,e] at eb
  rw [e] at ea
  have z := (distanceTurn t (N i) i (h.equal i)).1
  obtain ⟨q,v⟩ := rigidTurn h i
  have k := turnBound h i
  apply v
  rw [←z]
  apply localTest hp a b va vb (by grind) (by grind) (by rw [sa,sb,f])
    (by rw [sa];exact h.strict i) lo no r (by rw [z];exact q) _ (by rw [sa];exact small)
  rw [z];rw [e] at k;grind
#print axioms integral
#print axioms congruent
end Drift
