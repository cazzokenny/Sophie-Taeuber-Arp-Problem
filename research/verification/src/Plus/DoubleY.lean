import Plus.DoubleWeights
open Contact Poly Peel
namespace Fork
set_option maxHeartbeats 1400000
variable {k i j w : Nat} {h u v : Rat}
theorem special (a : 7*h=3) (b : 7*u=4) (c : 7*v=4) :
    7*tip h u=9 ∧ 7*tip h v=9 ∧ 7*roof h u v=3 := by
  unfold tip roof
  rw [show max (u-h) 0=u-h by grind,show max (u-1) 0=0 by grind,
      show max (v-h) 0=v-h by grind,show max (v-1) 0=0 by grind]
  have f := congrArg (fun t : Rat => t*h) a
  have g := congrArg (fun t : Rat => t*h) b
  have j := congrArg (fun t : Rat => t*h) c
  dsimp only at f g j;grind

theorem rareFit (p : 0<k) (w : Rare k h u v) : Compatible k h u v := by
  obtain ⟨a,b,c,t,rfl⟩ := w
  obtain ⟨x,y,z⟩ := special a b c
  have i := congrArg (fun u : Rat => u*t) x
  have j := congrArg (fun u : Rat => u*t) y
  have r := congrArg (fun u : Rat => u*t) z
  dsimp only at i j r
  refine ⟨3*t,3*t,t,by omega,by omega,by omega,by omega,?_⟩
  constructor <;> simp only [Rat.natCast_mul,Rat.natCast_ofNat] <;> grind

/-- The normalized double-Y classification in Studies 04 and 05. -/
theorem doubleY (p : 0<k) (f : Junction.Free k) (b : Domain h u v) :
    Compatible k h u v ↔ Main k h u v ∨ Rare k h u v := by
  constructor
  · rintro ⟨i,j,w,_,_,_,_,a⟩
    by_cases y : u≤h
    · exact .inl (naturalBranch p a b (smallBranch f a b y))
    by_cases t : v≤h
    · exact False.elim (noMiddle f a b (by grind) t)
    obtain ⟨h1,u1,v1⟩ := largeBranch f a b (by grind)
    refine .inr ⟨h1,u1,v1,w,?_⟩
    have z := (special h1 u1 v1).2.2
    have m := congrArg (fun t : Rat => t*k) z
    dsimp only at m
    have u := a.above
    apply Rat.natCast_inj.mp
    rw [Rat.natCast_mul,Rat.natCast_ofNat];grind
  · rintro (e|e)
    · exact mainFit p b e
    exact rareFit p e
#print axioms doubleY
end Fork
