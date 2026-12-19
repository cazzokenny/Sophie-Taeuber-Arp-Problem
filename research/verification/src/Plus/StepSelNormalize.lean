import Plus.StepSelCovering
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {d e f : Int}

theorem extractSquare (n : Nat) (z : Int) (e : z.natAbs=n) (l : z≠0) :
    ∃ a m : Int,Free a ∧ m≠0 ∧ z=a*m^2 := by
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    by_cases k : Free z
    · exact ⟨z,1,k,by decide,by simp⟩
    have t : ∃ q : Nat,IsPrime q ∧ (q:Int)^2∣z := by
      apply Classical.byContradiction;intro w
      exact k (fun q g h => w ⟨q,g,h⟩)
    obtain ⟨q,b,m,r⟩ := t
    have u : m≠0 := by intro v;apply l;rw [r,v];simp
    have g := b.1
    have j : m.natAbs<n := by
      rw [←e,r,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      have a := Nat.one_lt_pow (by decide : 2≠0) (by omega : 1<q)
      have h := Nat.mul_lt_mul_of_pos_right a (Int.natAbs_pos.mpr u)
      simpa using h
    obtain ⟨a,v,h,y,w⟩ := ih _ j m rfl u
    exact ⟨a,q*v,h,Int.mul_ne_zero (by omega) y,by rw [r,w];grind⟩

theorem normalize {x : Rat} (l : x≠0) : ∃ d : Int,Free d ∧ Same x (d:Rat) := by
  obtain ⟨a,b,k,h⟩ := Scalars.existsRep x
  have t := castNZ Rat k
  have v : a≠0 := fun e => Domain.prod t l (by rw [h,e];rfl)
  obtain ⟨d,m,g,u,w⟩ := extractSquare _ _ rfl (Int.mul_ne_zero v k)
  have r : Same x ((a*b:Int):Rat) := ⟨b,t,by rw [Rat.intCast_mul,←h];grind⟩
  have p : Same (d:Rat) ((a*b:Int):Rat) := ⟨m,castNZ Rat u,by rw [w];grind⟩
  exact ⟨d,g,r.chain p.rev⟩

theorem uniqueFree (h : Free d) (k : Free e) (g : Same (d:Rat) (e:Rat)) : d=e := by
  obtain ⟨x,_,t⟩ := g;exact uniqueSquarefree h k x (by grind)

theorem integralFactor (h : Free d) (k : e≠0) (g : Same (d:Rat) (e:Rat)) :
    ∃ a : Int,0<a ∧ e=d*a^2 := by
  obtain ⟨x,_,t⟩ := g
  let y := if 0≤x then x else -x
  have pos : 0≤y := by unfold y;split <;> grind
  have w : y^2=x*x := by unfold y;split <;> grind
  obtain ⟨a,b,l,v,s⟩ := Junction.reduced pos
  have eq : d*(a:Int)^2=e*(b:Int)^2 := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_natCast]
    rw [←s,←t,←w];grind
  have b₁ := smallDenominator h l v eq
  have r : e=d*(a:Int)^2 := by simpa [b₁] using eq.symm
  have u : a≠0 := fun m => k (by rw [r,m];simp)
  exact ⟨a,by omega,r⟩
end Sel05
