import Plus.NarChain
open Poly Peel
namespace Narrow
set_option maxHeartbeats 1800000
variable {p m n : Nat} {u r d : Rat}

theorem make (P : 0<p) (M : 0<m) (w : Width p m u) (h : m^2<6*p)
    (D : (m:Rat)*d=3) (l : 0<d) (n : Nat) (v : 0<n) :
    ∃ r xs, u<r ∧ Long p m n r ∧ Trap.Branch Trap.Single p u n r xs ∧ xs.length=n := by
  have a : p*u*d=3*(↑(1:Nat):Rat) := by
    unfold Width at w;rw [w];grind
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · subst n
      have g : Long p m 1 (d+u/2) := by
        unfold Long;unfold Width at w
        have A := congrArg (fun y : Rat => 2*p*y) D
        have B := congrArg (fun y : Rat => m*y) w
        have T := Rat.div_mul_cancel (a:=u) (by decide : (2:Rat)≠0)
        dsimp only at A B
        rw [show 2*p*m*(d+u/2)=2*p*(m*d)+p*m*(u/2*2) by grind,T];grind
      have k := (threshold P M w g).mpr h
      exact ⟨_,_,k,g,.leaf k,rfl⟩
    obtain ⟨r,xs,R,g,b,e⟩ := ih (by omega)
    refine ⟨r+d,.box u d::xs,by grind,?_,Trap.Branch.leg (i:=1) (xs:=[.box u d]) l
      (by decide) a ⟨rfl,rfl⟩ b,by simp [e]⟩
    unfold Long at g ⊢
    rw [Rat.natCast_add,show 2*p*m*(r+d)=2*p*m*r+2*p*(m*d) by grind,g,D];grind

/-- Study 11, sections 10 and 11. For necessity every off-chain relation
    is allowed. For sufficiency the detached boxes need no subdivision. -/
theorem narrow (hp : IsPrime p) (lp : 11≤p) (w : m<p) (ev : 2∣m) (l : 0<n)
    (v : 3*n<m) (W : Width p m u) (R : Long p m n r) :
    ¬Trap.Base p n r ∧ ¬Trap.FullY p n u r ∧
    (∀ B xs, Trap.Branch B p u n r xs → m^2<6*p) ∧
    ((∃ xs, Trap.Branch Trap.Single p u n r xs ∧ xs.length=n) ↔ m^2<6*p) := by
  have P : 0<p := by omega
  have M : 0<m := by omega
  have t (B xs) (f : Trap.Branch B p u n r xs) : m^2<6*p := by
    obtain ⟨_,a,b,_⟩ := terminal hp lp w ev v W R f
    exact (threshold P M W b).mp a
  have q := obstruction hp lp w ev v W R
  refine ⟨q.1,q.2,t,fun ⟨xs,b,_⟩ => t _ xs b,?_⟩
  intro g
  have b := Rat.natCast_pos.mpr M
  let d := 3/(m:Rat)
  have D : (m:Rat)*d=3 := by rw [Rat.mul_comm];exact Rat.div_mul_cancel (by grind)
  have L : 0<d := small b (by grind)
  obtain ⟨y,xs,_,a,f,e⟩ := make P M W g D L n l
  rw [unique P M a R] at f
  exact ⟨xs,f,e⟩
end Narrow
