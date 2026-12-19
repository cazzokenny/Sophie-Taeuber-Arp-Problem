import Plus.TrapBranch
open Poly Peel
namespace Trap
set_option maxHeartbeats 1600000
variable {p m : Nat} {u d : Rat}
theorem peelRun (P : 0<p) (M : 0<m) (w : Width p m u) (h : 3*m^2<2*p)
    (D : (m:Rat)*d=1) (l : 0<d) (n : Nat) (v : 0<n) :
    ∃ r xs, u<r ∧ Long p m n r ∧ Branch Single p u n r xs ∧ xs.length=n := by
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
    refine ⟨r+d,.box u d::xs,by grind,?_,Branch.leg (i:=1) (xs:=[.box u d]) l
      (by decide) a ⟨rfl,rfl⟩ b,by simp [e]⟩
    unfold Long at g ⊢
    rw [Rat.natCast_add,show 2*p*m*(r+d)=2*p*m*r+2*p*(m*d) by grind,g,D];grind

theorem criterion (hp : IsPrime p) (lp : 11≤p) (w : 3*m<p)
    (t : 2≤m) (W : Width p m u) :
    (∃ xs, Third Single p m u xs ∧ xs.length=m) ↔ 3*m^2<2*p := by
  constructor
  · rintro ⟨xs,f,_⟩
    exact (pair hp lp w W f).2
  intro h
  have P : 0<p := by omega
  have M : 0<m := by omega
  have b := Rat.natCast_pos.mpr M
  have a := Rat.natCast_pos.mpr P
  let d := (m:Rat)⁻¹
  have D : (m:Rat)*d=1 := Rat.mul_inv_cancel _ (by grind)
  have L : 0<d := small b (by grind)
  obtain ⟨r,xs,x,R,f,e⟩ := peelRun P M W h D L 1 (by decide)
  obtain ⟨s,ys,y,S,g,k⟩ := peelRun P M W h D L (m-1) (by omega)
  refine ⟨xs++ys,.inr ⟨1,m-1,r,s,xs,ys,by omega,by omega,by omega,x,y,?_,R,S,f,g,rfl⟩,
    by rw [List.length_append];omega⟩
  apply canc (Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) a) b)
  unfold Width at W;unfold Long at R S
  rw [castSub (show 1≤m by omega)] at S
  have G := congrArg (fun z : Rat => 2*m*z) W;dsimp only at G;grind
#print axioms criterion
end Trap
