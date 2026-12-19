import Plus.LinkTheorem
open Poly Peel
namespace Link
set_option maxHeartbeats 2600000
variable {p m a b c e : Nat} {s r w h t : Rat}

/-- All rational offsets occur precisely at the values below. The strict
inequalities follow even though the model permits corner hits. -/
theorem criterion (hp : IsPrime p) (lp : 11≤p) (sm : 3*m<p) (lm : 2≤m) :
    Layout p m w h s r t a b c e ↔
    w=1 ∧ p*h=3*(m:Rat) ∧ 2*t=h ∧ t<s ∧ t<r ∧ s+r<1 ∧
    8*m*s=8*a+m*h ∧ 8*m*r=8*b+m*h ∧ c=e ∧ a+b+2*c=m := by
  constructor
  · intro f
    obtain ⟨W,H,T,x,y⟩ := f.classify hp lp sm
    obtain ⟨_,_,d,k,_⟩ := f.bases hp lp sm
    have Z := f.box
    have A := f.left;have B := f.right
    rw [capR (Rat.le_of_lt x)] at A
    rw [capR (Rat.le_of_lt y)] at B
    have E := congrArg (fun z : Rat => z*s) H
    have F := congrArg (fun z : Rat => z*r) H
    have G := congrArg (fun z : Rat => z*h) H
    dsimp only at E F G
    rw [←T] at E F G A B ⊢
    exact ⟨W,by grind,by grind,by grind,y,by grind,by grind,by grind,d,k⟩
  rintro ⟨W,H,T,x,y,z,E,F,rfl,K⟩
  have P := Rat.natCast_pos.mpr (show 0<p by omega)
  have M := Rat.natCast_pos.mpr (show 0<m by omega)
  have q : 0<h := small P (by grind)
  have G := congrArg (fun v : Rat => v*h) H
  have R := congrArg (fun v : Rat => v*r) H
  have S := congrArg (fun v : Rat => v*s) H
  have J := congrArg (fun v : Nat => (v:Rat)) K
  dsimp only at G R S J
  rw [Rat.natCast_add,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at J
  refine ⟨.inl ⟨W,H⟩,by grind,?_,?_,?_,?_⟩
  all_goals
    first | rw [capR (show h-t≤s by grind)] | rw [capR (show t≤r by grind)]
    rw [←T] at G R S E F H
    try rw [←T]
    subst w
    grind

/-- An actual example with two junctions. Unit scale, p = 71 and m = 7. -/
theorem witness : Layout 71 7 1 (21/71) (3/7+21/568) (2/7+21/568) (21/142) 3 2 1 1 := by
  apply (criterion (by
    constructor
    · decide
    intro i lo hi
    have t : ∀ i ∈ List.range 71, 1<i → 71%i≠0 := by decide +kernel
    exact t i (List.mem_range.mpr hi) lo) (by decide) (by decide) (by decide)).mpr
  decide +kernel
#print axioms criterion
#print axioms witness
end Link
