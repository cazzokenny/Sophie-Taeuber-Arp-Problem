import Plus.LinkOdd
import Plus.LinkScaled
open Poly Peel Trap
namespace Link
set_option maxHeartbeats 2300000
variable {p m n i j : Nat} {r s t u : Rat}

def Long (p m n : Nat) (r : Rat) := 4*p*m*r=3*(m:Rat)^2+8*p*n
def Short (p m : Nat) (u : Rat) := 2*p*u=3*(m:Rat)

theorem slopingOdd {q : Rat} (hp : IsPrime p) (lp : 11≤p) (w : 3*m<p)
    (N : 2*n<m) (odd : ¬2∣m) (J : 0<j) (S : j<n)
    (l : 0<s) (d : s<q) (h : q<u)
    (W : Short p m u) (R : Long p m n r)
    (a : p*s*(2*(r-q)+s)=6*(i:Rat))
    (b : p*(q^2-s^2)=6*(j:Rat)) : False := by
  unfold Short at W;unfold Long at R
  have g := Rat.natCast_pos.mpr (show 0<m by omega)
  have v := Rat.natCast_pos.mpr (show 0<p by omega)
  have f := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) v) g
  apply scaledOdd (i:=i) (U:=2*p*m*s) (V:=2*p*m*q) hp lp w N odd J S
    (Rat.mul_pos f l) (Rat.mul_lt_mul_of_pos_left d f)
  · have e := Rat.mul_lt_mul_of_pos_left h f
    rw [show 2*(p:Rat)*m*u=3*(m:Rat)^2 by rw [show 2*(p:Rat)*m*u=2*p*u*m by grind,W];grind] at e
    exact e
  · have e := congrArg (fun z : Rat => 4*p*(m:Rat)^2*z) a
    dsimp only at e
    rw [show 8*p*n+3*(m:Rat)^2=4*p*m*r by grind];grind
  · have e := congrArg (fun z : Rat => 4*p*(m:Rat)^2*z) b
    dsimp only at e;grind

theorem half (hp : IsPrime p) (lp : 11≤p) (w : 3*m<p) (N : 2*n≤m)
    (W : Short p m u) (R : Long p m n r) :
    ¬ Base p n r ∧ ¬ FullY p n u r := by
  by_cases z : 2∣m
  · obtain ⟨k,rfl⟩ := z
    unfold Short at W;unfold Long at R
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at W R
    exact lemma3 (m:=k) hp lp (by omega) (by omega) (by grind) (by grind)
  have K : 2*n<m := by omega
  constructor
  · rintro ⟨i,y,l,d,x,g⟩
    unfold Long at R
    apply wideCut (i:=4*i) (n:=4*n) (r:=2*r) (z:=2*y) hp lp w (by omega) (by omega)
      (by omega) (by omega) z
    · rw [Rat.natCast_mul,Rat.natCast_ofNat];grind
    · grind
    · rw [Rat.natCast_mul,Rat.natCast_ofNat];grind
  rintro ⟨s,t,i,j,l,d,x,y,I,J,S,⟨_,a,b⟩|⟨v,a,b⟩⟩
  · unfold Short at W
    apply boxY (i:=4*i) (j:=4*j) (w:=2*u) (s:=2*s) (t:=2*t) hp lp w
      (.inr (by grind)) (by grind) (by grind)
    all_goals rw [Rat.natCast_mul,Rat.natCast_ofNat];grind
  exact slopingOdd (q:=r-t) hp lp w K z J (by omega) l (by grind) (by grind) W R
    (by rw [show r-(r-t)=t by grind];exact a) b

theorem lastPiece {B : Boxes} {xs : List Tile} (hp : IsPrime p) (lp : 11≤p)
    (w : 3*m<p) (W : Short p m u)
    (f : Branch B p u n r xs) (L : Long p m n r) (N : 2*n≤m) :
    ∃ t, u<t ∧ Long p m 1 t ∧ Tile.trapezoid u t∈xs := by
  induction f with
  | @leaf r h => exact ⟨r,h,L,by simp⟩
  | @leg n i r d xs ys _ _ a _ _ ih =>
    have D : (m:Rat)*d=2*i := by
      unfold Short at W
      have g := congrArg (fun x : Rat => x*d) W
      dsimp only at g;grind
    have t : Long p m n r := by
      unfold Long at L ⊢;rw [Rat.natCast_add] at L
      have e := congrArg (fun x : Rat => 4*p*x) D;dsimp only at e;grind
    obtain ⟨q,z,y,b⟩ := ih t (by omega)
    exact ⟨q,z,y,List.mem_append_right _ b⟩
  | base h => exact False.elim ((half hp lp w N W L).1 h)
  | tri h => exact False.elim (noTriangle hp lp h)
  | full h => exact False.elim ((half hp lp w N W L).2 h)

theorem sharedShape {B D : Boxes} {xs ys : List Tile} (hp : IsPrime p) (lp : 11≤p)
    (pos : 0<m) (w : 3*m<p) (W : Short p m u) (L : Long p m n r) (N : 2*n≤m)
    (a : Branch B p u n r xs) (b : Branch D p u n r ys) :
    ∃ t, Tile.trapezoid u t∈xs ∧ Tile.trapezoid u t∈ys := by
  obtain ⟨t,_,x,h⟩ := lastPiece hp lp w W a L N
  obtain ⟨v,_,y,g⟩ := lastPiece hp lp w W b L N
  have f := Rat.mul_pos (Rat.mul_pos (show (0:Rat)<4 by grind)
    (Rat.natCast_pos.mpr (show 0<p by omega))) (Rat.natCast_pos.mpr pos)
  unfold Long at x y
  rw [show v=t by exact canc f (by grind)] at g
  exact ⟨t,h,g⟩
#print axioms half
#print axioms sharedShape
end Link
