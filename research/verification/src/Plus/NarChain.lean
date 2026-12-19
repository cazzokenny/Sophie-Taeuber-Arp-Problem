import Plus.NarSloping
import Plus.NarStraight
open Poly Peel
namespace Narrow
set_option maxHeartbeats 2000000
variable {p m n i : Nat} {r z s t u : Rat}

theorem obstruction (hp : IsPrime p) (lp : 11≤p) (w : m<p) (ev : 2∣m)
    (v : 3*n<m) (W : Width p m u) (R : Long p m n r) :
    ¬Trap.Base p n r ∧ ¬Trap.FullY p n u r := by
  constructor
  · rintro ⟨i,z,l,d,x,y⟩
    exact noBase hp lp w ev l d v R x y
  rintro ⟨s,t,i,j,l,d,x,y,I,J,S,⟨_,a,b⟩|⟨q,a,b⟩⟩
  · exact straight hp w W l d a b
  exact sloping (q:=r-t) hp lp w v I J (by omega) l (by grind) (by grind) W R
    (by rw [show r-(r-t)=t by grind];exact a) b

theorem reduce (W : Width p m u) (R : Long p m (n+i) (r+s)) (a : p*u*s=3*(i:Rat)) :
    Long p m n r := by
  unfold Width at W;rw [W] at a
  unfold Long at R ⊢;rw [Rat.natCast_add] at R
  have b := congrArg (fun x : Rat => 2*p*x) a;dsimp only at b;grind

theorem terminal {xs : List Trap.Tile} {B : Trap.Boxes}
    (hp : IsPrime p) (lp : 11≤p) (w : m<p) (ev : 2∣m)
    (v : 3*n<m) (W : Width p m u) (R : Long p m n r) (f : Trap.Branch B p u n r xs) :
    ∃ t, u<t ∧ Long p m 1 t ∧ Trap.Tile.trapezoid u t∈xs := by
  induction f with
  | leaf h => exact ⟨_,h,R,by simp⟩
  | leg _ _ a _ _ ih =>
    obtain ⟨y,l,z,g⟩ := ih (by omega) (reduce W R a)
    exact ⟨y,l,z,List.mem_append_right _ g⟩
  | base h => exact False.elim ((obstruction hp lp w ev v W R).1 h)
  | tri h => exact False.elim (Trap.noTriangle hp lp h)
  | full h => exact False.elim ((obstruction hp lp w ev v W R).2 h)

theorem unique (P : 0<p) (M : 0<m) (a : Long p m n r) (b : Long p m n s) : r=s := by
  have h := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) (Rat.natCast_pos.mpr P))
    (Rat.natCast_pos.mpr M)
  unfold Long at a b
  exact canc h (by grind)

theorem threshold (P : 0<p) (M : 0<m) (W : Width p m u) (L : Long p m 1 r) :
    u<r ↔ m^2<6*p := by
  have h := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) (Rat.natCast_pos.mpr P))
    (Rat.natCast_pos.mpr M)
  unfold Width at W;unfold Long at L
  have k : 2*p*m*u=2*(m:Rat)^2 := by rw [show 2*p*m*u=2*(p*u)*m by grind,W];grind
  have z : (m^2<6*p) ↔ ((m:Rat)^2<6*p) := by
    rw [←Rat.natCast_lt_natCast (a:=m^2) (b:=6*p)]
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_pow]
  rw [z]
  constructor
  · intro e;have := Rat.mul_lt_mul_of_pos_left e h;grind
  intro e;exact small h (by grind)
end Narrow
