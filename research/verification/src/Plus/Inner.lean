import Plus.NestedScale
open Poly Peel
namespace Junction.Inner
set_option maxHeartbeats 1800000
variable {s c u v : Int} {p m : Nat} {a b d : Box}
def result (s c l : Int) (p m : Nat) (a b d : Box) :=
  0<l ∧ l<c ∧ ∃ i : Nat, 0<i ∧ 3*(i+m)<p ∧ (p:Int)*(c-l)=3*i*s ∧
    Cong (tile (c-l) s 0) a ∧ Cong (tile (c-l) s 0) b ∧ Cong (G s l) d
structure Setup (s c : Int) (p m : Nat) : Prop where
  hp : IsPrime p
  big : 11≤p
  ma : 0<m
  mb : 3*m<p
  cs : 0<c
  hs : 0<s
  eq : (p:Int)*c=(p-3*m)*s

theorem standard (z : Setup s c p m) (e : insideG s c u v) (l : 0≤v)
    (q : raysG s c u v a b d) (w : valid s p a b d) :
    v=0 ∧ result s c u p m a b d := by
  obtain ⟨⟨ha,i,wa⟩,⟨hb,_⟩,hd,j,wd⟩ := w
  obtain ⟨ga,gd⟩ := tight e z.cs l q ha hd
  rw [ga] at wa;rw [gd] at wd
  let x := 1+(u:Rat)/s
  let y := (v:Rat)/s
  have S := castPos z.hs
  have h : (u:Rat)/s*s=u := Rat.div_mul_cancel (by grind)
  have hu : (u:Rat)=(x-1)*s := by unfold x;grind
  have hv : (v:Rat)=y*s := (Rat.div_mul_cancel (by grind)).symm
  have hc := congrArg (fun t : Int => (t:Rat)) z.eq
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat] at hc
  have xx := westScale z.hs hu hv wd
  have yy := topScale z.hs hu hv hc wa
  have k := e
  unfold insideG at k
  have P := Rat.natCast_pos.mpr (show 0<p by have := z.big;omega)
  have h1 := Rat.intCast_lt_intCast.mpr k.1
  rw [Rat.intCast_neg] at h1
  have h2 := Rat.intCast_lt_intCast.mpr k.2.2.2.1
  have h3 := Rat.intCast_le_intCast.mpr l
  have h4 := Rat.mul_lt_mul_of_pos_left (Rat.intCast_lt_intCast.mpr k.2.2.2.2.2) P
  rw [Rat.intCast_add,hu,hv] at h4
  obtain ⟨k0,k1,k2,k3,k4⟩ := nested z.hp z.big z.ma z.mb
    (small S (by grind)) (Rat.le_of_mul_le_mul_right (by grind) S) (small S (by grind))
    (small S (by grind)) xx yy
  have zv : v=0 := Rat.intCast_inj.mp (by grind)
  have zu : 0<u := Rat.intCast_lt_intCast.mp (by
    have := Rat.mul_lt_mul_of_pos_right k1 S;grind)
  have pair := arms (zv ▸ e) z.cs zu (zv ▸ q) ha hb hd
  refine ⟨zv,zu,k.2.1,i,k3,k4,?_,pair.1,pair.2.1,pair.2.2 ▸ Cong.refl _⟩
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat]
  have r := congrArg (fun t : Rat => t*s) k2;dsimp only at r
  rw [hu];grind
end Junction.Inner
