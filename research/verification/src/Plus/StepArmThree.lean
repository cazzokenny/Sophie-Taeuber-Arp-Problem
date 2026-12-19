import Plus.StepArmDiagonal
import Plus.StepArmJunction
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


theorem Trio.withX (g : Board s k w h p q r) (d : Size s k w h) (x : SepX p q) : False := by
  have w : SepX q p := by unfold SepX at *;omega
  rcases g.rev.axis with y|y|y
  · exact g.xx x y
  · rcases g.cycle.axis with z|z|z
    · exact g.swap.xx w z
    · exact g.cycle.cycle.yy (by unfold SepY at *;omega) (by unfold SepY at *;omega)
    exact g.xyz d x y z
  rcases g.cycle.axis with z|z|z
  · exact g.swap.xx w z
  · exact g.swap.xyz d w z y
  exact g.cycle.cycle.zz d (by unfold SepZ at *;omega) (by unfold SepZ at *;omega)

theorem noThree (d : Size s k w h) : ¬Three s k (tile w h 0) := by
  rintro ⟨p,q,r,g⟩
  rcases g.axis with x|x|x
  · exact g.withX d x
  · exact g.mirror.withX d.mirror x
  rcases g.rev.axis with y|y|y
  · exact g.rev.withX d y
  · exact g.rev.mirror.withX d.mirror y
  exact g.zz d x y

variable {ps qs : List Box}

theorem noArm (a : Part s k p ps) (d : Size s k w h) (len : ps.length=3)
    (f : Cong (tile w h 0) p) : False := by
  apply noThree d
  apply (transport f).mpr
  match ps with
  | [x,y,t] =>
    have valid (u) (l : u∈[x,y,t]) : Good s k u := by
      have := a.areas u l
      unfold weight at this
      exact ⟨a.ok u l,by grind⟩
    have l := a.unique
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil] at l
    exact ⟨x,y,t,d.pos,d.big,valid _ (by simp),valid _ (by simp),valid _ (by simp),
       by grind,by grind,fun e => by have := e.symm;grind,a.cover⟩
  | [] => simp at len
  | [_] => simp at len
  | [_,_] => simp at len
  | _::_::_::_::_ => simp at len

def Two (s : Int) (k : Nat) (ps : List Box) (i : Nat) :=
  ∃ w : Int,0<w ∧ k*w=3*(i:Int)*s ∧ ∃ a b us vs,
    List.Sublist us ps ∧ List.Sublist vs ps ∧ Part s k a us ∧ Part s k b vs ∧ Few.Apart us vs ∧
    Cong (tile w s 0) a ∧ Cong (tile w s 0) b ∧ us.length=i ∧ vs.length=i

theorem paired {i : Nat} {ts : List Box}
    (P : Part s k p ps) (Q : Part s k q qs) (x : Few.Apart ps qs)
    (U : ps.Sublist ts) (V : qs.Sublist ts)
    (hp : IsPrime k) (pos : 0<s) (l : 11≤k) (a : 1≤i) (b : 3*i≤k) (v : 0<w)
    (eq : k*w=3*(i:Int)*s) (m : Cong (tile w s 0) p) (n : Cong (tile w s 0) q) :
    ∃ j,4≤j ∧ 3*j≤k ∧ Two s k ts j := by
  have t := P.armLength pos eq m
  have y := Q.armLength pos eq n
  have z : Central (tile w s 0) := by simp only [Central,tile];omega
  have u := P.noTwo (Few.symmetric m z) pos (by omega)
  have j : i≠1 := by
    intro h
    have e := P.single (by omega)
    have f := Q.single (by omega)
    exact x p (by rw [e];simp) q (by rw [f];simp) (m.symm.trans n)
  have g : i≠3 := by
    intro h
    rw [h] at t eq
    exact noArm P ⟨hp,l,pos,v,pos,.inl (.inl ⟨by grind,rfl⟩)⟩ t m
  exact ⟨i,by omega,b,w,v,eq,p,q,ps,qs,U,V,P,Q,x,m,n,t,y⟩

#print axioms noArm
#print axioms paired

end Arm05
