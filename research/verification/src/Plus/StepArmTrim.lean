import Plus.StepArmDivide
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


variable {n i : Nat} {a : Int} {ps : List Box}

theorem proportion (z : 0<s) (l : 0<k) (G : Bar s k n w h) (u : Bar s k i a h) :
    (n:Int)*a=i*w := by
  obtain ⟨_,b,_,_,m⟩ := G.data z l
  have v := (u.data z l).2.2.2.2
  have L := congrArg (fun x : Int => x*(i:Int)) m
  have P := congrArg (fun x : Int => x*(n:Int)) v
  dsimp only at L P
  have j := Int.mul_pos (show (0:Int)<k by omega) b
  exact Int.eq_of_mul_eq_mul_left (show (k:Int)*h≠0 by omega) (by grind)

theorem Separate.child (z : 0<s) (l : 0<k) (G : Bar s k n w h)
    (lo : 4≤n) (hi : n≤5) (t : Separate s k n w h) :
    ∃ x,Bar s k (n-1) x h ∧ (n:Int)*x=((n:Int)-1)*w := by
  obtain ⟨a,b,i,j,_,e,P,Q⟩ := t
  obtain ⟨_,_,p,r,_⟩ := P.data z l
  obtain ⟨_,_,q,u,_⟩ := Q.data z l
  by_cases g : i=1
  · have v := proportion z l G Q
    rw [show j=n-1 by omega] at Q
    exact ⟨b,Q,by rw [v,show (j:Int)=(n:Int)-1 by omega]⟩
  have v := proportion z l G P
  rw [show i=n-1 by omega] at P
  exact ⟨a,P,by rw [v,show (i:Int)=(n:Int)-1 by omega]⟩

theorem trim (z : 0<s) (l : 0<k) (G : Part s k (tile w h 0) ps)
    (N : ps.length=n) (lo : 4≤n) (hi : n≤5) (t : Side ps w h) :
    ∃ x y, Bar s k (n-1) x y ∧
      (((n:Int)*x=((n:Int)-1)*w ∧ y=h) ∨ (x=w ∧ (n:Int)*y=((n:Int)-1)*h)) := by
  have b : Bar s k n w h := ⟨ps,G,N⟩
  have u := sideSplit z l G t
  rw [N] at u
  rcases u with a|a
  · obtain ⟨x,p,u⟩ := a.child z l b lo hi
    exact ⟨x,h,p,.inl ⟨u,rfl⟩⟩
  obtain ⟨y,p,u⟩ := a.child z l b.flip lo hi
  exact ⟨w,y,p.flip,.inr ⟨rfl,u⟩⟩

end Arm05
