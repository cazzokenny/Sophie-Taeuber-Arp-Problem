import Plus.StepArmExtra
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


structure Size (s : Int) (k : Nat) (w h : Int) : Prop where
  prime : IsPrime k
  big : 11≤k
  pos : 0<s
  wide : 0<w
  tall : 0<h
  scale : (((k:Int)*w=9*s ∧ h=s) ∨ ((k:Int)*h=9*s ∧ w=s)) ∨
    ((k:Int)*(w*h)=9*s^2 ∧ Safe s k w ∧ Safe s k h)

theorem Size.mirror (d : Size s k w h) : Size s k h w :=
  ⟨d.prime,d.big,d.pos,d.tall,d.wide,by
    rcases d.scale with t|⟨a,b,c⟩
    · exact .inl t.symm
    exact .inr ⟨by rw [Int.mul_comm h w];exact a,c,b⟩⟩

theorem Size.mass (d : Size s k w h) : (k:Int)*(w*h)=9*s^2 := by
  rcases d.scale with (⟨e,E⟩|⟨e,E⟩)|t
  · have := congrArg (fun x : Int => x*s) e;dsimp only at this;grind
  · have := congrArg (fun x : Int => x*s) e;dsimp only at this;grind
  exact t.1

theorem Size.ordered (d : Size s k w h) (o : w≤h)
    (g : (k:Int)*w^2<6*s^2) : (k:Int)*w=9*h ∧ s=h := by
  have a := d.big
  rcases d.scale with v|j
  · rcases v with ⟨e,rfl⟩|⟨e,rfl⟩
    · exact ⟨e,rfl⟩
    have := Int.mul_pos (show 0<(k:Int)-9 by omega) d.tall
    have := d.pos
    grind
  exact False.elim (Int.not_le.mpr g j.2.1.1)

theorem noTip {x : Int} (hp : IsPrime k) (large : 11≤k) (a : 0<s) (b : 0<x)
    (e : (k:Int)*x^2=6*s^2) : False := by
  let u := (x:Rat)/s
  have A := castPos a
  have B := castPos b
  have r : u*s=x := Rat.div_mul_cancel (by grind)
  have v := congrArg (fun z : Int => (z:Rat)) e
  simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_pow,Rat.intCast_natCast,←r] at v
  have eq : (k:Rat)*u^2=6 := canc (Rat.mul_pos A A) (by grind)
  obtain ⟨i,j,l,hj,y⟩ := squareDen (k:=k) (i:=6) (x:=u)
    (Rat.le_of_mul_le_mul_right (by grind) A) (by simp [eq])
  have := primeFree hp j hj
  rw [show j=1 by omega] at y
  have z : u=i := by simpa using y
  have g : (k:Int)*(i:Int)^2=6 := Rat.intCast_inj.mp (by
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_pow,Rat.intCast_ofNat,←z,eq])
  have n : i≠0 := by intro n;subst i;simp at g
  have c : 0<(i:Int)^2 := by rw [Int.pow_succ,Int.pow_one];exact Int.mul_pos (by omega) (by omega)
  have := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤(i:Int)^2 by omega) (show (0:Int)≤k by omega)
  omega

theorem Size.noFork {a b : Int} (d : Size s k w h) (l : 0<a) (u : a<w)
    (e : (k:Int)*((w-a)*b)=3*s^2) (f : (k:Int)*(a*(a+2*b))=6*s^2) : False := by
  have sc : ((k:Int)*w=9*s ∧ h=s) ∨ ((k:Int)*h=9*s ∧ w=s) := by
    rcases d.scale with c|t
    · exact c
    exact False.elim (t.2.1.noFork d.prime d.pos l u e f)
  have n := d.big
  have sp := castPos d.pos
  let W := (w:Rat)/s
  let x := (a:Rat)/s
  let y := (b:Rat)/s
  have A : W*s=w := Rat.div_mul_cancel (by grind)
  have B : x*s=a := Rat.div_mul_cancel (by grind)
  have C : y*s=b := Rat.div_mul_cancel (by grind)
  have F := congrArg (fun z : Int => (z:Rat)) e
  have G := congrArg (fun z : Int => (z:Rat)) f
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_pow,Rat.intCast_ofNat,
    Rat.intCast_natCast,←A,←B,←C] at F G
  apply Trap.boxY (w:=W) (s:=x) (t:=y) (i:=1) (j:=1) (m:=3) d.prime n (by omega)
  · rcases sc with ⟨c,_⟩|⟨_,c⟩
    · have H := congrArg (fun z : Int => (z:Rat)) c
      simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,←A] at H
      right;apply canc sp;norm_cast;grind
    left;apply canc sp;grind
  · exact small sp (by have := castPos l;grind)
  · exact small sp (by have := Rat.intCast_lt_intCast.mpr u;grind)
  · apply canc (Rat.mul_pos sp sp);norm_cast;grind
  apply canc (Rat.mul_pos sp sp);norm_cast;grind

end Arm05
