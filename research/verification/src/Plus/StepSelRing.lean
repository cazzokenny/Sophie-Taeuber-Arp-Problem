import Plus.StepSelResidue
open Lean.Grind
namespace Sel05
set_option maxHeartbeats 1000000

abbrev makeRing {R : Type} [Add R] [Mul R] [Neg R] [IntCast R]
    (addAssoc : ∀ a b c : R, a+b+c=a+(b+c))
    (addComm : ∀ a b : R, a+b=b+a)
    (addZ : ∀ a : R, a+((0:Int):R)=a)
    (addInv : ∀ a : R, -a+a=((0:Int):R))
    (mulAssoc : ∀ a b c : R, a*b*c=a*(b*c))
    (mulComm : ∀ a b : R, a*b=b*a)
    (mulO : ∀ a : R, a*((1:Int):R)=a)
    (mulZ : ∀ a : R, a*((0:Int):R)=((0:Int):R))
    (dist : ∀ a b c : R, a*(b+c)=a*b+a*c)
    (cs : ∀ n : Nat, ((↑(n+1):Int):R)=((n:Int):R)+((1:Int):R))
    (cn : ∀ n : Int, ((-n:Int):R)= -(n:R)) :
    CommRing R :=
  letI : NatCast R := ⟨fun n => ((n:Int):R)⟩
  letI : ∀ n, OfNat R n := fun n => ⟨(n:R)⟩
  letI : SMul Nat R := ⟨fun n a => (n:R)*a⟩
  letI : SMul Int R := ⟨fun n a => (n:R)*a⟩
  letI : HPow R Nat R := ⟨fun x n => Nat.rec ((1:Int):R) (fun _ t => t*x) n⟩
  letI : Sub R := ⟨fun a b => a+ -b⟩
  { add_zero := addZ, add_comm := addComm, add_assoc := addAssoc,
    mul_assoc := mulAssoc, mul_comm := mulComm, mul_one := mulO, mul_zero := mulZ,
    one_mul := fun a => (mulComm _ _).trans (mulO a),
    zero_mul := fun a => (mulComm _ _).trans (mulZ a),
    left_distrib := dist,
    right_distrib := fun a b c => by rw [mulComm,dist,mulComm c a,mulComm c b],
    neg_add_cancel := addInv, sub_eq_add_neg := fun _ _ => rfl,
    pow_zero := fun _ => rfl, pow_succ := fun _ _ => rfl,
    ofNat_succ := cs,
    intCast_neg := cn,
    neg_zsmul := by
      intro n a
      change ((-n:Int):R)*a= -((n:R)*a)
      rw [cn]
      have k : -(n:R)*a+(n:R)*a=((0:Int):R) := by
        rw [mulComm _ a,mulComm (n:R) a,←dist,addInv,mulZ]
      calc
        _ = -(n:R)*a+(((n:R)*a)+ -((n:R)*a)) := by rw [addComm ((n:R)*a),addInv,addZ]
        _ = _ := by rw [←addAssoc,k,addComm,addZ] }

end Sel05
