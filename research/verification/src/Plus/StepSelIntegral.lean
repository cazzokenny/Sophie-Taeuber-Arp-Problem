import Plus.StepSelRing
open Poly Local05
namespace Sel05
set_option maxHeartbeats 1000000
variable {q : Nat}

/-- Inverse limit of the rings of residues. -/
structure Z (q : Nat) where
  res : Nat → Int
  normal : ∀ n, res n%M q n=res n
  compatible : ∀ m n,m≤n → Cong q m (res n) (res m)

namespace Z
variable {x y : Z q}

theorem ext (e : ∀ n,Cong q n (x.res n) (y.res n)) : x=y := by
  have v : x.res=y.res := by
    funext n
    have a := (e n).modEq
    rwa [x.normal,y.normal] at a
  cases x;cases y;simp_all only

def ofSeq (s : Nat → Int) (h : ∀ m n,m≤n → Cong q m (s n) (s m)) : Z q where
  res n := s n%M q n
  normal _ := Int.emod_emod _ _
  compatible m n u := ((wrap q n (s n)).down u).trans ((h m n u).trans (wrap _ _ _).symm)

instance : IntCast (Z q) := ⟨fun a => ofSeq (fun _ => a) (fun m _ _ => Cong.refl _ m _)⟩
instance : Add (Z q) := ⟨fun x y => ofSeq (fun n => x.res n+y.res n)
  (fun _ _ h => (x.compatible _ _ h).add (y.compatible _ _ h))⟩
instance : Mul (Z q) := ⟨fun x y => ofSeq (fun n => x.res n*y.res n)
  (fun _ _ h => (x.compatible _ _ h).mul (y.compatible _ _ h))⟩
instance : Neg (Z q) := ⟨fun x => ofSeq (fun n => -x.res n)
  (fun _ _ h => (x.compatible _ _ h).neg)⟩

theorem valC (q n : Nat) (a : Int) : Cong q n ((a:Z q).res n) a := wrap _ _ _
theorem valA (x y : Z q) (n : Nat) : Cong q n ((x+y).res n) (x.res n+y.res n) := wrap _ _ _
theorem valN (x : Z q) (n : Nat) : Cong q n ((-x).res n) (-x.res n) := wrap _ _ _
theorem valM (x y : Z q) (n : Nat) : Cong q n ((x*y).res n) (x.res n*y.res n) := wrap _ _ _

theorem glue {x y a b : Int} {n : Nat} (h : Cong q n x a) (k : Cong q n y b)
    (e : a=b) : Cong q n x y := h.trans (e.symm ▸ k.symm)

instance : Lean.Grind.CommRing (Z q) := makeRing
  (fun a b c => ext fun n => glue ((valA _ _ n).trans ((valA a b n).add (.refl _ _ _)))
    ((valA _ _ n).trans ((Cong.refl _ _ _).add (valA b c n))) (by grind))
  (fun a b => ext fun n => glue (valA a b n) (valA b a n) (by grind))
  (fun a => ext fun n => glue ((valA _ _ n).trans ((Cong.refl _ _ _).add (valC _ _ 0)))
    (.refl _ _ (a.res _)) (by grind))
  (fun a => ext fun n => glue ((valA _ _ n).trans ((valN a n).add (.refl _ _ _)))
    (valC _ _ 0) (by grind))
  (fun a b c => ext fun n => glue ((valM _ _ n).trans ((valM a b n).mul (.refl _ _ _)))
    ((valM _ _ n).trans ((Cong.refl _ _ _).mul (valM b c n))) (by grind))
  (fun a b => ext fun n => glue (valM a b n) (valM b a n) (by grind))
  (fun a => ext fun n => glue ((valM _ _ n).trans ((Cong.refl _ _ _).mul (valC _ _ 1)))
    (.refl _ _ (a.res _)) (by grind))
  (fun a => ext fun n => glue ((valM _ _ n).trans ((Cong.refl _ _ _).mul (valC _ _ 0)))
    (valC _ _ 0) (by grind))
  (fun a b c => ext fun n => glue ((valM _ _ n).trans ((Cong.refl _ _ _).mul (valA b c n)))
    ((valA _ _ n).trans ((valM a b n).add (valM a c n))) (by grind))
  (fun i => ext fun n => glue (valC _ n (i+1:Nat))
    ((valA _ _ n).trans ((valC _ _ i).add (valC _ _ 1))) (by omega))
  (fun i => ext fun n => glue (valC _ n (-i)) ((valN _ n).trans (valC _ _ i).neg) rfl)

end Z
end Sel05
