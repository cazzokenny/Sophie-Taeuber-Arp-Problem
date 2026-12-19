import Plus.FiveGap
open Poly Few Mixed
namespace Five
set_option maxHeartbeats 2000000
def ev (h : Six Co) (t : Rat) : Six Rat :=
  ⟨val t h.a,val t h.b,val t h.c,val t h.d,val t h.e,val t h.f⟩
def len (h : Six Co) : Six Co :=
  ⟨diff (plus h.f h.b) h.a,diff (plus h.a h.c) h.b,diff (plus h.b h.d) h.c,
   diff (plus h.c h.e) h.d,diff (plus h.d h.f) h.e,diff (plus h.e h.a) h.f⟩
def per (h : Six Co) :=
  plus (plus (plus (plus (plus h.a h.b) h.c) h.d) h.e) h.f
def ar (h : Six Co) := let l := len h
  per ⟨prod l.a h.a,prod l.b h.b,prod l.c h.c,prod l.d h.d,prod l.e h.e,prod l.f h.f⟩
theorem lenVal (h : Six Co) (t : Rat) : ev (len h) t=C (ev h t) := by
  simp only [ev,len,vd,vp,C]
theorem perVal (h : Six Co) (t : Rat) : val t (per h)=sum (ev h t) := by
  simp only [per,vp,ev,sum]
theorem arVal (h : Six Co) (t : Rat) : val t (ar h)=area (ev h t) := by
  unfold ar area form
  rw [←lenVal,perVal]
  simp only [sum,dot,ev,vm]
def checkArea (B : Int) (p : Co) (h : Six Co) (q : Co) :=
  same (diff (times 5 (ar h)) [6*B^2]) (prod p q) && good (diff (per h) [1])
theorem makeTrial {B : Int} {p q : Co} {h : Six Co}
    (u : checkArea B p h q=true) : Trial p B (ev h) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp u
  constructor
  · simp only [←perVal];exact bounded _
  · intro t i
    have z := goodVal b t i
    rw [vd,perVal,vs,Rat.intCast_ofNat] at z;grind
  · refine ⟨q,fun t => ?_⟩
    have z := sameVal a t
    simp only [vd,vt,arVal,vs,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_pow,vm] at z
    exact z

def atInt (a : Int) : Co → Int
| [] => 0
| z::l => z+a*atInt a l
theorem castEval (a : Int) (p : Co) : (atInt a p:Rat)=val a p := by
  induction p with
  | nil => simp [val,atInt]
  | cons b p ih => simp only [val,atInt,Rat.intCast_add,Rat.intCast_mul,ih]
def signCross (p : Co) := decide ((atInt 0 p<0 ∧ 0<atInt 1 p) ∨ (atInt 1 p<0 ∧ 0<atInt 0 p))
theorem endsOf {p : Co} (h : signCross p=true) : Ends p := by
  unfold Ends
  have g := of_decide_eq_true (p:=(atInt 0 p<0 ∧ 0<atInt 1 p) ∨ (atInt 1 p<0 ∧ 0<atInt 0 p)) h
  simp only [← Rat.intCast_lt_intCast,castEval,Rat.intCast_ofNat] at g
  exact g
theorem impossible {m : Nat} {s B α β : Int} {h : Six Co} {p : Co} {a : Box}
    (e : signCross p=true) (q : 1<m) (z : Avoid p m) (v : 0<s) (b : 0<β)
    (r : same (per h) [α,β]=true) (f : Fit p s B (support a) (ev h))
    (u : Small p (gap s B (support a) (ev h))) : False := by
  apply noAffine (α:=α) (B:=B) (X:=sum (support a)) (endsOf e) q z
    (Rat.intCast_pos.mpr v) (Rat.intCast_pos.mpr b)
  apply (f.lock u).less
  intro t _
  have w := sameVal r t
  rw [perVal,val,vs] at w
  rw [w,Rat.mul_comm t];exact Rat.le_refl
end Five
