import Plus.RectCounts
open Poly Peel Contact
namespace Rect.Census
set_option maxHeartbeats 870000
variable {q M m : Nat} {a b s u v : Rat} {ts : List Box}
theorem membership (q : Nat) (s x : Rat) : inside q 0 s x ↔ small q x s := by
  unfold inside;rw [show x-0=x by grind]
theorem upRule (p : IsPrime q) (n : Notch M m u v ts) :
    rule q ts (fun i => m+i) u 1 ts.length := by
  intro s nz fit off
  have pos := n.positive
  have h : total ts (cost (window q 0 s 0))= -(m:Rat) := by
    rw [n.flux];unfold window
    rw [if_neg (mt (membership q s 1).mp off),if_pos (inside.center _ _ _),
      if_pos ((membership q s _).mpr fit)]
    have := n.ratio;grind
  obtain ⟨w,nw,l,h,g⟩ := advance p n.correct nz (inside.center _ _ _) h (by omega)
  exact ⟨Nat.lt_of_lt_of_le h (countBound _ _ _ _),w,nw,l,h,g⟩

theorem downRule (p : IsPrime q) (n : Notch M m u v ts) :
    rule q ts (fun i => M-i) 1 u ts.length := by
  intro s nz fit off
  have z := n.positive;have k := n.size
  have t := countBound q 0 s ts
  have h : total ts (cost (window q 0 s 0))= (M:Rat) := by
    rw [n.flux];unfold window
    rw [if_pos ((membership q s _).mpr fit),if_pos (inside.center _ _ _),
      if_neg (mt (membership q s u).mp off)];grind
  have f : (↑(M-count q 0 s ts:Nat):Rat)=M-(count q 0 s ts:Rat) := by
    have a := congrArg (fun t : Nat => (t:Rat))
      (show M-count q 0 s ts+count q 0 s ts=M by omega)
    dsimp only at a;rw [Rat.natCast_add] at a;grind
  obtain ⟨w,nw,l,r,g⟩ := crossPay p n.correct nz
    (show 0<M-count q 0 s ts by omega) (by left;rw [h,f])
  exact ⟨Nat.lt_of_lt_of_le r (countBound _ _ _ _),w,nw,l,r,g⟩

/-- The first threshold fixes the number of boxes meeting an
exceptional level modulo the prime, even if the count is zero. -/
theorem first {f : Nat → Nat} (p : IsPrime q) (g : rule q ts f a b ts.length)
    (fit : small q a s) (out : ¬small q b s) (sn : s≠0) :
    count q 0 s ts<ts.length ∧ q ∣ f (count q 0 s ts) := by
  obtain ⟨r,w,nz,_,k,z⟩ := g _ sn fit out
  have l : ¬small q w s := fun v => Nat.not_lt.mpr (mono _ _ v nz) k
  have d := strictRatio p l sn nz
  rw [Rat.div_def] at d
  have t := O.mul z d
  refine ⟨r,?_⟩
  have u : small q (↑(f (count q 0 s ts)):Rat) q := by
    apply t.change
    calc
      _ = (↑(f (count q 0 s ts)):Rat)*(q:Rat)⁻¹*(w*w⁻¹)*(s*s⁻¹) := by grind
      _ = _ := by rw [Rat.mul_inv_cancel _ nz,Rat.mul_inv_cancel _ sn];grind
  simpa using payPower (n:=1) (x:=f (count q 0 s ts)) p (by simpa using u)
#print axioms downRule
end Rect.Census
