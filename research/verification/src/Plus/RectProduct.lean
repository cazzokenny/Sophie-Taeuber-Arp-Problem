import Plus.RectCharge
open Contact Poly Peel
namespace Rect
set_option maxHeartbeats 900000
/-- In the improved estimate the factor 2 is omitted. -/
def price (skip : Bool) (i : Nat) := if skip=true ∧ i=2 then 1 else i
def product (skip : Bool) (l : Nat) : Nat → Nat
 | 0 => 1
 | n+1 => price skip l * product skip (l+1) n

def rules (q m : Nat) (a r : Rat) (ts : List Box) (skip : Bool) :=
  ∀ s, s≠0 → small q r s → ¬O q s⁻¹ →
    0<m+count q a s ts ∧
    (skip=true → m+count q a s ts≠2) ∧
    ∃ c, inside q a s c ∧ total ts (cost (window q a s c))= -(m:Rat)

variable {q m l n : Nat} {r a s w : Rat} {ts : List Box} {skip : Bool}
theorem countBound (q : Nat) (a s : Rat) (ts : List Box) : count q a s ts≤ts.length :=
  List.length_filter_le _ _

theorem pay {a b : Nat} (h : small q ((a:Rat)*w) s)
    (k : small q b w) (nz : w≠0) : small q (↑(a*b:Nat)) s := by
  apply O.change (O.mul h k)
  rw [Rat.natCast_mul]
  calc
    _ = (a:Rat)*b*(w*w⁻¹)*s⁻¹ := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ nz];grind
theorem freely (u : Nat) {v : Nat} (k : small q (v:Rat) s) : small q (↑(u*v:Nat)) s := by
  apply O.change (O.mul (O.natural q u) k)
  rw [Rat.natCast_mul];grind

theorem compression (p : IsPrime q) (v : valid ts) (h : rules q m a r ts skip)
    (top : l+n=m+ts.length) (lo : l ≤ m+count q a s ts) (nz : s≠0) (fit : small q r s) :
    small q (product skip l n:Rat) s := by
  induction n generalizing l s with
  | zero =>
    by_cases b : O q s⁻¹
    · exact O.mul (O.natural _ _) b
    obtain ⟨pos,_,c,hc,out⟩ := h s nz fit b
    obtain ⟨u,_,_,t,_⟩ := advance p v nz hc out pos
    have := countBound q a u ts;omega
  | succ n ih =>
    by_cases b : O q s⁻¹
    · exact O.mul (O.natural _ _) b
    rw [product]
    by_cases g : l<m+count q a s ts
    · exact freely _ (ih (l:=l+1) (s:=s) (by omega) (by omega) nz fit)
    obtain ⟨pos,k,c,hc,out⟩ := h s nz fit b
    obtain ⟨u,wz,f,t,costs⟩ := advance p v nz hc out pos
    have eq : price skip l=m+count q a s ts := by
      unfold price
      split
      · rename_i h0;have := k h0.1;omega
      · omega
    rw [eq]
    exact pay costs (ih (l:=l+1) (s:=u) (by omega) (by omega) wz (fit.trans f nz)) wz

theorem limit (p : IsPrime q) (v : valid ts) (h : rules q m a r ts skip)
    (rz : r≠0) :
    small q (product skip m ts.length:Rat) r :=
  compression p v h rfl (Nat.le_add_right _ _) rz (small.refl _ rz)

#print axioms limit
end Rect
