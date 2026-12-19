import Plus.CubicJunction
open Poly Peel
namespace Three
set_option maxHeartbeats 1800000

/-- Multipliers for the two axes when peeling strips at weights m down to 4. -/
def strip (even : Bool) : Nat → Rat
  | 0 => 1
  | n+1 => if n<3 then 1 else if ((n+1)%2==0)=even
    then strip even n*n/((n:Rat)+1) else strip even n

def E := strip true
def O := strip false

theorem evenStep (m : Nat) (l : 3≤m) (o : m%2=1) :
    E (m+1)*(m+1:Rat)=E m*m ∧ O (m+1)=O m := by
  have h : ((m+1)%2==0)=true := by simp;omega
  have u := Rat.natCast_pos.mpr (show 0<m by omega)
  unfold E O
  rw [strip,if_neg (by omega),if_pos h,Rat.div_mul_cancel (by grind),strip,
    if_neg (by omega),if_neg (by simp [h])];exact ⟨rfl,rfl⟩

theorem oddStep (m : Nat) (l : 3≤m) (o : m%2=0) :
    O (m+1)*(m+1:Rat)=O m*m ∧ E (m+1)=E m := by
  have h : ((m+1)%2==0)=false := by simp;omega
  have u := Rat.natCast_pos.mpr (show 0<m by omega)
  unfold E O
  rw [strip,if_neg (by omega),if_pos h,Rat.div_mul_cancel (by grind),strip,
    if_neg (by omega),if_neg (by simp [h])];exact ⟨rfl,rfl⟩

theorem products (m : Nat) (l : 3≤m) : E m=D m ∧ E m*O m*m=3 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases t : m=2
    · subst m;decide +kernel
    have g : 3≤m := by omega
    obtain ⟨a,b⟩ := ih g
    rw [cast1]
    by_cases o : m%2=0
    · obtain ⟨u,v⟩ := oddStep _ g o
      rw [v]
      constructor
      · unfold D;rw [show (m+1)/2=m/2 by omega];exact a
      rw [Rat.mul_assoc,u,←Rat.mul_assoc,b]
    obtain ⟨u,v⟩ := evenStep _ g (by omega)
    rw [v]
    constructor
    · apply canc (show 0<(m:Rat)+1 by have := Rat.natCast_pos.mpr (show 0<m by omega);grind)
      rw [u,a]
      unfold D
      rw [show (m+1)/2=m/2+1 by omega]
      have s := congrArg (fun j : Nat => (j:Rat)) (show m=2*(m/2)+1 by omega)
      simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at s
      have z := advance (m/2);grind
    calc
      _ = (E (m+1)*(m+1:Rat))*O m := by grind
      _ = _ := by rw [u];grind
#print axioms products
end Three
