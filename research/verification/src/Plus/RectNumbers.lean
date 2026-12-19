import Plus.RectPeel
open Poly Contact Peel
namespace Rect.Census
set_option maxHeartbeats 1000000
set_option maxRecDepth 4400
variable {q i j : Nat} {x v : Rat}

theorem auxPrime : IsPrime 137 := by
  have a : (List.range 137).all (fun i => decide (i≤1 ∨ 137%i≠0)) = true := by decide +kernel
  refine ⟨by decide,?_⟩
  intro i l k
  have := List.all_eq_true.mp a i (List.mem_range.mpr k)
  simp at this;omega

theorem spanNat (pos : 0<j) (nz : 0<q)
    (a : q.Coprime j) (e : x*j=i) :
    small q x (q:Rat) ↔ q∣i := by
  have r := Rat.natCast_pos.mpr nz
  constructor
  · intro h
    have g := O.mul h (O.natural q j)
    have z : q^1∣i := by
      apply O.divides (k:=q) g _ (by simp)
      rw [show (q:Rat)*(x*(q:Rat)⁻¹*j)=x*j*((q:Rat)*(q:Rat)⁻¹) by grind,
        Rat.mul_inv_cancel _ (by grind),e];grind
    simpa using z
  rintro ⟨t,l⟩
  refine ⟨j,pos,a,t,?_⟩
  rw [Rat.intCast_natCast,show x*(q:Rat)⁻¹*j=x*j*(q:Rat)⁻¹ by grind,e,l,Rat.natCast_mul,
    Rat.mul_comm (q:Rat),Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind),Rat.mul_one]

theorem v137 (h : ratio G 1 v) : small 137 v 137 := by
  have g : 0<G.2 ∧ Nat.Coprime 137 G.2 ∧ 137∣G.1 := by decide +kernel
  have r : v*G.2=G.1 := by unfold ratio at h;rw [h];grind
  exact (spanNat g.1 (by decide) g.2.1 r).mpr g.2.2

def B : Rat := 138/139
def D : Rat := 137/138
def J : Rat := B*136/137
def firstStrip : Box := ⟨B,1,0,1⟩
def secondStrip : Box := ⟨0,B,D,1⟩
def thirdStrip : Box := ⟨J,B,0,D⟩

theorem improper (p : IsPrime q) : ¬ small q 1 q := by
  intro b
  exact Thin.separate p (O.change b (by rw [Rat.div_def];grind))
theorem bLevel : exactLevel B 1 := by
  have h : B*↑(139:Nat)=↑(138:Nat) := by decide +kernel
  have f := (spanNat (q:=2) (by decide) (by decide) (by decide) h).mpr (by decide)
  refine ⟨f,?_⟩
  intro l
  have b : small 2 ↑(138:Nat) (power 2) := by
    apply O.change (O.mul (O.natural 2 139) l)
    rw [←h];unfold power;grind
  exact (by decide : ¬(2:Nat)^2∣138) (payPower twoPrime b)
theorem tLevel (a : Level 1 v 134) : small 2 D (v*power 1) := by
  have c := a.fits (t:=2) (by decide)
  have r : O 2 (2*D) := by
    exact ⟨69,by decide,by decide,137,by decide +kernel⟩
  have z : small 2 (2*D) (v*power 2) := O.change (O.mul r c) (by grind)
  rw [show v*power 2=2*(v*power 1) by
    rw [show power 2=4 by decide +kernel,show power 1=2 by decide +kernel];grind] at z
  exact clear (by decide : (2:Rat)≠0) (nonzero a.right (pnz _)) z
#print axioms v137
end Rect.Census
