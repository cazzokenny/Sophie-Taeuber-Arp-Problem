import Plus.RectCorner
open Poly Contact Peel
namespace Rect.Census
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800
variable {u v x : Rat} {i : Nat} {ts ds : List Box}

theorem thirdVal : exactLevel thirdStrip.w 1 := by
  have h : thirdStrip.w*↑(19043:Nat)=↑(138:Nat) := by decide +kernel
  have f := (spanNat (q:=2) (by decide) (by decide) (by decide) h).mpr (by decide)
  refine ⟨f,?_⟩
  intro l
  have b : small 2 ↑(138:Nat) (power 2) := by
    apply O.change (O.mul (O.natural 2 19043) l)
    rw [←h];unfold power;grind
  exact (by decide : ¬(2:Nat)^2∣138) (payPower twoPrime b)

theorem firstVal (a : 1≤i) : ¬level firstStrip.w i := by
  have h : firstStrip.w*↑(139:Nat)=↑(1:Nat) := by decide +kernel
  intro k
  exact (by decide : ¬ (2:Nat)∣1)
    ((spanNat (q:=2) (by decide) (by decide) (by decide) h).mp
    (small.trans k (high a) (pnz _)))

def rest (i : Nat) := mark i-4-(if i=1 then 2 else 0)
theorem onRest (h : Notch 139 3 u v ts) (l : exactLevel u 134)
    (p : ts.Perm (firstStrip::secondStrip::thirdStrip::inner u v::ds))
    (a : 1≤i) (b : i≤134) : tally ds (fun e => level e.w i)=rest i := by
  let P := fun e : Box => level e.w i
  have r : tally ts P=mark i-3 := distribution h l a b
  have m : P (inner u v) := by
    have f := (axes h l).1.fits b
    rw [Rat.one_mul] at f;unfold P;rw [show (inner u v).w=u by change u-0=u;grind];exact f
  have s : exactLevel secondStrip.w 1 := by
    rw [show secondStrip.w=B by decide +kernel];exact bLevel
  have t := thirdVal
  rw [remove (P:=P) p (firstVal a)] at r
  unfold rest
  by_cases e : i=1
  · have k : P secondStrip := by unfold P;rw [e];exact s.1
    have j : P thirdStrip := by unfold P;rw [e];exact t.1
    rw [cutFull (List.Perm.refl _) k,cutFull (List.Perm.refl _) j,
      cutFull (List.Perm.refl _) m] at r
    rw [if_pos e];unfold P at r;omega
  · have k : ¬P secondStrip := fun z => s.2 (small.trans z (high (t:=2) (H:=i) (by omega)) (pnz _))
    have j : ¬P thirdStrip := fun z => t.2 (small.trans z (high (t:=2) (H:=i) (by omega)) (pnz _))
    rw [remove (List.Perm.refl _) k,remove (List.Perm.refl _) j,
      cutFull (List.Perm.refl _) m] at r
    rw [if_neg e];unfold P at r;omega

def drops := (List.range 133).map (fun t => rest (t+1)-rest (t+2))
theorem multiplicities : rest 1=132 ∧ rest 134=0 ∧
    (drops.all (fun d => decide (d=0 ∨ d=2)))=true ∧
    (drops.filter (· == 2)).length=66 := by decide +kernel

def prescribed (u v : Rat) (ts : List Box) := ∃ ds,
    ts.Perm (firstStrip::secondStrip::thirdStrip::inner u v::ds) ∧ ds.length=132 ∧
    ∀ i, 1≤i → i≤134 → tally ds (fun e => level e.w i)=rest i

theorem census (h : Notch 139 3 u v ts) (r : ratio F 1 u) (s : ratio G 1 v) :
    prescribed u v ts := by
  have l := exact134 r
  obtain ⟨ds,p⟩ := positions h l s
  refine ⟨ds,p,?_,fun _ => onRest h l p⟩
  have q := p.length_eq;have j := h.size
  simp only [List.length_cons] at q;omega
#print axioms census
#print axioms multiplicities
end Rect.Census
