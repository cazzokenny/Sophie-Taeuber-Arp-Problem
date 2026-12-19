import Plus.RailPotential
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}

variable (H : Setting p s k t ps C D)
include H

omit H in
theorem span {f : Int → Int} (l : a≤b) (h : ∀ i,a≤i → i<b → f (i+1)=f i) : f b=f a := by
  suffices w : ∀ n : Nat,a+n≤b → f (a+n)=f a by
    have u := w (b-a).toNat (by omega)
    rwa [show a+((b-a).toNat:Int)=b by omega] at u
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,←Int.add_assoc,h _ (by omega) (by omega)]
    exact ih (by omega)

theorem traverse (u : -s≤a) (v : a≤b) (z : Int) :
    rank s k t ps a z≤rank s k t ps b z ∧
    rank s k t ps b z≤rank s k t ps a z+(b-a) := by
  suffices w : ∀ n : Nat, rank s k t ps a z≤rank s k t ps (a+n) z ∧
      rank s k t ps (a+n) z≤rank s k t ps a z+n by
    have u := w (b-a).toNat
    rw [show a+((b-a).toNat:Int)=b by omega] at u;omega
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,←Int.add_assoc,incX (by omega)]
    have := (ranges H.g (a+n) z).1;omega

theorem outsideLeft (v : 0≤z) (_w : z≤s) :
    rank s k t ps (z-s) z = ramp k t z := by
  rw [← first s k t ps z]
  apply span (f:=fun i => rank s k t ps i z) (by omega)
  intro i h l;rw [incX h,outerP H (.inl l)];omega

theorem outsideRight (u : -s≤z) (v : z≤0) :
    rank s k t ps s z = rank s k t ps (z+s) z := by
  apply span (f:=fun i => rank s k t ps i z) (by omega)
  intro i h l;rw [incX (by omega),outerP H (.inr h)];omega

theorem rightEdge (u : -s≤z) (v : z≤s) :
    rank s k t ps s z=ramp k t (min s (z+s)) := by
  have l := H.left;have d := H.cap.pos;have b := H.right;have e := H.g.side
  have h : rank s k t ps s (-s)=ramp k t (min s (-s+s)) := by
    rw [outsideRight H (by omega) (by omega)]
    have eq : rank s k t ps 0 (-s)=rank s k t ps (-s) (-s) := by
      apply span (f:=fun i => rank s k t ps i (-s)) (by omega)
      intro i a g
      have w : P ps i (-s)=0 := by
        have a0 (L : List Box) (j : ∀ q∈L,q∈ps) : P L i (-s)=0 := by
          induction L with
          | nil => rfl
          | cons q L ih =>
            rw [List.forall_mem_cons] at j
            have := limits H.g j.1
            have b : horiz i (-s) q=0 := by
              simp only [horiz,Box.ind,Box.has,below,alongX];grind
            change horiz i (-s) q+P L i (-s)=0;rw [b,ih j.2];omega
        exact a0 ps (fun _ m => m)
      rw [incX a,w];omega
    rw [show -s+s=0 by omega,eq,first];unfold ramp;omega
  have n := span (f:=fun i => rank s k t ps s i-ramp k t (min s (i+s))) u (by
    intro i a g
    have j := inc H s i (by omega) (by omega) a (by omega)
    rw [outerQ H (.inr rfl)] at j
    unfold step at j;unfold ramp;grind)
  dsimp only at n
  omega

theorem extentRank (a : -s≤x) (b : x≤s) (u : -s≤z) (v : z≤s)
    (l : -s≤z-x) (d : z-x≤s) :
    let j := rank s k t ps x z
    j≤x+s ∧ j≤z+s ∧ x≤j+k ∧ z≤j+k := by
  have m := H.cap.pos;have n := H.left;have w := H.right
  have h := traverse H a b z
  rw [rightEdge H u v] at h
  have r := traverse H (show -s≤ -s by omega) a z
  rw [first] at r
  by_cases k0 : 0≤z
  · have j := traverse H (a:=z-s) (by omega) (show z-s≤x by omega) z
    rw [outsideLeft H k0 v] at j
    unfold ramp at r h j;dsimp only;omega
  have j := traverse H a (show x≤z+s by omega) z
  rw [←outsideRight H u (by omega),rightEdge H u v] at j
  unfold ramp at r h j;dsimp only;omega

theorem incZ (a : -s≤x) (b : x≤s) (u : -s≤z) (v : z<s)
    (l : -s≤z-x) (d : z-x<s) :
    rank s k t ps x (z+1)=rank s k t ps x z+Q ps x z := by
  have w := inc H x z a b u v
  rw [if_neg (by omega),if_neg (by omega)] at w;omega
end Rail20
