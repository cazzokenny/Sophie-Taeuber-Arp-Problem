import Plus.Step68Flux
namespace Mass68
open Cut68
set_option maxHeartbeats 1200000
def above (j : Nat) (z : Rat) : Rat := if (j:Rat)^2≤z then 1 else 0
def ramp : Nat → Rat → Rat
  | 0,_ => 0
  | j+1,z => ramp j z+(2*(j:Rat)+1)*above (j+1) z

theorem rampBound (z : Rat) (h : 0≤z) (m : Nat) :
    ramp m z≤z ∧ ramp m z≤(m:Rat)^2 := by
  induction m with
  | zero => rw [ramp];grind
  | succ j ih =>
    rw [ramp];unfold above
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    have := Rat.natCast_nonneg (a:=j)
    split <;> grind

variable {T : Type} {s : List T} {v : T → Rat} {a K δ ε η : Rat}
theorem addUp (s : List T) (f g : T → Rat) :
    tot s (fun x => f x+g x)=tot s f+tot s g := by
  induction s with
  | nil => simp;grind
  | cons x s ih => rw [add,add,add,ih];grind

theorem oneStep (s : List T) (v : T → Rat) (j : Nat) :
    tot s (fun x => ramp (j+1) (v x))=tot s (fun x => ramp j (v x))+
      (2*(j:Rat)+1)*tot s (fun x => above (j+1) (v x)) := by
  rw [←scale,←addUp];apply rewriteSum;intros;rw [ramp]

theorem sumLower (m : Nat)
    (h : ∀ i : Nat, 1≤i → i≤m → a-i≤tot s (fun x => above i (v x))) :
    6*a*(m:Rat)^2-m*(4*(m:Rat)^2+3*m-1) ≤ 6*tot s (fun x => ramp m (v x)) := by
  induction m with
  | zero => rw [zeroSum (by intros;rfl)];simp;grind
  | succ j ih =>
    have l := ih (fun i u t => h i u (by omega))
    have g := h (j+1) (by omega) (by omega)
    have p : 0≤(j:Rat) := Rat.natCast_nonneg
    have e := Rat.mul_le_mul_of_nonneg_left g (show 0≤2*(j:Rat)+1 by grind)
    rw [oneStep]
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at e ⊢
    grind

theorem finiteLower (m : Nat) (p : ∀ i∈s, 0≤v i)
    (h : ∀ i : Nat, 1≤i → i≤m → a-i≤tot s (fun x => above i (v x))) :
    6*a*(m:Rat)^2-m*(4*(m:Rat)^2+3*m-1) ≤ 6*tot s v := by
  have t := mono (l:=s) (f:=fun x => ramp m (v x)) (g:=v)
      (fun i d => (rampBound (v i) (p i d) m).1)
  have := sumLower m h;grind

def scaled (K : Rat) (n : Nat) (v : T → Rat) (x : T) := (100*K^2*(n:Rat)^2)*v x
def belowCount (s : List T) (v : T → Rat) (j : Nat) :=
  (s.filter (fun x => decide (v x < (j:Rat)^2))).length

theorem splitCount (s : List T) (v : T → Rat) (j : Nat) :
    tot s (fun x => above j (v x))+belowCount s v j=s.length := by
  induction s with
  | nil => simp [belowCount];grind
  | cons x s ih =>
    unfold belowCount at *
    rw [add,List.filter_cons,List.length_cons]
    by_cases k : v x<(j:Rat)^2
    · rw [if_pos (decide_eq_true k),List.length_cons]
      unfold above at *;simp only [Rat.natCast_add,Rat.natCast_ofNat];grind
    rw [if_neg (by simp [k])]
    unfold above at *;simp only [Rat.natCast_add,Rat.natCast_ofNat];grind

-- At lambda = j/(10 K n), small squared ratios are counted exactly
-- by this strict comparison. The paper's non-strict bound suffices.
def CDF (s : List T) (v : T → Rat) (K δ ε : Rat) :=
  ∀ j : Nat, 1≤j → j≤s.length →
    (belowCount s (scaled K s.length v) j:Rat)≤s.length*(δ+ε)+j

theorem combine (p : ∀ i∈s, 0≤v i) (c : CDF s v K δ ε) :
    let n := (s.length:Rat)
    6*(n*(1-δ-ε))*n^2-n*(4*n^2+3*n-1)≤6*(100*K^2*n^2)*tot s v := by
  let n := (s.length:Rat)
  have g : 0≤100*K^2*n^2 := by
    have a := Lean.Grind.OrderedRing.sq_nonneg (a:=K)
    have b := Lean.Grind.OrderedRing.sq_nonneg (a:=n)
    have := Rat.mul_nonneg a b;grind
  have l := finiteLower (s:=s) (v:=scaled K s.length v) (a:=n*(1-δ-ε)) s.length
    (fun i m => Rat.mul_nonneg g (p i m)) (by
      intro i u t
      have := splitCount s (scaled K s.length v) i
      have := c i u t
      unfold n;grind)
  unfold scaled at l
  rw [scale] at l
  dsimp only;unfold n at *;grind
end Mass68
