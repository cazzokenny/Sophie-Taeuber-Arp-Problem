import Plus.WheelSpoke
namespace Wheel12
open Peel
set_option maxHeartbeats 1300000

def loc (w : Rat) (m i : Nat) : Rat := (1+(2*(i:Rat)+1-2*m)*(1+w))/2
def level (w : Rat) (m : Nat) : Nat → Rat
| 0 => 1
| i+1 => (loc w m i * level w m i)/(loc w m i-1)

variable {w : Rat} {m i j : Nat}
theorem twice (w : Rat) (m i : Nat) :
    2*loc w m i=1+(2*(i:Rat)+1-2*m)*(1+w) := by
  unfold loc;rw [Rat.mul_comm, Rat.div_mul_cancel (by decide : (2:Rat)≠0)]

theorem reflectLoc (w : Rat) (p : i+j+1=m+m) : loc w m i+loc w m j=1 := by
  have q := congrArg (fun t : Nat => (t:Rat)) p
  simp only [Rat.natCast_add,Rat.natCast_ofNat] at q
  have a := twice w m i;have b := twice w m j;grind

theorem firstNeg (pos : 0<w) (p : i<m) : loc w m i<0 := by
  have l := Rat.natCast_le_natCast.mpr (show i+1≤m by omega)
  rw [Rat.natCast_add,Rat.natCast_ofNat] at l
  have a := twice w m i
  have b := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt pos)
  grind

theorem secondPos (pos : 0<w) (p : m≤i) : 1<loc w m i := by
  have l := Rat.natCast_le_natCast.mpr p
  have a := twice w m i
  have b := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt pos)
  grind

theorem locOK (pos : 0<w) (m i : Nat) : loc w m i ≠ 0 ∧ loc w m i-1 ≠ 0 := by
  by_cases p : i<m
  · have := firstNeg pos p;grind
  have := secondPos pos (show m≤i by omega);grind

theorem steps (pos : 0<w) (m i : Nat) :
    loc w m i * (level w m (i+1)-level w m i) = level w m (i+1) := by
  have h := Rat.div_mul_cancel (a:=loc w m i * level w m i) (locOK pos m i).2
  rw [level];grind

theorem nz (pos : 0<w) (m i : Nat) : level w m i≠0 := by
  induction i with
  | zero => change (1:Rat)≠0; decide
  | succ i ih =>
    have := steps pos m i
    have := (locOK pos m i).1
    intro z; grind

theorem splitEdge (pos : 0<w) (m i : Nat) : level w m (i+1)≠level w m i := by
  have := steps pos m i;have := nz pos m (i+1);grind

theorem mirrored (pos : 0<w) (p : i+j=m+m) : level w m i=level w m j := by
  have first : ∀ d : Nat, d≤m → level w m (m-d)=level w m (m+d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro l
      have e := ih (by omega)
      let t := m-(d+1)
      have a := steps pos m t
      have b := steps pos m (m+d)
      have c := reflectLoc w (i:=t) (j:=m+d) (m:=m) (by unfold t;omega)
      rw [show t+1=m-d by unfold t;omega,e] at a
      have h := (locOK pos m t).1
      change level w m t=level w m (m+d+1)
      grind
  by_cases l : i≤m
  · have s := first (m-i) (by omega)
    rwa [show m-(m-i)=i by omega,show m+(m-i)=j by omega] at s
  · have s := first (m-j) (by omega)
    rw [show m-(m-j)=j by omega,show m+(m-j)=i by omega] at s
    exact s.symm

theorem levelCycle (pos : 0<w) (m : Nat) : Cycle (m+m) w (level w m) := by
  have r : ∀ i, read (level w m) i = loc w m i := by
    intro i
    have a := steps pos m i
    have b := splitEdge pos m i
    unfold read
    have q := Rat.div_mul_cancel (a:=level w m (i+1)) (by grind : level w m (i+1)-level w m i ≠ 0)
    grind
  refine ⟨mirrored pos (by omega), fun i _ => nz pos m i, fun i _ => splitEdge pos m i,?_⟩
  intro i _
  have a := r i
  have b := r (i+1)
  have c := twice w m (i+1);have d := twice w m i
  rw [Rat.natCast_add,Rat.natCast_ofNat] at c
  have h := splitEdge pos m (i+1)
  have z := Rat.mul_inv_cancel (level w m (i+2)-level w m (i+1)) (by grind)
  unfold read at a b
  rw [a,Rat.div_def]
  rw [Rat.div_def] at b
  grind

theorem Cycle.canonical {x : Nat → Rat} (s : Cycle (m+m) w x)
    (pos : 0<w) (odd : Odd w) (p : 0<m) {i : Nat} (h : i≤m+m) :
    x i=x 0*level w m i := by
  have a := (s.forced (by omega) odd).2
  rw [Rat.natCast_add] at a
  induction i with
  | zero => rw [level];grind
  | succ i ih =>
    have t := s.cross (i:=i) (by omega)
    have r := twice w m i
    rw [show read x 0+i*(1+w)=loc w m i by grind,ih (by omega)] at t
    have z := congrArg (fun y : Rat => x 0*y) (steps pos m i)
    dsimp only at z
    have := (locOK pos m i).2
    grind

theorem spokeCriterion {n : Nat} (p : 0<n) (pos : 0<w) (odd : Odd w) :
    (∃ x, Cycle n w x ∧ x 0=1) ↔ n%2=0 := by
  constructor
  · rintro ⟨x,s,_⟩;exact (s.forced p odd).1
  · intro h;rw [show n=n/2+n/2 by omega];exact ⟨_,levelCycle pos (n/2),rfl⟩

theorem spokeUnique {x : Nat → Rat} (s : Cycle (m+m) w x)
    (pos : 0<w) (odd : Odd w) (p : 0<m) (one : x 0=1)
    (h : i+j=m+m) : x i=level w m i ∧ x i=x j := by
  rw [s.canonical pos odd p (show i≤m+m by omega),s.canonical pos odd p (show j≤m+m by omega),one,
    mirrored pos h];simp
end Wheel12
