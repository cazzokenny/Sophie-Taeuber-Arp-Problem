import Plus.Step68Four
open Poly Contact Cut68
namespace Layer68
set_option maxHeartbeats 1100000
variable {E V : Type} [DecidableEq V]

-- The choice of layer has been absorbed into the scale of z and w.
-- sign is an oriented cycle and chi is an indicator vanishing at both poles.
theorem circuitCut (l : List E) (s t : E → V) (z w₀ : V → Rat) (w sign : E → Rat)
    (directions : ∀ e∈l, sign e=0 ∨ sign e=1 ∨ sign e= -1)
    (binary : ∀ v, w₀ v=0 ∨ w₀ v=1)
    (cycle : ∀ v, flow s t sign l v=0)
    (bank : ∀ v, w₀ v≠0 → flow s t w l v=0)
    (ordinary : ∀ e∈l, drop s t z e*w e=1)
    (a : ∀ e∈l, O 2 (sign e*drop s t z e))
    (b : ∀ e∈l, O 2 (w e*drop s t w₀ e))
    (m : ∀ e∈l, minimal (sign e*drop s t z e) ↔ minimal (w e*drop s t w₀ e)) :
    let k := count l (fun e => minimal (sign e*drop s t z e))
    let r := count l (fun e => higher (sign e*drop s t z e))
    let u := count l (fun e => higher (w e*drop s t w₀ e))
    2∣k ∧ (r+u)%2=(k/2)%2 := by
  have e (i : E) (n : i∈l) : sign i*drop s t z i*(w i*drop s t w₀ i)=sign i*drop s t w₀ i := by
    rw [show sign i*drop s t z i*(w i*drop s t w₀ i)=
       sign i*(drop s t z i*w i)*drop s t w₀ i by grind,ordinary i n]
    grind
  have d : tot l (fun i => sign i*drop s t z i*(w i*drop s t w₀ i))=0 := by
    rw [rewriteSum e]
    exact conserve s t sign l w₀ (fun v _ => cycle v)
  apply parity l (fun i => sign i*drop s t z i) (fun i => w i*drop s t w₀ i) a b m _
    (conserve s t sign l z (fun v _ => cycle v)) (conserve s t w l w₀ bank) d
  intro i n
  rw [e i n];have := directions i n;have := binary (s i);have := binary (t i)
  unfold drop;grind

-- Changing the scale leaves the reciprocal law and the balances intact.
theorem normalized {z : V → Rat} {w : E → Rat} {c : E → Int} {l : List E}
    {s t : E → V} {k : Rat} (b : k≠0) (p : ∀ v, flow s t w l v=0)
    (h : ∀ i∈l, drop s t z i*w i=c i) :
    (∀ v, flow s t (fun i => k*w i) l v=0) ∧
    ∀ i∈l, drop s t (fun v => z v/k) i * (k*w i)=c i := by
  constructor
  · intro v
    have a : flow s t (fun i => k*w i) l v=k*flow s t w l v := by
      unfold flow;rw [←scale];apply rewriteSum;intros;grind
    rw [a,p];grind
  intro i n
  rw [←h i n]
  unfold drop
  have x : z (s i)/k*k=z (s i) := Rat.div_mul_cancel b
  have y : z (t i)/k*k=z (t i) := Rat.div_mul_cancel b
  grind
end Layer68
