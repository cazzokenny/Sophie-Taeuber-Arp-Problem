import Plus.Last
open Poly Poly.Lengths Peel
namespace Exact.Data
set_option maxHeartbeats 1700000
variable {N m r : Nat} (d : Data N m r)
theorem wide (hm : 260≤m) : 384<385*d.W := by
  have v := widthGap m r hm (by have := d.rem;omega)
  rw [←d.cnt] at v
  have z := Rat.natCast_lt_natCast.mpr v
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at z
  apply small d.pn
  rw [d.weight,Rat.mul_assoc,Rat.mul_assoc (m:Rat),d.area];grind

theorem xBetween {j : Nat} (p : 1≤j) (q : j≤m+1) (b : Bool) :
    d.v j≤d.X b j ∧ d.X b j≤d.u j := by
  have := d.vu p q
  unfold X;split <;> grind

theorem partsShort (hm : 260≤m) (f : Bool) {i a : Nat} (ha : a ∈ seed) (hi : i=24 ∨ i=25) :
    0<d.item f i a ∧ d.item f i a<d.v i := by
  have w := dimFact (i:=i) ha
  have t := d.xBetween (j:=i) (by omega) (by omega) f
  have y := Rat.mul_le_mul_of_nonneg_right t.2 (Rat.le_of_lt w.1.pos)
  have z := d.wide hm
  have l := Rat.mul_lt_mul_of_pos_right (show val (factor i a)<d.W by grind)
    (d.up (j:=i) (by omega) (by omega))
  exact ⟨Rat.mul_pos ((d.xLaw f).pos i (by omega) (by omega)) w.1.pos,
    by unfold item v;grind⟩

def live (t : Option Bool) (j : Nat) :=
  (match t with | none => 2 | some _ => 25)≤j ∧ j≤d.height t
theorem liveRange {t : Option Bool} {j : Nat} (a : d.live t j) :
    2≤j ∧ j≤m+1 ∧ d.atWeight j (d.track t j) := by
  have v := d.cap (Nat.le_trans a.2 (d.heightLe t))
  cases t with
  | none => exact ⟨a.1,v,.inr (.inr ⟨a.2,rfl⟩)⟩
  | some f =>
    have q : 25≤j := a.1
    exact ⟨by omega,v,d.slot f⟩

theorem separate (odd : N%2=1) (hm : 260≤m) (f : Bool) {i a : Nat}
    (ha : a ∈ seed) (hi : i=24 ∨ i=25) {t : Option Bool} {j : Nat} (l : d.live t j) :
    d.item f i a ≠ d.track t j := by
  have h := d.liveRange l
  have b := d.partsShort hm f ha hi
  by_cases eq : i%2=j%2
  · by_cases lt : i<j
    · have := d.ordered odd (i:=i) (by omega) h.2.1 lt eq (.inr (.inl rfl)) h.2.2
      grind
    cases t with
    | some g =>
      have k : 25≤j := l.1
      have q : j=i := by omega
      subst j
      have := d.xBetween (j:=i) (by omega) (by omega) g
      unfold track;grind
    | none =>
      have z := d.midrange odd h.1 l.2
      have u := d.xBetween (j:=j) (by omega) h.2.1 f
      have pm : 1<(m:Rat) := Rat.natCast_lt_natCast.mpr (show 1<m by omega)
      have e := Rat.mul_le_mul_of_nonneg_left u.1 (show 0≤(m:Rat)+1 by grind)
      have e' := Rat.mul_le_mul_of_nonneg_left u.2 (show 0≤(m:Rat)-1 by grind)
      exact avoidFinite (d.xLaw f) d.pa hm h.1 (by omega) eq ha hi (x:=d.g j)
        (by grind) (by grind)
  have p := d.itemParity odd hm f ha hi
  cases t with
  | none => exact conflict p (d.gParity odd (j:=j) (by omega) l.2) eq (by omega)
  | some g =>
    have k : j≤m := l.2
    have z := d.indexParity odd (j:=j) (by omega) k
    have e : side j ((m-j)/2) (d.X g j) := by unfold X;split;exact z.1;exact z.2
    exact conflict p e eq (by omega)

theorem orderWidths (hm : 260≤m) {a b : Nat} (ha : a ∈ seed) (hb : b ∈ seed)
    (ab : a<b) (f g : Bool) : d.item f 24 a < d.item g 24 b := by
  have w := d.wide hm
  have p := d.up (j:=24) (by omega) (by omega)
  have y := (d.xLaw g).pos 24 (by omega) (by omega)
  have x := d.xBetween (j:=24) (by omega) (by omega) f
  have z := (d.xBetween (j:=24) (by omega) (by omega) g).1
  unfold v at z
  have v0 := Rat.mul_lt_mul_of_pos_right w p
  have v1 : 384*d.X f 24<385*d.X g 24 := by grind
  have e := Rat.natCast_le_natCast.mpr (table.2.2.2.2 a ha b hb ab)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at e
  have l := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt y)
  have k := Rat.mul_lt_mul_of_pos_right v1 (Rat.natCast_pos.mpr (table.2.1 a ha).1.1)
  have m1 : val (factor 24 a)*(↑(16128:Nat):Rat)=a := (dimFact (i:=24) ha).1.eq
  have m2 : val (factor 24 b)*(↑(16128:Nat):Rat)=b := (dimFact (i:=24) hb).1.eq
  unfold item
  apply small (Rat.natCast_pos.mpr (show 0<16128 by decide))
  rw [Rat.mul_assoc,Rat.mul_assoc (d.X g 24),m1,m2]
  grind
theorem inject (odd : N%2=1) (hm : 260≤m) {f g : Bool} {a b : Nat}
    (ha : a∈seed) (hb : b∈seed) (e : d.item f 24 a=d.item g 24 b) : a=b ∧ f=g := by
  have ab : a=b := by
    by_cases h : a<b
    · have := d.orderWidths hm ha hb h f g;grind
    by_cases k : b<a
    · have := d.orderWidths hm hb ha k g f;grind
    omega
  subst b
  have t := canc (dimFact (i:=24) ha).1.pos e
  have y := d.unique odd (i:=24) (j:=24) (f:=some f) (g:=some g) (by omega)
    (by change 24≤m;omega) (by omega) (by change 24≤m;omega) t
  exact ⟨rfl,Option.some.inj y.2⟩
#print axioms separate
#print axioms inject
end Exact.Data
