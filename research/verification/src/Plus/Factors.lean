import Plus.Distinct73
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1400000
def norm (n : Nat) := n/(Nat.gcd n 256)
def regular (n : Nat) := 0<n ∧ norm n%2=1 ∧ n ∣ 256*norm n
instance (n) : Decidable (regular n) := by unfold regular;infer_instance
theorem table :
    seed.Nodup ∧ (∀ a ∈ seed, regular a ∧ a≤14112 ∧ 768≤a) ∧
    regular 16128 ∧ regular 672 ∧ (∀ a∈seed, ∀ b∈seed, a<b → 385*a≤384*b) := by
  decide +kernel

theorem scaledEight {x : Rat} {a b : Nat} (h : regular b) (e : x*b=a) : Hot 0 (x*2^8) := by
  obtain ⟨p,u,v⟩ := h
  obtain ⟨k,t⟩ := v
  refine hotFrac (a:=↑(a*k:Nat)) (b:=↑(norm b)) (by omega) ?_
  have g := congrArg (fun z : Nat => (z:Rat)) t
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at g
  rw [Rat.intCast_natCast,Rat.intCast_natCast,Rat.natCast_mul,Rat.mul_assoc,show (2:Rat)^8=256 by grind,
    g,←Rat.mul_assoc,e]

theorem factorParity {i a b : Nat} {x y : Rat} (k : side i 9 x)
    (f : Reads (a,b) y) (p : regular a) (q : regular b) : side i 1 (x*y) := by
  have h := scaledEight q (a:=a) f.eq
  have u := Rat.mul_inv_cancel y (by have := f.pos;grind)
  unfold side at *;split at k <;> split
  · apply Hot.reduce (l:=8)
    rw [Rat.mul_assoc];exact k.join h
  · omega
  · omega
  · obtain ⟨v,l,e⟩ := k
    refine ⟨v*y⁻¹,?_,?_⟩
    · apply Hot.reduce (l:=8)
      rw [Rat.mul_assoc]
      have w : y*b=a := f.eq
      exact l.join (scaledEight p (a:=b) (by rw [←w,←Rat.mul_assoc,Rat.mul_comm y⁻¹,u];grind))
    · rw [show x*y*(v*y⁻¹)=x*v*(y*y⁻¹) by grind,e,u];grind

def factor (i a : Nat) : Fr := if i=24 then (a,16128) else (672,a)
def val (q : Fr) := (q.1:Rat)/q.2
theorem dimFact {i a : Nat} (ha : a∈seed) :
    Reads (factor i a) (val (factor i a)) ∧
    regular (factor i a).1 ∧ regular (factor i a).2 ∧ 8*val (factor i a)≤7 := by
  have k := table.2.1 a ha
  have p : regular (factor i a).1 ∧ regular (factor i a).2 ∧
      8*(factor i a).1≤7*(factor i a).2 := by
    have := table.2.2.1;have := table.2.2.2.1
    unfold factor;split <;> simp only <;> exact ⟨by first | assumption | exact k.1,by first | assumption | exact k.1,by omega⟩
  have lo := Rat.natCast_pos.mpr p.1.1
  have hi := Rat.natCast_pos.mpr p.2.1.1
  have t : Reads (factor i a) (val (factor i a)) :=
    ⟨by unfold val;rw [Rat.div_def];exact Rat.mul_pos lo (Rat.inv_pos.mpr hi),hi,
      Rat.div_mul_cancel (by grind)⟩
  have w := Rat.natCast_le_natCast.mpr p.2.2
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at w
  exact ⟨t,p.1,p.2.1,leScale hi (by rw [Rat.mul_assoc,t.eq];exact w)⟩

theorem factorSize {a : Nat} (ha : a∈seed) :
    24*(val (factor 24 a)*val (factor 25 a))=1 := by
  let x := val (factor 24 a)
  let y := val (factor 25 a)
  have f : x*(↑(16128:Nat):Rat)=a := (dimFact (i:=24) ha).1.eq
  have g : y*a=↑(672:Nat) := (dimFact (i:=25) ha).1.eq
  have p := Rat.natCast_pos.mpr (show 0<16128 by decide)
  change 24*(x*y)=1
  apply canc p
  rw [show 24*(x*y)*↑(16128:Nat)=24*y*(x*↑(16128:Nat)) by grind,f,Rat.mul_assoc,g]
  simp;grind

namespace Data
variable {N m r : Nat} (d : Data N m r)
def item (b : Bool) (i a : Nat) := d.X b i*val (factor i a)
theorem shapeParts (hm : 260≤m) (b : Bool) {a : Nat} (ha : a∈seed) :
    d.item b 24 a*d.item b 25 a=d.A := by
  have p := (d.xLaw b).product 24 (by omega) (by omega)
  simp only [Rat.natCast_ofNat] at p
  have q := factorSize ha
  unfold item
  rw [show d.X b 24*val (factor 24 a)*(d.X b 25*val (factor 25 a))=
    d.X b 24*d.X b 25*(val (factor 24 a)*val (factor 25 a)) by grind,p]
  have e := congrArg (fun t : Rat => d.A*t) q;dsimp only at e;grind

theorem itemParity (odd : N%2=1) (hm : 260≤m) (b : Bool) {a i : Nat} (ha : a∈seed) (hi : i=24 ∨ i=25) :
    side i 1 (d.item b i a) := by
  have g := d.indexParity odd (j:=i) (by omega) (by omega)
  have l : side i 9 (d.X b i) := by
    unfold X;split
    · exact g.1.shrink (by omega)
    · exact g.2.shrink (by omega)
  have q := dimFact (i:=i) ha
  exact factorParity (a:=(factor i a).1) (b:=(factor i a).2) l q.1 q.2.1 q.2.2.1
#print axioms shapeParts
#print axioms itemParity
end Data
end Exact
