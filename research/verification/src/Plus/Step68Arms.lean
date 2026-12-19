import Plus.Step68Core
import Plus.Step68Incidence
import Plus.Step68Affine
import Plus.Step68Residues
namespace Core68
open Count68 Contact Chain68
set_option maxHeartbeats 1400000

variable {T : Type} [BEq T] [LawfulBEq T]
theorem sumLoss (a b : List T) : loss a+loss b≤loss (a++b) := by
  have := addBound a b;have := bound a;have := bound b
  unfold loss;rw [List.length_append];omega

theorem oneGood {a b c : List T} (l : loss (a++b++c)≤1) : a.Nodup ∨ b.Nodup := by
  have g := sumLoss a b;have y := sumLoss (a++b) c
  rw [←iffLen,←iffLen]
  have := bound a;have := bound b
  unfold loss at *;omega

abbrev Tile := Rat × Rat
def key (W : Rat) (i : Tile) := if W*i.1≤i.2 then (W*i.1,i.2) else (i.2,W*i.1)
variable {p m : Nat} {a b c : List Tile} {x y U : Rat} {i j : Tile}
def legal (p : Nat) (U : Rat) (i : Tile) :=
  0<i.1 ∧ i.1*i.2=U ∧ O p (1/i.1) ∧ O p i.2

theorem pole (j : p*x=(3*m:Nat)) (h : ¬p∣3*m) : ¬O p x := by
  intro g
  have v := g.divides j (m:=1) (by simp)
  exact h (by simpa using v)
theorem exchange (g : ¬O p x) (u : legal p U i) (v : legal p U j) : x*i.1≠j.2 := by
  intro e
  have t := v.2.2.2.mul u.2.2.1
  apply g
  have z := Rat.div_mul_cancel (a:=1) (b:=i.1) (by have := u.1;grind)
  rw [←e,show x*i.1*(1/i.1)=x*(1/i.1*i.1) by grind,z] at t
  simpa using t

theorem widthKey (q : 0<x) (g : ¬O p x) (u : legal p U i) (v : legal p U j) :
    key x i=key x j ↔ i.1=j.1 := by
  constructor
  · intro e
    have k := exchange g u v
    apply Cut68.prodInj q
    have f : x*i.1=x*j.1 := by
      unfold key at e
      split at e <;> split at e <;> grind
    grind
  intro e
  have f : i.2=j.2 := Cut68.prodInj u.1 (by
    have t := u.2.1;have s := v.2.1;rw [←e] at s;grind)
  simp [key,e,f]

theorem unionWidths (q : 0<x) (g : ¬O p x) (u : ∀ i∈a++b, legal p U i) :
    card (a.map (key x)++b.map (key x))=card (a.map Prod.fst++b.map Prod.fst) := by
  rw [←List.map_append,←List.map_append]
  exact invariant (fun i j k l => widthKey q g (u _ j) (u _ l))

theorem distinctArm {mid : List Tile} (q : 0<x) (g : ¬O p x) (u : ∀ i∈a++b, legal p U i)
    (d : loss (a.map (key x)++b.map (key x)++mid)≤1) :
    (a.map Prod.fst).Nodup ∨ (b.map Prod.fst).Nodup := by
  have j := sumLoss (a.map (key x)++b.map (key x)) mid
  apply oneGood (c:=[])
  rw [List.append_nil]
  have w := unionWidths q g u
  unfold loss at *
  simp only [List.length_append,List.length_map] at *
  omega
end Core68
