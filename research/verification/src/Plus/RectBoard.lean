import Plus.RectTerminal
open Poly Peel Contact
namespace Rect
set_option maxHeartbeats 700000
/-- Allow the tiny components with one or two unit tiles as well. -/
structure Board (m : Nat) (ts : List Box) : Prop where
  pos : 1≤m
  size : ts.length=m
  good : valid ts
  units : equal m ts
  pack : covers ts
variable {m n p : Nat} {ts : List Box} {e : Box}
theorem Board.flip (b : Board m ts) : Board m (ts.map Box.flip) :=
  ⟨b.pos,by rw [List.length_map,b.size],flipValid b.good,flipEqual b.units,flipCover b.pack⟩

theorem Board.bound (b : Board m ts) (q : IsPrime p) (he : e∈ts) :
    small p (fact (m-1):Rat) e.w := by
  have t := small.refl p (Box.nz (b.good _ he))
  have r : rules p 0 e.l e.w ts false := by
    intro s _ fit out
    obtain ⟨c,hc,atBoundary⟩ := coveringLevel p e.l s out
    refine ⟨by have := atLeastOne he fit;omega,by simp,c,hc,?_⟩
    have zero (x : Rat) (v : x=0 ∨ x=1) : window p e.l s c x=0 := by
      unfold window
      split
      · rename_i l;rw [atBoundary x l v];grind
      · rfl
    rw [byArea b.good b.units,integration b.pack,zero 1 (.inr rfl),zero 0 (.inl rfl)];grind
  have z := productFact 0 (m-1)
  rw [Nat.zero_add,fact,Nat.mul_one,Nat.zero_add] at z
  rw [←z]
  exact compression q b.good r (by have := b.pos;have := b.size;omega)
    (by have := atLeastOne he t;omega) (Box.nz (b.good _ he)) t

theorem Board.inverse (b : Board m ts) (he : e∈ts) (pr : IsPrime p) (lt : m<p) :
    O p e.w⁻¹ := by
  have q := b.bound pr he
  apply O.change (O.mul (factorialUnit pr (show m-1<p by omega)) q)
  rw [←Rat.mul_assoc,Rat.inv_mul_cancel _ (factnz _),Rat.one_mul]

theorem Board.pair (b : Board m ts) (he : e∈ts) (pr : IsPrime p) (lt : m<p) :
    O p e.w⁻¹ ∧ O p e.h := by
  have a := b.inverse he pr lt
  refine ⟨a,?_⟩
  apply ((less pr b.pos lt).mul a).change
  calc
    _ = (m:Rat)⁻¹*e.w⁻¹*((m:Rat)*e.w*e.h) := by rw [b.units _ he];grind
    _ = (m*(m:Rat)⁻¹)*(e.w*e.w⁻¹)*e.h := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ (natnz b.pos),Rat.mul_inv_cancel _ (Box.nz (b.good _ he))];grind

theorem Board.force (b : Board m ts) (he : e∈ts)
    (thick : small 2 e.w (fact (m-1):Rat)) (even : small 2 e.w 2) : companion ts e := by
  by_cases g : 3≤m
  · exact extremal ⟨g,b.size,b.good,b.units,b.pack⟩ he thick
  have v := (b.bound twoPrime he).trans even (Box.nz (b.good _ he))
  have f : fact (m-1)=1 := by
    have := b.pos
    rcases (show m=1 ∨ m=2 by omega) with rfl|rfl <;> decide
  rw [f] at v
  apply False.elim
  exact (by decide : ¬(2:Nat)^1∣1) (payPower (n:=1) twoPrime (by simpa using v))
theorem terminalEven (n : Nat) (hn : 3≤n) : small 2 (terminal (n-1)) 2 := by
  have u := (terminalAtTwo _).trans (smallerFact 2 (show 2≤n-1 by omega)) (factnz _)
  exact u
theorem secondEven (m n : Nat) (hm : 1≤m) (l : m≤n) (hn : 4≤n)
    {y : Rat} (f : (m:Rat)*y=n*terminal (n-1)) : small 2 y 2 := by
  by_cases r : 3≤m
  · exact (upperMoved l hm f).trans (smallerFact 2 (show 2≤m-1 by omega)) (factnz _)
  have u := upperMoved (show 4≤n by omega) (by decide) (y:=↑m*y/4)
    (by rw [Rat.natCast_ofNat,Rat.mul_comm,Rat.div_mul_cancel (by decide)];exact f)
  have v : small 2 (↑m*y/4) 2 := u.trans (smallerFact 2 (show 2≤4-1 by decide)) (factnz _)
  have w := Rat.div_mul_cancel (a:=(m:Rat)*y) (b:=4) (by decide)
  rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
  · apply O.change (O.mul (O.natural 2 4) v)
    simp only [Rat.natCast_ofNat,show ((1:Nat):Rat)=1 by decide] at w ⊢
    rw [Rat.one_mul]
    have : y/4*4=y := Rat.div_mul_cancel (by decide)
    rw [show 4*(y/4*(2:Rat)⁻¹)=(y/4*4)*(2:Rat)⁻¹ by grind,this]
  · apply O.change (O.mul (O.natural 2 2) v)
    simp only [Rat.natCast_ofNat] at w ⊢
    have h : 2*(2*y/4)=y := by grind
    rw [←Rat.mul_assoc,h]
end Rect
