import Plus.CrownUnits
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}
variable {q : Nat} {D C u v d : Int}

theorem Same.times (g : Same q a b) (h : Same q x y) : Same q (a*x) (b*y) := by
  unfold Same at *;rw [Int.mul_emod,Int.mul_emod b,g,h]
theorem Same.minus (g : Same q a b) (h : Same q x y) : Same q (a-x) (b-y) := by
  unfold Same at *;rw [Int.sub_emod,Int.sub_emod b,g,h]
theorem Same.self (q : Nat) (a : Int) : Same q a a := rfl
theorem Same.join (g : Same q a b) (h : Same q b x) : Same q a x := Eq.trans g h
theorem Same.rev (g : Same q a b) : Same q b a := Eq.symm g
theorem Same.sq (g : Same q a b) : Same q (a^2) (b^2) := by
  rw [show a^2=a*a by grind,show b^2=b*b by grind];exact g.times g
theorem Same.cancel (h : Poly.IsPrime q) (g : ¬(q:Int)∣x) (e : Same q (x*a) (x*b)) :
    Same q a b := by
  rw [Same.iff] at *
  exact Zig.remove h g (by rw [Int.mul_sub];exact e)

def FieldTest (q : Nat) (y : Bool) (d i j : Int) :=
  ∃z : Int, 0≤z ∧ z<q ∧
    if y then Same q (d*z^2*(1-z)) (j-(i+j)*z)
    else Same q (d*z*(1-z)) (i-(i+j)*z)

theorem inField (h : Poly.IsPrime q) (c : ¬(q:Int)∣C) (e : Same q D (d*C))
    (l : 0<v) (z : ¬(q:Int)∣v) {y : Bool} (f : Equation y D C i j u v) :
    FieldTest q y d i j := by
  obtain ⟨t,a,b,w⟩ := reduce h l z u
  have p := (Same.self q v).minus w
  have r := (Same.self q (i+j)).times w
  refine ⟨t,a,b,?_⟩
  cases y
  · change D*u*(v-u)=C*v*(i*v-(i+j)*u) at f
    apply Same.cancel h (prod h c (Zig.noSq h z))
    have g := ((e.times w).times p).rev
    rw [f] at g
    have k := g.join ((Same.self q (C*v)).times ((Same.self q (i*v)).minus r))
    rw [show C*v^2*(d*t*(1-t))=d*C*(t*v)*(v-t*v) by grind,
      show C*v^2*(i-(i+j)*t)=C*v*(i*v-(i+j)*(t*v)) by grind]
    exact k
  change D*u^2*(v-u)=C*v^2*(j*v-(i+j)*u) at f
  apply Same.cancel h (prod h c (prod h (Zig.noSq h z) z))
  have g := ((e.times w.sq).times p).rev
  rw [f] at g
  have k := g.join ((Same.self q (C*v^2)).times ((Same.self q (j*v)).minus r))
  rw [show C*(v^2*v)*(d*t^2*(1-t))=d*C*(t*v)^2*(v-t*v) by grind,
    show C*(v^2*v)*(j-(i+j)*t)=C*v^2*(j*v-(i+j)*(t*v)) by grind]
  exact k

theorem fieldNecessary {y : Bool} (h : Poly.IsPrime q) (c : ¬(q:Int)∣C) (n : ¬(q:Int)∣D)
    (e : Same q D (d*C)) (g : Root (Equation y D C i j)) :
    FieldTest q y d i j := by
  obtain ⟨_,_,l,r,f⟩ := g
  obtain ⟨_,_,u,v,z,b⟩ := primitivePair h n l r f
  exact inField h c e (by omega) z b
end Count15
