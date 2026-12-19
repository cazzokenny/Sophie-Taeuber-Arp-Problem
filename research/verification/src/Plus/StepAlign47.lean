import Plus.StepMod32
open Poly Gaps05 Guill05
namespace Gap47
set_option maxHeartbeats 1600000
variable {x y z t : Int}

structure Middle (x y z t : Int) : Prop where
  one : 6*z^2=x^2+47*t^2
  two : y^2=2*x^2+47*t^2
  py : 0<y
  pz : 0<z
  ny : ¬47∣y
  nz : ¬47∣z
  primY : Prim y t
  primZ : Prim z t
  red : ¬(2∣x ∧ 2∣y ∧ 2∣z ∧ 2∣t)

theorem Middle.even (e : Middle x y z t) : ¬2∣x ∧ ¬2∣y ∧ 2∣z ∧ ¬2∣t := by
  have r := e.one;have k := e.two;have g := e.red
  have := Zig.parity x;have := Zig.parity y;have := Zig.parity z;have := Zig.parity t
  omega

theorem Middle.low (e : Middle x y z t) : Conic 2 1 1 1 7 x y t :=
  ⟨by decide,by decide,by decide,by decide,sm2,sm1,sm1,by decide,
    by have := e.two;grind,e.py,u47 (by decide) e.ny,e.primY⟩

theorem Middle.top (e : Middle x y z t) : Conic 1 12 1 1 2 y z t :=
  ⟨by decide,by decide,by decide,by decide,sm1,sm12,sm1,by decide,
    by have := e.one;have := e.two;grind,e.pz,u47 (by decide) e.nz,e.primZ⟩

theorem Middle.cross (e : Middle x y z t) : Conic 1 6 1 7 4 x z t :=
  ⟨by decide,by decide,by decide,by decide,sm1,sm6,sm1,by decide,
    by have := e.one;grind,e.pz,u47 (by decide) e.nz,e.primZ⟩

theorem Middle.link (e : Middle x y z t) : 47∣24*z-y := by
  have a := e.low.tag (δ:=1) (by decide +kernel) (by decide)
  have b := e.top.tag (δ:=1) (by decide +kernel) (by decide)
  have l : (47:Int)∣(24*z)^23-1 := by
    have q : (47:Int)∣24^23-1 := by decide +kernel
    rw [Int.mul_pow]
    exact Zig.viaD (multi (p:=47) q b) (by grind)
  have c := e.top.test
  have d : (↑(47:Nat):Int)∣(24*z+y)*(24*z-y) :=
    ⟨12*z^2+t^2,by grind⟩
  by_cases r : (↑(47:Nat):Int)∣24*z+y
  · have u : (↑(47:Nat):Int)∣24*z- -y := Zig.viaD r (by grind)
    have w := congrPow u 23
    rw [Int.neg_pow,show 23%2=1 by decide,Int.pow_one] at w
    omega
  exact Zig.remove prime47 r d

theorem Middle.exclude (e : Middle x y z t) : False := by
  obtain ⟨ox,oy,ez,ot⟩ := e.even
  obtain ⟨v,u,g⟩ := e.cross.align
  have ov : ¬2∣v := by have := Zig.parity v;have := Zig.parity x;omega
  have r := e.link
  have h : 47∣1*7*y-2*1*v := by
    obtain ⟨j,p⟩ := id g
    obtain ⟨o,r⟩ := r
    exact ⟨7*(j-o)+v,by grind⟩
  have l := e.low.change u (Or.inl rfl)
  have m := e.low.change u (Or.inr rfl)
  have k := e.cross.change u (Or.inl rfl)
  have n := e.cross.change u (Or.inr rfl)
  apply no32 (x:=v) (by rw [u];exact e.one) (by rw [u];exact e.two) ov oy ez ot
  · exact allowed16 (by omega) (by omega)
      (by rw [show 7*y+2*v+47*t=L 2 1 1 1 7 v y t by unfold L;grind];exact l.classify h)
      (by rw [show 7*y+2*v-47*t=L 2 1 1 1 7 v y (-t) by unfold L;grind];exact m.classify h)
  exact allowed16 (by omega) (by omega)
    (by rw [show 24*z+7*v+47*t=L 1 6 1 7 4 v z t by unfold L;grind];exact k.classify g)
    (by rw [show 24*z+7*v-47*t=L 1 6 1 7 4 v z (-t) by unfold L;grind];exact n.classify g)
end Gap47
