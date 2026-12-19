import Plus.StepAlign47
open Poly Gaps05 Guill05
namespace Gap47
set_option maxHeartbeats 1300000
variable {X Y Z T : Int}
theorem secondCase (e : Primitive 3 6 2 X Y Z T) : False := by
  have a := e.first;have b := e.second
  have c := Zig.parity X
  have d := Zig.parity Z
  have f := Zig.parity Y
  have k := Zig.parity T
  obtain ⟨x,hx⟩ := (show 2∣X by omega)
  have z3 : (↑(3:Nat):Int)∣Z := by
    have p : IsPrime 3 := primeTest 3 (by decide) (by decide)
    exact sqDvd p ⟨Y^2+47*T^2,by grind⟩
  rw [hx] at a
  have m : Y^2=2*x^2+47*T^2 := by grind
  have r := Zig.parity x
  obtain ⟨z,hz⟩ := (show 6∣Z by omega)
  rw [hz] at b
  have n : 6*z^2=x^2+47*T^2 := by grind
  obtain ⟨py,pz⟩ := e.common sm3 sm6 sm2
  have t : Prim z T := by
    intro q h u f
    exact pz q h u (by rw [hz];exact Int.dvd_mul_of_dvd_right f)
  have v := e.z;have w := e.uz
  have o : ¬(2∣x ∧ 2∣Y ∧ 2∣z ∧ 2∣T) := by
    rintro ⟨h,i,j,k⟩
    exact e.reduced 2 (by decide) (by omega) i (by omega) k
  exact Middle.exclude ⟨n,m,e.y,by omega,e.uy,by omega,py,t,o⟩
end Gap47
