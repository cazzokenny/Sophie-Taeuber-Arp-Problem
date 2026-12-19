import Plus.StepPrimitive47
open Poly Gaps05 Guill05
namespace Gap47
set_option maxHeartbeats 1400000
variable {A B k U V X Y Z T δ : Int}

theorem Conic.tag (e : Conic A B k U V X Z T)
    (m : 47∣(2*B*V)^23-δ) (u : δ*δ=1) : 47∣Z^23-δ := by
  have s := e.symbol
  rw [Int.mul_pow] at s
  have g := Int.dvd_mul_of_dvd_left (c:=Z^23) m
  have q : 47∣δ*Z^23-1 := Zig.viaD (Int.dvd_sub s g) (by grind)
  exact Zig.viaD (Int.dvd_mul_of_dvd_right (b:=δ) q) (by rw [Int.mul_sub,←Int.mul_assoc,u];grind)

theorem firstCase (e : Primitive 2 3 6 X Y Z T) : False := by
  have w := (e.common sm2 sm3 sm6).2
  have r := e.first;have s := e.second
  have a : Conic 3 6 6 2 7 Y Z T :=
    ⟨by decide,by decide,by decide,by decide,sm3,sm6,sm6,by decide,by grind,e.z,
      u47 (by decide) e.uz,w⟩
  have b : Conic 2 6 12 9 11 X Z T :=
    ⟨by decide,by decide,by decide,by decide,sm2,sm6,sm12,by decide,by grind,e.z,
      u47 (by decide) e.uz,w⟩
  have := a.tag (δ:=1) (by decide +kernel) (by decide)
  have := b.tag (δ:= -1) (by decide +kernel) (by decide)
  omega

theorem thirdCase (e : Primitive 6 2 3 X Y Z T) : False := by
  have w := (e.common sm6 sm2 sm3).2
  have r := e.first;have s := e.second
  have a : Conic 2 3 6 3 10 Y Z T :=
    ⟨by decide,by decide,by decide,by decide,sm2,sm3,sm6,by decide,by grind,e.z,
      u47 (by decide) e.uz,w⟩
  have b : Conic 6 3 12 2 14 X Z T :=
    ⟨by decide,by decide,by decide,by decide,sm6,sm3,sm12,by decide,by grind,e.z,
      u47 (by decide) e.uz,w⟩
  have := a.tag (δ:= -1) (by decide +kernel) (by decide)
  have := b.tag (δ:=1) (by decide +kernel) (by decide)
  omega
end Gap47
