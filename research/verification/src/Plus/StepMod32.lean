import Plus.StepTwoCases
open Poly Gaps05 Guill05
namespace Gap47
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {x y z t a b : Int}

def odd16 : List Int := [1,3,5,7,9,11,13,15]
def ok (a t : Int) : Bool :=
  (a+47*t)%16 == 2 || (a+47*t)%16 == 6 || (a-47*t)%16 == 2 || (a-47*t)%16 == 6
def local32 (x y t : Int) : Bool :=
  ((x^2+47*t^2)%32 == 0 || (x^2+47*t^2)%32 == 24) &&
  ((y^2-2*x^2-47*t^2)%32 == 0) && ok (7*y+2*x) t && ok (7*x) t

theorem obstruction32 :
    (odd16.all fun x => odd16.all fun y => odd16.all fun t => !local32 x y t)=true := by
  decide +kernel

theorem PositiveClass.mod16 (h : PositiveClass a) (q : a%4=2) :
    a%16=2 ∨ a%16=6 := by
  obtain ⟨d,u,k,rfl⟩ := h
  have := Zig.sq8 u
  rcases k with rfl|rfl|rfl|rfl <;> omega

theorem allowed16 (u : a%2=1) (v : t%2=1)
    (m : PositiveClass (a+47*t)) (n : PositiveClass (a-47*t)) : ok a t=true := by
  simp only [ok,Bool.or_eq_true,beq_iff_eq]
  by_cases q : (a+47*t)%4=2
  · exact Or.inl (Or.inl (m.mod16 q))
  have := n.mod16 (by omega);omega

theorem mod16 (h : ok a t=true) (r : a%16=b%16) : ok b (t%16)=true := by
  simp only [ok,Bool.or_eq_true,beq_iff_eq] at *
  omega

theorem reduce32 (x : Int) : (x%16)^2%32=x^2%32 := by
  obtain ⟨k,g⟩ := (show (16:Int)∣x-x%16 by omega)
  have e : x^2-(x%16)^2=32*(x*k-8*k^2) := by
    rw [show x%16=x-16*k by omega];grind
  omega

theorem no32 (one : 6*z^2=x^2+47*t^2) (two : y^2=2*x^2+47*t^2)
    (ox : ¬2∣x) (oy : ¬2∣y) (ez : 2∣z) (ot : ¬2∣t)
    (a : ok (7*y+2*x) t=true) (b : ok (24*z+7*x) t=true) : False := by
  have mem (d : Int) (l : ¬2∣d) : d%16∈odd16 := by simp [odd16];omega
  have w := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp obstruction32 _ (mem x ox)) _ (mem y oy)) _ (mem t ot)
  have m := mod16 a (b:=7*(y%16)+2*(x%16)) (by omega)
  have n := mod16 b (b:=7*(x%16)) (by omega)
  have l := reduce32 x;have := reduce32 y;have := reduce32 t
  obtain ⟨v,k⟩ := id ez
  have s : z^2=4*v^2 := by rw [k];grind
  have := Zig.parity v
  have e : local32 (x%16) (y%16) (t%16)=true := by
    simp only [local32,m,n,Bool.and_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    omega
  rw [e] at w;contradiction
end Gap47
