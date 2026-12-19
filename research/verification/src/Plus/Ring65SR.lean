import Plus.Ring65Form
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem idSR : Identity S R := by
  intro s a b c u v h k m n l
  simp [wing,tight,raw,Box.area,V.z,surface,cap,patch,negSq,Int.max_def,Int.min_def]
  grind (splits := 32)
#print axioms idSR

end Ring65
