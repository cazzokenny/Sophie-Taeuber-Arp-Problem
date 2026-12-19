import Plus.Work69Charges
import Plus.Work69Complete
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Ring65
open Floor69 (Bulk Heavy)
namespace Crown69
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

open Shape
theorem valueT2 (a b c d : Int) :
    rawData s L W R E L a b c d = evaluateFive T2 (checkSign T2 a b c d) s a b c d := by
  simp [rawData,evaluateFive,checkSign,sign,signed,lastX,Ring65.value,surface,cap,patch,orbit,wind,spin,nxt]
  have h0 := negSq_flip (a)
  have h1 := negSq_flip (b)
  have h2 := negSq_flip (c)
  have h3 := negSq_flip (d)
  have h4 := negSq_flip (a + b)
  have h5 := negSq_flip (a + d)
  have h6 := negSq_flip (c + d)
  have h7 := negSq_flip (-b + c + d)
  repeat' apply And.intro
  all_goals grind

theorem denyT2 (u : Pocket s 9 L W R E L) : False := by
  obtain ⟨a,b,c,d,h,e⟩ := decode u tileT2 (by simp [KnownSides,Known,TypeOK,orbit,wind,nxt])
  rw [valueT2] at e
  obtain ⟨w,m,g⟩ := e
  have z : (T2,checkSign T2 a b c d)∈registry := (member _ _).mpr (feasibleT2 h)
  exact checkedAll _ z w m ⟨s,a,b,c,d,⟨h,rfl⟩,g⟩

end Crown69
