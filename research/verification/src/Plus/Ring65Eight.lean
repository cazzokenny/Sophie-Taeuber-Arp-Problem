import Plus.Ring65Shell
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

inductive Eight (P : D → D → D → D → D → Prop) : Prop
  | para1 : P N W S E N → Eight P
  | para2 : P N W S E L → Eight P
  | para3 : P N W R E L → Eight P
  | trap1 : P L W R E N → Eight P
  | trap2 : P L W R E L → Eight P
  | trap3 : P L W R N N → Eight P
  | trap4 : P L W R N L → Eight P
  | trap5 : P L S R N L → Eight P

theorem Eight.map {P Q : D → D → D → D → D → Prop} (e : Eight P)
    (f : ∀j a b c z,P j a b c z → Q j a b c z) : Eight Q := by
  cases e with
  | para1 h => exact .para1 (f _ _ _ _ _ h)
  | para2 h => exact .para2 (f _ _ _ _ _ h)
  | para3 h => exact .para3 (f _ _ _ _ _ h)
  | trap1 h => exact .trap1 (f _ _ _ _ _ h)
  | trap2 h => exact .trap2 (f _ _ _ _ _ h)
  | trap3 h => exact .trap3 (f _ _ _ _ _ h)
  | trap4 h => exact .trap4 (f _ _ _ _ _ h)
  | trap5 h => exact .trap5 (f _ _ _ _ _ h)

end Ring65
