import Plus.Ring65Remaining
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

def valueAt (l : List Int) (x : Int) := hom 0 x 1 l

def divided (x : Int) : List Int → List Int
  | [] => []
  | [_] => []
  | _ :: b :: l => valueAt (b::l) x :: divided x (b::l)

theorem shrinkList (x : Int) (l : List Int) :
    (divided x l).length=l.length-1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [divided,List.length_cons,ih];simp

theorem valueCons (x a : Int) (l : List Int) :
    valueAt (a::l) x=x*valueAt l x+a := by
  unfold valueAt;rw [hom,Int.one_pow,Int.mul_one]
theorem dividedIdentity (x y : Int) (l : List Int) :
    valueAt l y=valueAt l x+(y-x)*valueAt (divided x l) y := by
  induction l with
  | nil => simp [valueAt,hom,divided]
  | cons a l ih =>
    cases l with
    | nil => simp [valueAt,hom,divided,Int.one_pow]
    | cons b l =>
      rw [divided,valueCons y,valueCons x,valueCons y _ (divided x (b::l)),ih];grind

theorem agree (P Q pts : List Int) (nd : pts.Nodup)
    (a : P.length≤pts.length) (b : Q.length≤pts.length)
    (e : ∀x∈pts,valueAt P x=valueAt Q x) : ∀y,valueAt P y=valueAt Q y := by
  induction pts generalizing P Q with
  | nil =>
    have u := List.eq_nil_of_length_eq_zero (show P.length=0 by simpa using a)
    have v := List.eq_nil_of_length_eq_zero (show Q.length=0 by simpa using b)
    rw [u,v];intro y;rfl
  | cons x l ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp nd
    have k := e _ List.mem_cons_self
    have t : ∀y,valueAt (divided x P) y=valueAt (divided x Q) y := by
      apply ih _ _ n
      · rw [shrinkList];simp at a;omega
      · rw [shrinkList];simp at b;omega
      intro y o
      have v := e _ (List.mem_cons_of_mem x o)
      have ne : y≠x := fun g => m (g ▸ o)
      rw [dividedIdentity x y P,dividedIdentity x y Q,k] at v
      exact Int.eq_of_mul_eq_mul_left (by omega : y-x≠0) (Int.add_left_cancel v)
    intro y
    rw [dividedIdentity x y P,dividedIdentity x y Q,k,t]
#print axioms agree

end Ring65
