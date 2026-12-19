import Plus.CutBudget
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


def piece (s : Int) (q : Box) (y : Int) :=
  acc (-s) s (fun j => visit (above j (j+y)) q)

theorem accZero (a b : Int) : acc a b (fun _ => 0)=0 := by
  have f (n : Nat) : sum (fun _ => 0) a n=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum,ih,Int.add_zero]
  exact f _

theorem consRows (s : Int) (q : Box) (ps : List Box) (y : Int) :
    U (q::ps) s y s=piece s q y+U ps s y s := by
  unfold U piece acc
  rw [show s- -s=s+s by omega]
  exact sumAdd (fun j => visit (above j (j+y)) q)
    (fun j => agg (visit (above j (j+y))) ps) (-s) (s+s).toNat

theorem nilRows (s y : Int) : U [] s y s=0 := by
  unfold U
  rw [←show s- -s=s+s by omega]
  exact accZero (-s) s

variable (H : Data p s k ps C D)
include H

theorem contribution (m : q∈ps) (v : moves q) (y : Int) : piece s q y=fee q y := by
  unfold piece fee
  by_cases h : q.c≤y ∧ y<q.d
  · have := contained H m v h.1 (by omega)
    unfold firstX lastX at this
    have k1 : acc (-s) s (fun j => visit (above j (j+y)) q)=
        acc (-s) s (strip (leftAt q y) (rightAt q y) 1) := by
      apply accEq
      intro j _ _;dsimp only
      rw [visit,if_pos v,Box.ind]
      have := sliceU (x:=j) (y:=y) v;unfold strip;grind
    rw [k1,stripSum (by omega) (by omega) (by omega),Int.one_mul,lengthAt,strip,if_pos h]
  rw [strip,if_neg h,←accZero (-s) s]
  apply accEq
  intro j _ _;dsimp only
  rw [visit,if_pos v,Box.ind,if_neg (by have := sliceU (x:=j) (y:=y) v;grind)]

/-- Above a cut crossed by no moving tile, the total is an integer
multiple of one tile area. This also handles tiles ending on the cut. -/
theorem aboveCost (m : q∈ps) (d : moves q → q.d≤0 ∨ 0≤q.c) :
    ∃ n : Int,(p:Int)*acc 0 s (piece s q)=3*n*s^2 := by
  by_cases v : moves q
  case neg =>
    have i : piece s q=(fun _ => 0) := by
      funext y;unfold piece;simp only [visit,if_neg v,accZero]
    exact ⟨0,by rw [i,accZero];grind⟩
  have i : piece s q=fee q := funext (contribution H m v)
  rw [i]
  rcases d v with b|b
  · have h : acc 0 s (fee q)=acc 0 s (fun _ => 0) := by
      apply accEq;intro j a _;unfold fee strip;split <;> omega
    exact ⟨0,by rw [h,accZero];grind⟩
  have := limits H.g m
  have := H.g.ok _ m;unfold Box.ok at this
  refine ⟨1,?_⟩
  rw [fee,stripSum b (by omega) (by omega),←Int.mul_assoc,(moverArea H m v).2,Int.mul_one]

theorem upperIntegral (d : ∀ q∈ps,moves q → q.d≤0 ∨ 0≤q.c) :
    ∃ n : Int,(p:Int)*acc 0 s (fun y => U ps s y s)=3*n*s^2 := by
  suffices f : ∀ l : List Box,(∀ q∈l,q∈ps) →
      ∃ n : Int,(p:Int)*acc 0 s (fun y => U l s y s)=3*n*s^2 from f ps (by simp)
  intro l
  induction l with
  | nil => intro _;exact ⟨0,by simp only [nilRows,accZero];grind⟩
  | cons q l ih =>
    intro h;rw [List.forall_mem_cons] at h
    obtain ⟨i,a⟩ := aboveCost H h.1 (d _ h.1)
    obtain ⟨j,b⟩ := ih h.2
    refine ⟨i+j,?_⟩
    simp only [consRows]
    rw [accAdd _ _ (piece s q) (fun y => U l s y s)]
    grind
end Cut20
