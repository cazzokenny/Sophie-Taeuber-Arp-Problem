import Plus.CutCore
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


def leftAt (q : Box) (y : Int) := if alongX q then q.a else q.e-y
def rightAt (q : Box) (y : Int) := if alongX q then q.b else q.f-y
def breadth (q : Box) := if alongX q then q.b-q.a else q.f-q.e

theorem lengthAt (q : Box) (y : Int) : rightAt q y-leftAt q y=breadth q := by
  unfold rightAt leftAt breadth;split <;> omega

theorem sliceU (v : moves q) :
    q.has (above x (x+y)) ↔ q.c≤y ∧ y<q.d ∧ leftAt q y≤x ∧ x<rightAt q y := by
  unfold moves at v
  simp only [Box.has,above,leftAt,rightAt]
  split <;> unfold alongX alongZ at * <;> omega

theorem sliceV (v : moves q) :
    q.has (below x (x+y)) ↔ q.c<y ∧ y≤q.d ∧ leftAt q y≤x ∧ x<rightAt q y := by
  unfold moves at v
  simp only [Box.has,below,leftAt,rightAt]
  split <;> unfold alongX alongZ at * <;> omega

theorem inside (v : moves q) (a : q.c≤y) (b : y≤q.d) (w : inner s L R q) :
    firstX s y+L≤leftAt q y ∧ rightAt q y≤lastX s y-R := by
  unfold inner at w;unfold moves at v
  unfold firstX lastX leftAt rightAt
  split <;> unfold alongX alongZ at * <;> omega

theorem drawMove {c : Cell} (z : agg (visit c) ps=1) :
    ∃ q∈ps,moves q ∧ q.has c := by
  induction ps with
  | nil => simp [agg] at z
  | cons q l ih =>
    by_cases h : moves q ∧ q.has c
    · exact ⟨q,List.mem_cons_self,h⟩
    have a : visit c q=0 := by unfold visit Box.ind;grind
    obtain ⟨r,u,w⟩ := ih (by rw [agg,a] at z;omega)
    exact ⟨r,List.mem_cons_of_mem q u,w⟩

variable (H : Data p s k ps C D)
include H

theorem exclusivity {d : Box} {c : Cell} (m : q∈ps) (n : d∈ps) (o : q≠d)
    (a : q.has c) (b : d.has c) : False := by
  have t := HalfNet.either m n o a b
  rw [H.g.cover] at t;unfold Box.ind at t;split at t <;> omega

theorem moverArea (m : q∈ps) (v : moves q) :
    0<breadth q ∧ (p:Int)*breadth q*(q.d-q.c)=3*s^2 := by
  have a := H.g.areas _ m
  have ok := H.g.ok _ m;unfold Box.ok at ok
  have w : q.area=2*breadth q*(q.d-q.c) := by
    unfold Box.area breadth;unfold moves alongX alongZ at v
    split <;> rename_i h <;> unfold alongX at h <;> grind
  rw [w] at a
  exact ⟨by unfold breadth;split <;> omega,by grind⟩

theorem contained (m : q∈ps) (v : moves q) (a : q.c≤y) (b : y≤q.d) :
    firstX s y≤leftAt q y ∧ leftAt q y<rightAt q y ∧ rightAt q y≤lastX s y := by
  have := limits H.g m
  have := inside (s:=s) (L:=0) (R:=0) v a b (by unfold inner;omega)
  have := lengthAt q y;have := (moverArea H m v).1
  omega

theorem visited {c : Cell} (m : q∈ps) (v : moves q) (h : q.has c) : agg (visit c) ps=1 := by
  have := aggPos (f:=visit c) m (by intro r;unfold visit Box.ind;grind)
    (by rw [visit,if_pos v,Box.ind,if_pos h])
  have := bits H c;omega
end Cut20
