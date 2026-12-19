import FixedPoint
import EnvelopeFields
import Plus.ContactScale
open Poly Linear78 Search74 System75 Rebuild77
namespace Lock100
open Chart99
set_option maxHeartbeats 2000000
variable {s D : Int} {r k : Nat} {P : Positions} {d : MapData} {l : List Lock}

def shape (X : Table) (d : MapData) (D : Int) (l : List Lock) (i : Nat) :=
  Poly.tight (unpackBox (fun a => eval D (guess l) (cap X d i a)))

theorem mulMin (z : 0<D) (a b : Int) :
    min a b*D=min (a*D) (b*D) := by
  by_cases h : a≤b
  · have w := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt z);rw [Int.min_eq_left h,Int.min_eq_left w]
  have w := Int.mul_le_mul_of_nonneg_right (show b≤a by omega) (Int.le_of_lt z);rw [Int.min_eq_right (by omega : b≤a),Int.min_eq_right w]

theorem mulMax (z : 0<D) (a b : Int) :
    max a b*D=max (a*D) (b*D) := by
  by_cases h : a≤b
  · have w := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt z);rw [Int.max_eq_right h,Int.max_eq_right w]
  have w := Int.mul_le_mul_of_nonneg_right (show b≤a by omega) (Int.le_of_lt z);rw [Int.max_eq_left (by omega : b≤a),Int.max_eq_left w]

theorem scaleTight (z : 0<D) (B : Int → Int) :
    stretch D (Poly.tight (unpackBox B))=
    Poly.tight (unpackBox fun a => B a*D) := by
  simp only [stretch,Poly.tight,unpackBox,mulMax z,mulMin z,Int.sub_mul,Int.neg_mul,Int.add_mul]

theorem sameScale (cfg : Context s r k P d) (h : pins (P.map Prod.fst) r k d D l=true)
    (i : Nat) :
    stretch D (decode s P i)=stretch s (shape (P.map Prod.fst) d D l i) := by
  have a : 0<D := (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1).1
  rw [decode,shape,scaleTight a,scaleTight cfg.positive]
  apply congrArg Poly.tight
  apply congrArg unpackBox
  funext j
  have f := each cfg h (cap (P.map Prod.fst) d i j)
  rw [capValue cfg] at f
  rw [Int.mul_comm, f,Int.mul_comm]

theorem inject {p q : Box} (z : 0<D) (h : stretch D p=stretch D q) : p=q := by
  cases p;cases q
  simp only [stretch,Box.mk.injEq] at *
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := h
  repeat' apply And.intro
  all_goals apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt z);assumption

theorem identify (p q : Box) (j : Nat) (z : 0<D) :
    pairOK (stretch D p) (stretch D q) j ↔ pairOK p q j := by
  have turn : oriented (stretch D p) j=stretch D (oriented p j) := by
    unfold oriented;split
    · apply ContactOrder.turnsStretch
    exact ContactOrder.turnsStretch (mirror p) _ _
  unfold pairOK
  rw [turn]
  let w := oriented p j
  have e : move (stretch D w) ((stretch D q).a-(stretch D w).a)
             ((stretch D q).c-(stretch D w).c)=
           stretch D (move w (q.a-w.a) (q.c-w.c)) := by
    simp only [stretch,move,Int.add_mul,Int.sub_mul]
  exact ⟨fun a => inject z (e.symm.trans a),fun a => e.trans (congrArg (stretch D) a)⟩

#print axioms sameScale
#print axioms identify
end Lock100
