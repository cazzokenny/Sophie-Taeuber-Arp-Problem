import OffsetSign
open Linear78 Search74 System75 Rebuild77
namespace Chart99
set_option maxHeartbeats 2200000
variable {s : Int} {r k : Nat} {P : Positions} {d : MapData} {v : Nat → Int}

abbrev Choice := Bool × List Nat
def entry (L : List Form) (i : Nat) := L[i]?.getD (fixed 0)
def gather (L : List Form) : List Nat → Form
 | [] => fixed 0
 | j::l => plus (entry L j) (gather L l)

theorem nonnegative {L : List Form} (h : HoldsAll s v L) (l : List Nat) :
    0≤eval s v (gather L l) := by
  induction l with
  | nil => simp [gather]
  | cons j l ih =>
    rw [gather,valPlus]
    apply Int.add_nonneg _ ih
    unfold entry
    cases e : L[j]? with
    | none => simp
    | some f => exact h f (List.mem_of_getElem? e)

def verifyChoice (L : List Form) (a b : Form) (p : Choice) :=
  same (if p.1 then sub a b else sub b a) (gather L p.2)

theorem lesser {L : List Form} {a b : Form} {p : Choice} (h : HoldsAll s v L)
    (u : verifyChoice L a b p=true) :
    eval s v (if p.1 then b else a)=min (eval s v a) (eval s v b) := by
  have e := sameValue u s v
  have n := nonnegative h p.2
  rw [←e] at n
  cases y : p.1 <;> simp only [y,Bool.false_eq_true,if_false,if_true,valSub] at * <;> omega

def cap (X : Table) (d : MapData) (i : Nat) (a : Int) :=
  pull (matrix d) (upper (sites X) i a)

def neighbor (X : Table) (d : MapData) (i : Nat) (a : Int) :=
  plus (cap X d i ((a+5)%6)) (cap X d i ((a+1)%6))

/-- Six choices of the active line of support. -/
structure Face where
  i : Nat
  tags : List Choice
  deriving Repr

def tag (t : Face) (a : Int) := t.tags[a.toNat]?.getD (false,[])
def testFace (X : Table) (d : MapData) (L : List Form) (k : Nat) (t : Face) :=
  decide (t.i<k) && axes.all fun a =>
    verifyChoice L (cap X d t.i a) (neighbor X d t.i a) (tag t a)
def active (X : Table) (d : MapData) (t : Face) (a : Int) :=
  if (tag t a).1 then neighbor X d t.i a else cap X d t.i a

theorem capValue (cfg : Context s r k P d) (i : Nat) (a : Int) :
    eval s (free s P d) (cap (P.map Prod.fst) d i a)=bound s P i a := by
  rw [cap,exactForm cfg.good.1 cfg.coordsOk,valUpper]

theorem activeValue (cfg : Context s r k P d) {L : List Form}
    (h : HoldsAll s (free s P d) L) {t : Face}
    (u : testFace (P.map Prod.fst) d L k t=true) (a : Int) (ea : a∈axes) :
    eval s (free s P d) (active (P.map Prod.fst) d t a)=clipped (bound s P t.i) a := by
  have e := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp u).2 a ea
  unfold active
  rw [lesser h e,neighbor,valPlus,capValue cfg,capValue cfg,capValue cfg]
  rfl

def valueArea (b : Int → Int) :=
  2*(b 4+b 1)*(b 0+b 3) - (b 1+b 3-b 2)^2 - (b 4+b 0-b 5)^2

theorem tightArea (B : Int → Int) :
    (Poly.tight (unpackBox B)).area=valueArea (clipped B) := by
  simp only [Poly.Box.area,Poly.tight,unpackBox,valueArea,clipped]
  have t (x y z : Int) : max (-x) (-y-z) = -min x (y+z) := by omega
  have w (x y z : Int) : max (-x) (-y + -z) = -min x (y+z) := by omega
  simp only [t,w,Int.sub_neg]
  simp only [show ((4+5)%6:Int)=3 by decide]
  grind

theorem exactArea (cfg : Context s r k P d) {t : Face} {L : List Form}
    (u : testFace (P.map Prod.fst) d L k t=true) :
    (k:Int)*valueArea (clipped (bound s P t.i))=6*s^2 := by
  have m : decode s P t.i ∈ rebuild s k P :=
    List.mem_map.mpr ⟨_,List.mem_range.mpr (of_decide_eq_true ((Bool.and_eq_true _ _).mp u).1),rfl⟩
  have y := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp cfg.areas).1 _ m
  rw [←tightArea]
  exact (of_decide_eq_true y).2

#print axioms activeValue
#print axioms exactArea
end Chart99
