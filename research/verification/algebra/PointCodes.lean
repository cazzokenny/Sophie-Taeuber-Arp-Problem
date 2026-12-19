import EnvelopeFields
import ReadSystem
open Linear78 Search74 System75 Rebuild77
namespace Chart99
set_option maxHeartbeats 1800000
open Sparse97 hiding scale times
variable {s : Int} {v : Nat → Int} {I : List Nat}

/-- Reindex the free coordinates using a permutation proposed with each
system. Outside the list the map is the identity. -/
def index (I : List Nat) (j : Nat) := I[j]?.getD j
def undo (I : List Nat) (j : Nat) := if j<I.length then I.idxOf j else j
def permutation (I : List Nat) := (List.range I.length).all
  fun j => undo I (index I j)==j

def point (s : Int) (v : Nat → Int) (I : List Nat) : Point :=
 fun j => (v (undo I j):Rat)/(s:Rat)

def encodeVec (I : List Nat) : Nat → Vec → Pol
 | _,[] => []
 | i,c::a => add (Sparse97.scale c [] (atom (index I i))) (encodeVec I (i+1) a)

def encode (I : List Nat) (f : Form) := add (const f.c) (encodeVec I 0 f.a)

theorem restore (p : permutation I=true) (j : Nat) :
    undo I (index I j)=j := by
  by_cases t : j<I.length
  · exact eq_of_beq (List.all_eq_true.mp p _ (List.mem_range.mpr t))
  simp [undo,index,t]

theorem pointAt (z : 0<s) (v : Nat → Int) (p : permutation I=true) (j : Nat) :
    point s v I (index I j)*(s:Rat)=v j := by
  unfold point;rw [restore p]
  exact Rat.div_mul_cancel (nonzero (by omega))

theorem encodeRest (z : 0<s) (p : permutation I=true)
    (v : Nat → Int) (i : Nat) (a : Vec) :
    val (point s v I) (encodeVec I i a)*(s:Rat)=(value (fun j => v (i+j)) a:Rat) := by
  induction a generalizing i with
  | nil => simp [encodeVec,value,val]
  | cons c a ih =>
    rw [encodeVec,addValue,Rat.add_mul,ih,scaleValue,atomValue,mon,
        Rat.mul_assoc,pointAt z v p,value,Rat.intCast_add,Rat.intCast_mul]
    have e : (fun j => v (i+1+j))=(fun j => v (i+(j+1))) := by
      funext j;rw [show i+1+j=i+(j+1) by omega]
    rw [e];simp

theorem encodeValue (z : 0<s) (p : permutation I=true) (v : Nat → Int) (f : Form) :
    val (point s v I) (encode I f)*(s:Rat)=(eval s v f:Rat) := by
  rw [encode,addValue,Rat.add_mul,constValue,encodeRest z p,eval,Rat.intCast_add,
    Rat.intCast_mul]
  simp

theorem positiveValue (z : 0<s) (p : permutation I=true) {f : Form} (b : 0<eval s v f) :
    0<val (point s v I) (encode I f) := by
  have h : 0<(s:Rat) := by simpa using Rat.intCast_lt_intCast.mpr z
  have q : 0<(eval s v f:Rat) := by simpa using Rat.intCast_lt_intCast.mpr b
  rw [←encodeValue z p] at q
  apply Classical.byContradiction; intro j
  have n : val (point s v I) (encode I f)≤0 := by grind
  have w := Rat.mul_le_mul_of_nonneg_right n (Rat.le_of_lt h)
  grind

#print axioms encodeValue
end Chart99
