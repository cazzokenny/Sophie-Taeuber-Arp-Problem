import PointCodes
open Linear78 Search74 System75 Rebuild77
namespace Chart99
open Sparse97 hiding scale times
set_option maxHeartbeats 3700000
variable {s : Int} {r k : Nat} {P : Positions} {d : MapData}
variable {I : List Nat} {L : List Form} {t : Face}

def product (I : List Nat) (a b : Form) :=
  Sparse97.times (encode I a) (encode I b)

def geometry (I : List Nat) (k : Nat) (b : Int → Form) :=
 let u := plus (b 4) (b 1)
 let v := plus (b 0) (b 3)
 let h := sub (plus (b 1) (b 3)) (b 2)
 let j := sub (plus (b 4) (b 0)) (b 5)
 add (Sparse97.scale (2*k) [] (product I u v))
    (add (Sparse97.scale (-(k:Int)) [] (product I h h))
       (add (Sparse97.scale (-(k:Int)) [] (product I j j)) (const (-6))))

theorem evalProduct (z : 0<s) (p : permutation I=true) (v : Nat → Int) (a b : Form) :
    val (point s v I) (product I a b)*(s:Rat)^2=((eval s v a*eval s v b:Int):Rat) := by
  rw [product,timesValue,Rat.intCast_mul,←encodeValue z p,←encodeValue z p]
  grind

theorem geometryValue (z : 0<s) (p : permutation I=true) (v : Nat → Int) (b : Int → Form) :
    val (point s v I) (geometry I k b)*(s:Rat)^2 =
    (((k:Int)*valueArea (fun i => eval s v (b i))-6*s^2:Int):Rat) := by
  simp only [geometry,addValue,scaleValue,mon,constValue,Rat.add_mul,
    Rat.mul_assoc,evalProduct z p,valueArea,valPlus,valSub,
    Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_neg]
  grind

def equation (X : Table) (d : MapData) (I : List Nat) (k : Nat) (t : Face) :=
  geometry I k (active X d t)

theorem vanishes (cfg : Context s r k P d) (p : permutation I=true)
    (h : HoldsAll s (free s P d) L)
    (u : testFace (P.map Prod.fst) d L k t=true) :
    val (point s (free s P d) I) (equation (P.map Prod.fst) d I k t)=0 := by
  have g := geometryValue (k:=k) cfg.positive p (free s P d) (active (P.map Prod.fst) d t)
  have a := exactArea cfg u
  have e := activeValue cfg h u
  unfold valueArea at g a
  dsimp only at g
  rw [e 4 (by decide),e 1 (by decide),e 0 (by decide),e 3 (by decide),
    e 2 (by decide),e 5 (by decide),a,Int.sub_self,Rat.intCast_zero] at g
  have z := nonzero (Int.ne_of_gt cfg.positive)
  unfold equation
  grind

#print axioms geometryValue
#print axioms vanishes
end Chart99
