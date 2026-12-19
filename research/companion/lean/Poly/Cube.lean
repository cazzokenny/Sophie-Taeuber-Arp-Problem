import Std
namespace Cube
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
-- Fix the first colour to zero by a cyclic permutation.
def uniform (a b c d : Nat) : Bool := a==b && b==c && c==d
def code (i : Nat) : Nat :=
 let a := 0
 let b := i%3
 let c := i/3%3
 let d := i/9%3
 let e := i/27%3
 let f := i/81%3
 let g := i/243%3
 let h := i/729%3
 if a==f || a==g || a==h || b==e || b==g || b==h ||
    c==e || c==f || c==h || d==e || d==f || d==g then 0
 else
   let w := fun j k l m : Nat => if j==k && l==m then 0 else 1
   let n := w a b g h + w a c f h + w a d f g +
            w b c e h + w b d e g + w c d e f
   if uniform a b c d || uniform e f g h then 1+n else 10+n
def valid (start : Nat) :=
 ((List.range 81).map fun i => code (start+i)).filter (· != 0)
theorem class0 : valid 0 = [] := by decide +kernel
#print axioms class0
theorem class1 : valid 81 = [] := by decide +kernel
#print axioms class1
theorem class2 : valid 162 = [] := by decide +kernel
#print axioms class2
theorem class3 : valid 243 = [] := by decide +kernel
#print axioms class3
theorem class4 : valid 324 = [] := by decide +kernel
#print axioms class4
theorem class5 : valid 405 = [] := by decide +kernel
#print axioms class5
theorem class6 : valid 486 = [] := by decide +kernel
#print axioms class6
theorem class7 : valid 567 = [] := by decide +kernel
#print axioms class7
theorem class8 : valid 648 = [] := by decide +kernel
#print axioms class8
theorem class9 : valid 729 = [] := by decide +kernel
#print axioms class9
theorem class10 : valid 810 = [] := by decide +kernel
#print axioms class10
theorem class11 : valid 891 = [] := by decide +kernel
#print axioms class11
theorem class12 : valid 972 = [] := by decide +kernel
#print axioms class12
theorem class13 : valid 1053 = [16, 1, 4, 4, 5, 4, 5, 5, 4, 4] := by decide +kernel
#print axioms class13
theorem class14 : valid 1134 = [4, 16, 5] := by decide +kernel
#print axioms class14
theorem class15 : valid 1215 = [] := by decide +kernel
#print axioms class15
theorem class16 : valid 1296 = [4, 16, 5] := by decide +kernel
#print axioms class16
theorem class17 : valid 1377 = [5, 4, 16] := by decide +kernel
#print axioms class17
theorem class18 : valid 1458 = [] := by decide +kernel
#print axioms class18
theorem class19 : valid 1539 = [] := by decide +kernel
#print axioms class19
theorem class20 : valid 1620 = [] := by decide +kernel
#print axioms class20
theorem class21 : valid 1701 = [] := by decide +kernel
#print axioms class21
theorem class22 : valid 1782 = [4, 16, 5] := by decide +kernel
#print axioms class22
theorem class23 : valid 1863 = [5, 4, 16] := by decide +kernel
#print axioms class23
theorem class24 : valid 1944 = [] := by decide +kernel
#print axioms class24
theorem class25 : valid 2025 = [5, 4, 16] := by decide +kernel
#print axioms class25
theorem class26 : valid 2106 = [16, 4, 1, 4, 4, 5, 4, 5, 5, 4] := by decide +kernel
#print axioms class26

def tally (l : List Nat) (v : Nat) := 3 * (l.filter (· == v)).length
def distribution := let l := (List.range 27).flatMap (fun j => valid (81*j))
                    ([1,4,5,16].map (tally l),3*l.length)
theorem totals : distribution=([6,48,36,24],114) := by
  unfold distribution
  change ([1,4,5,16].map (tally _) , 3 * _ ) = _
  decide +kernel
#print axioms totals
-- The number of solutions over each indicated residue field, including infinity.
def count (a b p : Nat) :=
 let sq := (List.range p).map (fun y => y*y%p)
 1+((List.range p).map (fun x =>
   (sq.filter (· == (x*(x*x+a*x+b))%p)).length)).sum
def good (a b : Int) (p : Nat) : Bool :=
 let m := Int.ofNat p
 decide (p>3) && (List.range p).all (fun i => i<2 || p%i != 0) &&
 (b*(a*a-4*b))%m != 0
def test (a b : Int) (data : List (Nat × Nat)) (bound : Nat) : Bool :=
 data.all (fun (p,c) =>
    good a b p && count (a%p).toNat (b%p).toNat p == c) &&
 (data.map Prod.snd).foldl Nat.gcd 0 == bound
theorem model1 : test (-18) (80) [(7, 4)] 4 = true := by decide +kernel
#print axioms model1
theorem model2 : test (-36) (180) [(7, 4)] 4 = true := by decide +kernel
#print axioms model2
theorem model3 : test (-2) (-9) [(7, 6), (11, 10)] 2 = true := by decide +kernel
#print axioms model3
theorem model4 : test (7) (1) [(7, 8)] 8 = true := by decide +kernel
#print axioms model4
theorem model5 : test (18) (36) [(7, 4)] 4 = true := by decide +kernel
#print axioms model5
theorem model6 : test (-12) (-4) [(7, 6), (19, 22)] 2 = true := by decide +kernel
#print axioms model6
theorem model7 : test (18) (-9) [(7, 6), (13, 16)] 2 = true := by decide +kernel
#print axioms model7
theorem model8 : test (21) (9) [(7, 8), (17, 12)] 4 = true := by decide +kernel
#print axioms model8
theorem model9 : test (-18) (-9) [(7, 10), (11, 18)] 2 = true := by decide +kernel
#print axioms model9
theorem model10 : test (-36) (-36) [(7, 10), (11, 6)] 2 = true := by decide +kernel
#print axioms model10
theorem model11 : test (-26) (160) [(7, 12), (13, 8)] 4 = true := by decide +kernel
#print axioms model11
theorem model12 : test (-10) (20) [(7, 10), (11, 8)] 2 = true := by decide +kernel
#print axioms model12
theorem model13 : test (-78) (1440) [(7, 4)] 4 = true := by decide +kernel
#print axioms model13
theorem model14 : test (-31) (240) [(7, 8)] 8 = true := by decide +kernel
#print axioms model14
theorem model15 : test (-18) (45) [(7, 4)] 4 = true := by decide +kernel
#print axioms model15
theorem model16 : test (-6) (8) [(7, 8), (11, 12)] 4 = true := by decide +kernel
#print axioms model16
theorem model17 : test (-30) (216) [(7, 4)] 4 = true := by decide +kernel
#print axioms model17
theorem model18 : test (-9) (18) [(7, 8), (11, 12)] 4 = true := by decide +kernel
#print axioms model18
theorem model19 : test (-14) (48) [(7, 8), (13, 12)] 4 = true := by decide +kernel
#print axioms model19
theorem model20 : test (-7) (12) [(7, 8)] 8 = true := by decide +kernel
#print axioms model20
theorem model21 : test (-15) (54) [(7, 4)] 4 = true := by decide +kernel
#print axioms model21
theorem model22 : test (-5) (6) [(7, 12), (11, 8)] 4 = true := by decide +kernel
#print axioms model22
theorem model23 : test (-8) (12) [(7, 4)] 4 = true := by decide +kernel
#print axioms model23
theorem model24 : test (-4) (3) [(7, 4)] 4 = true := by decide +kernel
#print axioms model24
theorem model25 : test (15) (-45) [(7, 4), (13, 14)] 2 = true := by decide +kernel
#print axioms model25
theorem model26 : test (-5) (-5) [(7, 4), (13, 14)] 2 = true := by decide +kernel
#print axioms model26
theorem model27 : test (3) (-9) [(7, 10), (11, 12)] 2 = true := by decide +kernel
#print axioms model27
theorem model28 : test (0) (4) [(7, 8), (11, 12)] 4 = true := by decide +kernel
#print axioms model28
theorem model29 : test (-7) (6) [(7, 8), (11, 12)] 4 = true := by decide +kernel
#print axioms model29
theorem model30 : test (-15) (-45) [(7, 12), (13, 14)] 2 = true := by decide +kernel
#print axioms model30
theorem model31 : test (1) (-1) [(7, 6)] 6 = true := by decide +kernel
#print axioms model31
end Cube
