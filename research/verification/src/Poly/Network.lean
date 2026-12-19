import Std
namespace Exact16
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
def bit (b : Bool) : Int := if b then 1 else 0
def common : Int := 13860
theorem scale :
    (0 - (28 : Int)) * (-495) = common ∧
    (0 - (99 : Int)) * (-140) = common ∧
    (0 - (132 : Int)) * (-105) = common ∧
    (0 - (63 : Int)) * (-220) = common ∧
    (231 - (203 : Int)) * (495) = common ∧
    (231 - (99 : Int)) * (105) = common ∧
    (231 - (132 : Int)) * (140) = common ∧
    (231 - (168 : Int)) * (220) = common ∧
    (28 - (0 : Int)) * (495) = common ∧
    (28 - (63 : Int)) * (-396) = common ∧
    (28 - (168 : Int)) * (-99) = common ∧
    (203 - (231 : Int)) * (-495) = common ∧
    (203 - (63 : Int)) * (99) = common ∧
    (203 - (168 : Int)) * (396) = common ∧
    (99 - (0 : Int)) * (140) = common ∧
    (99 - (231 : Int)) * (-105) = common ∧
    (99 - (132 : Int)) * (-420) = common ∧
    (99 - (63 : Int)) * (385) = common ∧
    (132 - (0 : Int)) * (105) = common ∧
    (132 - (231 : Int)) * (-140) = common ∧
    (132 - (99 : Int)) * (420) = common ∧
    (132 - (168 : Int)) * (-385) = common ∧
    (63 - (0 : Int)) * (220) = common ∧
    (63 - (28 : Int)) * (396) = common ∧
    (63 - (203 : Int)) * (-99) = common ∧
    (63 - (99 : Int)) * (-385) = common ∧
    (63 - (168 : Int)) * (-132) = common ∧
    (168 - (231 : Int)) * (-220) = common ∧
    (168 - (28 : Int)) * (99) = common ∧
    (168 - (203 : Int)) * (-396) = common ∧
    (168 - (132 : Int)) * (385) = common ∧
    (168 - (63 : Int)) * (132) = common := by decide +kernel
def f0 (b0 b1 b2 b3 : Bool) : Int := (-495)*bit b0 + (-140)*bit b1 + (-105)*bit b2 + (-220)*bit b3
theorem law0 : ∀ b0 b1 b2 b3 : Bool, f0 b0 b1 b2 b3 = 0 → b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false := by decide +kernel
def f1 (b4 b5 b6 b7 : Bool) : Int := (495)*bit b4 + (105)*bit b5 + (140)*bit b6 + (220)*bit b7
theorem law1 : ∀ b4 b5 b6 b7 : Bool, f1 b4 b5 b6 b7 = 0 → b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false := by decide +kernel
def f2 (b0 b8 b9 : Bool) : Int := (495)*bit b0 + (-396)*bit b8 + (-99)*bit b9
theorem law2 : ∀ b0 b8 b9 : Bool, f2 b0 b8 b9 = 0 → b8 = b0 ∧ b9 = b0 := by decide +kernel
def f3 (b4 b10 b11 : Bool) : Int := (-495)*bit b4 + (99)*bit b10 + (396)*bit b11
theorem law3 : ∀ b4 b10 b11 : Bool, f3 b4 b10 b11 = 0 → b10 = b4 ∧ b11 = b4 := by decide +kernel
def f4 (b1 b5 b12 b13 : Bool) : Int := (140)*bit b1 + (-105)*bit b5 + (-420)*bit b12 + (385)*bit b13
theorem law4 : ∀ b1 b5 b12 b13 : Bool, f4 b1 b5 b12 b13 = 0 → b5 = b1 ∧ b12 = b1 ∧ b13 = b1 := by decide +kernel
def f5 (b2 b6 b12 b14 : Bool) : Int := (105)*bit b2 + (-140)*bit b6 + (420)*bit b12 + (-385)*bit b14
theorem law5 : ∀ b2 b6 b12 b14 : Bool, f5 b2 b6 b12 b14 = 0 → b6 = b2 ∧ b12 = b2 ∧ b14 = b2 := by decide +kernel
def f6 (b3 b8 b10 b13 b15 : Bool) : Int := (220)*bit b3 + (396)*bit b8 + (-99)*bit b10 + (-385)*bit b13 + (-132)*bit b15
theorem law6 : ∀ b3 b8 b10 b13 b15 : Bool, f6 b3 b8 b10 b13 b15 = 0 → b8 = b3 ∧ b10 = b3 ∧ b13 = b3 ∧ b15 = b3 := by decide +kernel
def f7 (b7 b9 b11 b14 b15 : Bool) : Int := (-220)*bit b7 + (99)*bit b9 + (-396)*bit b11 + (385)*bit b14 + (132)*bit b15
theorem law7 : ∀ b7 b9 b11 b14 b15 : Bool, f7 b7 b9 b11 b14 b15 = 0 → b9 = b7 ∧ b11 = b7 ∧ b14 = b7 ∧ b15 = b7 := by decide +kernel
theorem currents : f0 true true true true = -960 ∧
    f1 true true true true = 960 ∧
    f2 true true true = 0 ∧
    f3 true true true = 0 ∧
    f4 true true true true = 0 ∧
    f5 true true true true = 0 ∧
    f6 true true true true true = 0 ∧
    f7 true true true true true = 0 := by decide +kernel
#print axioms scale
#print axioms currents
theorem poles01 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = b0 ∧ b1 = b0 ∧ b2 = b0 ∧ b3 = b0 ∧ b4 = b0 ∧ b5 = b0 ∧ b6 = b0 ∧ b7 = b0 ∧ b8 = b0 ∧ b9 = b0 ∧ b10 = b0 ∧ b11 = b0 ∧ b12 = b0 ∧ b13 = b0 ∧ b14 = b0 ∧ b15 = b0 := by
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles01
theorem poles02 (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r1 := law1 b4 b5 b6 b7 h1
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles02
theorem poles03 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles03
theorem poles04 (b0 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles04
theorem poles05 (b0 b1 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles05
theorem poles06 (b0 b1 b2 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles06
theorem poles07 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  grind
#print axioms poles07
theorem poles12 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles12
theorem poles13 (b0 b1 b2 b3 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r2 := law2 b0 b8 b9 h2
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles13
theorem poles14 (b0 b1 b2 b3 b4 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles14
theorem poles15 (b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles15
theorem poles16 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles16
theorem poles17 (b0 b1 b2 b3 b4 b5 b6 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  grind
#print axioms poles17
theorem poles23 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles23
theorem poles24 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r3 := law3 b4 b10 b11 h3
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles24
theorem poles25 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles25
theorem poles26 (b0 b1 b2 b3 b4 b5 b6 b7 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles26
theorem poles27 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  grind
#print axioms poles27
theorem poles34 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles34
theorem poles35 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r4 := law4 b1 b5 b12 b13 h4
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles35
theorem poles36 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles36
theorem poles37 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  grind
#print axioms poles37
theorem poles45 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r6 := law6 b3 b8 b10 b13 b15 h6
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles45
theorem poles46 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r5 := law5 b2 b6 b12 b14 h5
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles46
theorem poles47 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r5 := law5 b2 b6 b12 b14 h5
  have r6 := law6 b3 b8 b10 b13 b15 h6
  grind
#print axioms poles47
theorem poles56 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h7 : f7 b7 b9 b11 b14 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r7 := law7 b7 b9 b11 b14 b15 h7
  grind
#print axioms poles56
theorem poles57 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b15 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h6 : f6 b3 b8 b10 b13 b15 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b15 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r6 := law6 b3 b8 b10 b13 b15 h6
  grind
#print axioms poles57
theorem poles67 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool)
    (h0 : f0 b0 b1 b2 b3 = 0)
    (h1 : f1 b4 b5 b6 b7 = 0)
    (h2 : f2 b0 b8 b9 = 0)
    (h3 : f3 b4 b10 b11 = 0)
    (h4 : f4 b1 b5 b12 b13 = 0)
    (h5 : f5 b2 b6 b12 b14 = 0) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = false ∧ b10 = false ∧ b11 = false ∧ b12 = false ∧ b13 = false ∧ b14 = false := by
  have r0 := law0 b0 b1 b2 b3 h0
  have r1 := law1 b4 b5 b6 b7 h1
  have r2 := law2 b0 b8 b9 h2
  have r3 := law3 b4 b10 b11 h3
  have r4 := law4 b1 b5 b12 b13 h4
  have r5 := law5 b2 b6 b12 b14 h5
  grind
#print axioms poles67
end Exact16
