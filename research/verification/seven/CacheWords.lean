import ChainHorner
open Sparse97 Pack104
namespace L105
noncomputable section
set_option maxHeartbeats 5000000
abbrev W := Nat × Nat × Nat
abbrev K := List W
def emptyW : W := (0,0,0)
def blendW (m : Nat) (b : Bool) (p q : W) : W :=
  if b then
    (Nat.add (Nat.mul m p.2.1) q.1,Nat.add (Nat.mul m p.1) q.2.1,Nat.add (Nat.mul m p.2.2) q.2.2)
  else
    (Nat.add (Nat.mul m p.1) q.1,Nat.add (Nat.mul m p.2.1) q.2.1,Nat.add (Nat.mul m p.2.2) q.2.2)
def pos (a : Int) (p q : W) := blendW a.natAbs (decide (a<0)) p q
def done (d : Layout) (p : W) := Nat.beq p.1 p.2.1 && Nat.blt p.2.2 d.base
def turn (i : Nat) (f : Nat → W) : W := Nat.casesOn i (f 0) (fun j => f j.succ)
def atI (d : Layout) (i : Nat) : W := (Nat.shiftLeft 1 (Nat.mul d.bits i),0,1)
def bad (d : Layout) : W := (0,0,d.base)
def slot (d : Layout) (v i : Nat) : W :=
  if nameAt d (i+1) == shift [v] (nameAt d i) then atI d i else bad d
def spot (d : Layout) (m : Mono) : W :=
  if nameAt d (place d m) == m then atI d (place d m) else bad d
def paint (d : Layout) (m : Mono) (i : Nat) : W := spot d (shift m (nameAt d i))
def readK (C : K) (i : Nat) := List.rec (motive:=fun _ => Nat → W)
  (fun _ => emptyW) (fun a _ r n => Nat.casesOn n a r) C i
def line (f : Nat → W) (s n w : Nat) := Nat.rec (motive:=fun _ => Nat → W)
  (fun _ => emptyW) (fun _ r z => if Nat.beq z 0 then emptyW else
    blendW (Nat.mod (Nat.shiftRight z 11) (Nat.shiftLeft 1 s)) (z.testBit 10)
     (turn (Nat.mod z 1024) f) (r (Nat.shiftRight z (Nat.add s 11)))) n w
def useRow (f : Nat → W) (s : Slice) := line f s.1 1024 s.2
def mono (d : Layout) (m : Mono) (p : Pol) := List.rec (motive:=fun _ => W) emptyW
  (fun a _ q => pos a.2 (spot d (shift m a.1)) q) p
def beginW (d : Layout) (P : Rows) : List (Nat × Fan) → K
 | [] => []
 | (j,f)::t => (f.map fun i => mono d (decode 10 i) (fetch P j)) ++ beginW d P t
def entry (d : Layout) (s : Slice) (i : Nat) :=
  useRow (paint d (decode 10 i)) s
def validW (d : Layout) (C : K) (r : Rule) :=
  r.factor != 0 &&
  done d (pos (-r.factor) (entry d r.target 0) (useRow (readK C) r.sources))
def buildW (d : Layout) : List Rule → K → Option K
 | [],C => some C
 | r::rs,C =>
   if validW d C r then
     buildW d rs (r.shifts.map (entry d r.target) ++ C)
   else none
abbrev Q := W × Int
def outputW (d : Layout) (v : Nat) (a : Move) : Q :=
 (useRow (slot d v) a.numerator,a.denominator)
def up (d : Layout) (w : W) : W :=
  (Nat.shiftLeft w.1 d.bits,Nat.shiftLeft w.2.1 d.bits,w.2.2)
def transitionW (d : Layout) (C : K) (v : Nat) (c : Int) (q : Q) (a : Move) :=
  a.denominator != 0 && a.factor != 0 &&
  a.factor*a.denominator == a.multiplier*q.2 &&
  done d (pos (-a.factor) (outputW d v a).1
    (pos a.multiplier (pos (c*q.2) (spot d []) (up d q.1)) (useRow (readK C) a.sources)))
def evaluateW (d : Layout) (C : K) (v : Nat) : List Int → List Move → Option Q
 | [],[] => some (emptyW,1)
 | c::cs,a::l =>
   match evaluateW d C v cs l with
   | none => none
   | some q => if transitionW d C v c q a then some (outputW d v a) else none
 | _,_ => none
def check (e : Entry) (a : Plan) : Bool :=
 e.strict.isEmpty && e.factors.all (Prime98.safe e.proof.positive) &&
 match buildW a.layout a.rules (beginW a.layout e.P a.initial) with
 | none => false
 | some C =>
   (evaluateW a.layout C e.projection (Prime98.polynomial e.factors) a.stages).any
     (fun w => done a.layout w.1)
end
end L105
