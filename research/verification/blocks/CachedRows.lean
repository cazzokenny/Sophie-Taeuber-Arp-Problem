import ColumnWord
open Sparse97
namespace Pack104
set_option maxHeartbeats 1600000

/- A slice carries its own stride. The low ten bits are an index.
The next bit is the sign, then the magnitude. Decoding is total even
for a malformed proposal. Truncation merely chooses another witness. -/
abbrev Slice := Nat × Nat
abbrev Cache := List Word
abbrev Fan := List Nat

def coeff (s w : Nat) : Int :=
 let n := ((w >>> 11) % (1 <<< s) : Nat)
 if w.testBit 10 then -(n:Int) else n

def terms (d : Layout) (s : Nat) : Nat → Nat → Pol
 | 0,_ => []
 | n+1,w => if w=0 then [] else
    (nameAt d (w%1024),coeff s w)::terms d s n (w >>> (s+11))

def expand (d : Layout) (u : Slice) := terms d u.1 1024 u.2

def install (d : Layout) (p : Pol) (f : Fan) (C : Cache) : Cache :=
  (f.map fun i => image d (decode 10 i) p) ++ C

def beginRows (d : Layout) (P : Rows) : List (Nat × Fan) → Cache
 | [] => []
 | (j,f)::t => install d (fetch P j) f (beginRows d P t)

def pick (C : Cache) (i : Nat) := C[i]?.getD nothing

def mix (C : Cache) (s : Nat) : Nat → Nat → Word
 | 0,_ => nothing
 | n+1,w => if w=0 then nothing else
    blend (coeff s w) (pick C (w%1024)) (mix C s n (w >>> (s+11)))

def sumRows (C : Cache) (u : Slice) := mix C u.1 1024 u.2

def Sound (d : Layout) (x : Point) (C : Cache) := ∀w∈C,Fits d x w 0

variable {d : Layout} {x : Point} {P : Rows} {C : Cache} {p : Pol}

theorem installOk (g : Sound d x C) (h : val x p=0) (f : Fan) :
    Sound d x (install d p f C) := by
  unfold Sound install
  rw [List.forall_mem_append]
  refine ⟨?_,g⟩
  intro w r
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp r
  simpa [h] using imageFits d x (decode 10 i) p

theorem beginOk (h : zeroAt x P) (d : Layout) (t : List (Nat × Fan)) :
    Sound d x (beginRows d P t) := by
  induction t with
  | nil => simp [Sound,beginRows]
  | cons r t ih =>
    rcases r with ⟨j,f⟩
    exact installOk ih (fetchZero h j) f

theorem pickOk (h : Sound d x C) (i : Nat) : Fits d x (pick C i) 0 := by
  unfold pick
  cases z : C[i]? with
  | none => exact nothingFits
  | some w => exact h w (List.mem_of_getElem? z)

theorem mixOk (h : Sound d x C) (s n w : Nat) : Fits d x (mix C s n w) 0 := by
  induction n generalizing w with
  | zero => exact nothingFits
  | succ n ih =>
    rw [mix];split
    · exact nothingFits
    simpa [Rat.add_zero] using blendFits (pickOk h (w%1024)) (ih (w >>> (s+11))) (coeff s w)

theorem sumOk (h : Sound d x C) (u : Slice) : Fits d x (sumRows C u) 0 := mixOk h _ _ _

structure Rule where
  target : Slice
  factor : Int
  sources : Slice
  shifts : Fan

def valid (d : Layout) (C : Cache) (r : Rule) :=
  r.factor != 0 &&
  exactZero d (blend (-r.factor) (image d [] (expand d r.target)) (sumRows C r.sources))

def buildRows (d : Layout) : List Rule → Cache → Option Cache
 | [],C => some C
 | r::rs,C =>
   if valid d C r then
     buildRows d rs (install d (expand d r.target) r.shifts C)
   else none

theorem derived (h : Sound d x C) {r : Rule} (a : valid d C r=true) :
    val x (expand d r.target)=0 := by
  simp only [valid,Bool.and_eq_true,bne_iff_ne] at a
  have v := exactValue (blendFits (rowFits d x (expand d r.target)) (sumOk h r.sources)
    (-r.factor)) a.2
  have t := nonzero a.1
  rw [Rat.intCast_neg] at v
  grind

theorem buildOk (h : Sound d x C) {rs : List Rule} {T : Cache}
    (j : buildRows d rs C=some T) : Sound d x T := by
  induction rs generalizing C with
  | nil => rw [buildRows] at j;cases j;exact h
  | cons r rs ih =>
    rw [buildRows] at j
    split at j
    · exact ih (installOk h (derived h (by assumption)) r.shifts) j
    contradiction

#print axioms buildOk
end Pack104
