import SparseArea
namespace Sparse97
set_option maxHeartbeats 1800000

/-- Numerator polynomial and scale. A zero scale encodes a relation
rather than a value. -/
abbrev Frac := Pol × Int
def Represents (x : Point) (a : Frac) (z : Rat) :=
  val x a.1=(a.2:Rat)*z ∧ (a.2=0 → z=0)

def content (d : Int) : Pol → Int
 | [] => d.natAbs
 | (_,c)::q =>
   let g := (Int.gcd d c : Int)
   if g=1 then 1 else content g q

def divide (b : Int) (f : Pol) := f.map fun t => (t.1,t.2/b)
def trim (a : Frac) : Frac :=
 let b := content a.2 a.1
 if b>1 then (divide b a.1,a.2/b) else a

variable {x : Point} {b c d : Int} {q : Pol} {a : Frac} {z : Rat}

theorem divides (d : Int) (p : Pol) :
    content d p ∣ d ∧ ∀t∈p, content d p ∣ t.2 := by
  induction p generalizing d with
  | nil => simp [content,Int.natAbs_dvd]
  | cons t p ih =>
    rcases t with ⟨u,c⟩
    rw [content]
    split
    · simp
    have e := ih (Int.gcd d c)
    exact ⟨Int.dvd_trans e.1 (Int.gcd_dvd_left _ _),
      List.forall_mem_cons.mpr ⟨Int.dvd_trans e.1 (Int.gcd_dvd_right _ _),e.2⟩⟩

theorem castDivide (h : b ∣ c) : ((c/b:Int):Rat)*b=c := by
  rw [←Rat.intCast_mul,Int.ediv_mul_cancel h]

theorem valDivide (x : Point) (h : ∀t∈q,b ∣ t.2) :
    val x (divide b q)*b=val x q := by
  unfold divide
  induction q with
  | nil => simp [val]
  | cons t q ih =>
    rcases t with ⟨u,c⟩
    obtain ⟨k,r⟩ := List.forall_mem_cons.mp h
    have l := castDivide (show b∣c from k)
    specialize ih r
    simp only [List.map_cons,val];grind

theorem nonzero (h : b≠0) : (b:Rat)≠0 := by
  intro v;exact h (Rat.intCast_inj.mp (by simpa only [Rat.intCast_zero] using v))

theorem trimOk (h : Represents x a z) : Represents x (trim a) z := by
  unfold trim
  dsimp only
  split
  · rename_i b
    obtain ⟨u,v⟩ := divides a.2 a.1
    have l := valDivide x v
    have r := castDivide u
    have w := nonzero (show content a.2 a.1 ≠ 0 by omega)
    refine ⟨?_,?_⟩
    · have := h.1
      dsimp only;grind
    intro a0;dsimp only at a0
    apply h.2
    rw [←Int.ediv_mul_cancel u,a0,Int.zero_mul]
  exact h

/-- Subtract any monomial multiple of a verified relation. Only the
scalar on the original polynomial must be nonzero. -/
def update (a : Frac) (b c : Int) (m : Mono) (f : Pol) : Frac :=
 if b=0 then a else
 (add (scale b [] a.1) (scale c m f),b*a.2)

theorem updateOk (h : Represents x a z) (m : Mono) (f : Pol)
    (hf : val x f=0) (b c : Int) : Represents x (update a b c m f) z := by
  unfold update;split
  · exact h
  refine ⟨?_,?_⟩
  · simp only [addValue,scaleValue,mon,hf,Rat.intCast_mul,h.1];grind
  intro y;dsimp only at y
  apply h.2
  exact (Int.mul_eq_zero.mp y).resolve_left (by assumption)

theorem representsZero (h : Represents x a z) (e : a.1=[]) : z=0 := by
  by_cases v : a.2=0
  · exact h.2 v
  have j := h.1
  rw [e,val] at j
  have := nonzero v
  grind

#print axioms trimOk
#print axioms updateOk
end Sparse97
