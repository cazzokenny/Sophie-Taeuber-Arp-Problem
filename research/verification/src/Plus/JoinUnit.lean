import Plus.JoinCoords
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
namespace Join20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}


def frac (w x : Int) : Rat := (x:Rat)/(w:Rat)
def index (w : Int) (u : Rat) := (u*w).floor
def tileRect (s k t : Int) (q : Box) : Rect.Box :=
  ⟨frac (s-k) (left s k t q),frac (s-k) (left s k t q+breadth q),
   frac s (base s q),frac s (base s q+(q.d-q.c))⟩

theorem fracMul (a : 0<w) (x : Int) : frac w x*w=(x:Rat) :=
  Rat.div_mul_cancel (by have := Rat.intCast_pos.mpr a;grind)

theorem fracLe (a : 0<w) (x : Int) (u : Rat) : frac w x≤u ↔ x≤index w u := by
  have i := Rat.intCast_pos.mpr a
  have v := fracMul a x
  have h := Rat.lt_floor_add_one (u*w)
  have l := Rat.floor_le (u*w)
  unfold index
  constructor
  · intro f
    have m := Rat.mul_le_mul_of_nonneg_right f (show 0≤(w:Rat) by grind)
    have e : x<(u*w).floor+1 := Rat.intCast_lt_intCast.mp (by grind)
    omega
  intro f
  have := Rat.intCast_le_intCast.mpr f
  exact Rat.le_of_mul_le_mul_right (by rw [v];grind) i

theorem inSpan (a : 0<w) (x z : Int) (u : Rat) :
    frac w x≤u ∧ u<frac w z ↔ x≤index w u ∧ index w u<z := by
  have := fracLe a x u;have := fracLe a z u;grind

theorem inUnit (a : 0<w) (u : Rat) : 0≤u ∧ u<1 ↔ 0≤index w u ∧ index w u<w := by
  have v : frac w 0=0 := by simp [frac,Rat.div_def]
  have h : frac w w=1 := by
    apply Two20.mulCancel (show (w:Rat)≠0 by have := Rat.intCast_pos.mpr a;grind)
    rw [fracMul a,Rat.one_mul]
  rw [←inSpan a,v,h]

theorem validSpan (a : 0<w) (h : 0≤x) (i : x<z) (j : z≤w) :
    0≤frac w x ∧ frac w x<frac w z ∧ frac w z≤1 := by
  have v := Rat.intCast_pos.mpr a
  have l := fracMul a x;have r := fracMul a z
  have := Rat.intCast_nonneg.mpr h
  have := Rat.intCast_lt_intCast.mpr i
  have := Rat.intCast_le_intCast.mpr j
  exact ⟨Rat.le_of_mul_le_mul_right (by grind) v,
    Rat.lt_of_mul_lt_mul_right (by grind) (by grind : 0≤(w:Rat)),
    Rat.le_of_mul_le_mul_right (by grind) v⟩

variable (J : Assembly p N s k t ps)
include J

theorem rectOK (m : q∈ps) (v : moves q) : (tileRect s k t q).ok := by
  obtain ⟨i,j,o,x,z,y⟩ := fitsFrame J m v
  obtain ⟨h,u,l⟩ := validSpan (wide J) i j o
  exact ⟨h,u,l,validSpan J.grid.side x z y⟩

omit J in
theorem subMul (a b c : Rat) : (a-b)*c=a*c-b*c := by grind

theorem rectWidth (q : Box) : (tileRect s k t q).w*((s-k:Int):Rat)=(breadth q:Rat) := by
  simp only [Rect.Box.w,tileRect,subMul,fracMul (wide J),Rat.intCast_add];grind

theorem rectHeight (q : Box) : (tileRect s k t q).h*s=((q.d-q.c:Int):Rat) := by
  simp only [Rect.Box.h,tileRect,subMul,fracMul J.grid.side,Rat.intCast_add];grind

theorem rectArea (m : q∈ps) (v : moves q) :
    (N:Rat)*(tileRect s k t q).w*(tileRect s k t q).h=1 := by
  have a := Rat.intCast_pos.mpr (wide J)
  have b := Rat.intCast_pos.mpr J.grid.side
  have c := Rat.intCast_inj.mpr (normalizedArea J m v)
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,
    ←rectWidth J,←rectHeight J] at c
  apply Two20.mulCancel (show ((s-k:Int):Rat)*(s:Rat)≠0 by have := Rat.mul_pos a b;grind)
  grind
end Join20
