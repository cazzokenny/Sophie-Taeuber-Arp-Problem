import OffsetSign
open Linear78 Search74 System75 Rebuild77
namespace Lock100
open Chart99
set_option maxHeartbeats 2500000
variable {s D : Int} {r k : Nat} {P : Positions} {d : MapData}

/-- To certify a weak sign, the opposite hypothesis has integer slack
one. This includes supporting planes attained with equality. -/
def lower (X : Table) (r k : Nat) (d : MapData) (t : Form) (b : Bound) :=
 match Linear78.combine r k X (sites X) b.p with
 | none => false
 | some a => bad 0 ⟨sub (pull (matrix d) a.f) (times b.w t),a.slack+b.w⟩

theorem lowerOk (cfg : Context s r k P d) {b : Bound} {f : Form}
    (h : lower (P.map Prod.fst) r k d f b=true) :
    0≤eval s (free s P d) f := by
  unfold lower at h
  split at h
  · contradiction
  rename_i l e
  have u := safeSum cfg.positive cfg.good e
  have i := freeInside cfg.positive cfg.good.1 d
  apply Classical.byContradiction
  intro w
  apply impossible ⟨cfg.positive,Or.inl rfl⟩ i _ h
  have z := Int.mul_le_mul_of_nonneg_left
      (show eval s (free s P d) f≤ -1 by omega) (Int.natCast_nonneg b.w)
  unfold Holds at *
  simp only [valSub,valTimes,exactForm cfg.good.1 cfg.coordsOk]
  grind

structure Lock where
  n : Int
  lo : Bound
  hi : Bound
  deriving Repr
def locked (X : Table) (r k : Nat) (d : MapData) (D : Int) (j : Nat) (a : Lock) :=
  let h := sub (coord j D) (fixed a.n)
  lower X r k d h a.lo && lower X r k d (times (-1) h) a.hi

def pins (X : Table) (r k : Nat) (d : MapData) (D : Int) (l : List Lock) :=
  decide (0<D ∧ l.length=d.refs.length) &&
  l.zipIdx.all (fun t => locked X r k d D t.2 t.1)

def guess (l : List Lock) (i : Nat) := ((l[i]?).map Lock.n).getD 0

theorem coordinate (cfg : Context s r k P d) {l : List Lock}
    (h : pins (P.map Prod.fst) r k d D l=true) (i : Nat) :
    D*free s P d i=s*guess l i := by
  simp only [pins,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  unfold guess
  cases e : l[i]? with
  | none =>
    have a : l.length≤i := List.getElem?_eq_none_iff.mp e
    have b : (inputs d).length≤i := by simpa [inputs,←h.1.2] using a
    simp [free,env,List.getElem?_eq_none b]
  | some t =>
    have u := h.2 (t,i) (List.mk_mem_zipIdx_iff_getElem?.mpr e)
    simp only [locked,Bool.and_eq_true] at u
    have b := lowerOk cfg u.1
    have c := lowerOk cfg u.2
    simp only [valTimes,valSub,valFixed,valCoord] at b c
    simp only [Option.map,Option.getD]
    rw [Int.mul_comm s]
    omega

theorem homogeneous {x y : Nat → Int} (h : ∀j,D*x j=s*y j) (a : Vec) :
    D*value x a=s*value y a := by
  induction a generalizing x y with
  | nil => simp [value]
  | cons c l ih =>
    have u := ih (x:=fun i => x (i+1)) (y:=fun i => y (i+1)) (fun i => h (i+1))
    have v := h 0
    rw [value,value];grind

theorem each (cfg : Context s r k P d) {l : List Lock}
    (h : pins (P.map Prod.fst) r k d D l=true) (p : Form) :
    D*eval s (free s P d) p=s*eval D (guess l) p := by
  have := homogeneous (coordinate cfg h) p.a
  simp only [eval];grind

#print axioms each
end Lock100
