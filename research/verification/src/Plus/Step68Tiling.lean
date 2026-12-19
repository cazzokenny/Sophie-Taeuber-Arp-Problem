import Plus.Step68Cells
namespace Grid68
open Mondrian Cut68
set_option maxHeartbeats 1000000
variable {D n : Nat} {l : List Rect} {x y : Point}

theorem locate (d : 0<D) (u : x.inSeg 0 D) :
    ∃ i : Nat, i<D ∧ x.inSeg i ((i+1:Nat):Rat) := by
  induction D with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k;exact ⟨0,by decide,u⟩
    rcases x.total k with a|a
    · exact ⟨k,by omega,a,u.2⟩
    obtain ⟨i,t,r⟩ := ih (by omega) ⟨u.1,a⟩
    exact ⟨i,by omega,r⟩

theorem contains {a b i : Nat} (u : x.inSeg i ((i+1:Nat):Rat)) (s : a≤i) (t : i<b) :
    x.inSeg a b := ⟨x.down _ _ (Rat.natCast_le_natCast.mpr s) u.1,
      x.up _ _ (Rat.natCast_le_natCast.mpr t) u.2⟩

def box (b : Rect) (x y : Point) := x.inSeg b.x b.u ∧ y.inSeg b.y b.v
def openBox (b : Rect) (x y : Point) := x.inside b.x b.u ∧ y.inside b.y b.v
def covers (D : Nat) (l : List Rect) := ∀ x y : Point, x.inSeg 0 D → y.inSeg 0 D →
    ∃ a∈l, box a x y

theorem gridCover (d : 0<D) (k : 0<n) (e : l.length=n) (v : ∀ a∈l, valid D n a=true)
    (h : separated l=true) : covers D l := by
  intro x y rx ry
  obtain ⟨i,s,p⟩ := locate d rx;obtain ⟨j,t,q⟩ := locate d ry
  have c := allCells k e v h s t
  have b : ∃ a∈l, inside a i j := by
    apply Classical.byContradiction;intro m
    have z := emptyCell (l:=l) (i:=i) (j:=j) (fun a f g => m ⟨a,f,g⟩)
    omega
  obtain ⟨a,m,ax,au,ay,av⟩ := b
  exact ⟨a,m,contains p ax au,contains q ay av⟩

theorem disjoint (h : separated l=true) :
    l.Pairwise (fun a b => ∀ x y, openBox a x y → ¬openBox b x y) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [separated,Bool.and_eq_true,List.all_eq_true] at h
    rw [List.pairwise_cons]
    refine ⟨?_,ih h.2⟩
    intro b n x y p q
    have u := of_decide_eq_true (show decide (a.u≤b.x ∨ b.u≤a.x ∨ a.v≤b.y ∨ b.v≤a.y)=true from h.1 b n)
    have i := Rat.natCast_lt_natCast.mp (cross p.1 q.1)
    have j := Rat.natCast_lt_natCast.mp (cross q.1 p.1)
    have k := Rat.natCast_lt_natCast.mp (cross p.2 q.2)
    have r := Rat.natCast_lt_natCast.mp (cross q.2 p.2)
    omega

structure Tiling (D n : Nat) (l : List Rect) : Prop where
  size : l.length=n
  positive : 0<D
  pieces : ∀ a∈l, a.x<a.u ∧ a.u≤D ∧ a.y<a.v ∧ a.v≤D ∧ n*(a.u-a.x)*(a.v-a.y)=D*D
  cover : covers D l
  separate : l.Pairwise (fun a b => ∀ x y, openBox a x y → ¬openBox b x y)

theorem checked (d : 0<D) (k : 0<n) (e : l.length=n) (v : l.all (valid D n)=true)
    (h : separated l=true) : Tiling D n l := by
  rw [List.all_eq_true] at v
  exact ⟨e,d,fun a m => unpackValid (v a m),gridCover d k e v h,disjoint h⟩

theorem denPos (n : Nat) : 0<den n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [den];exact Nat.mul_pos (by omega) ih
theorem size (n k : Nat) : (unpack n k).length=n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [unpack,List.length_cons,ih]

def Outcomes (r : Record) :=
  Tiling (den r.n) r.n (data r) ∧ widths (data r)=r.w ∧ unaligned (data r)=r.free ∧
  widths (data r)<r.n ∧ (unaligned (data r)=true →
    (r.n=20 ∧ widths (data r)=10) ∨ (r.n=22 ∧ widths (data r)=18))

theorem verified {L : List Record} {k : Nat} {u : List (Nat × Nat)} (a : Audit L k u) :
    ∀ r∈L, Outcomes r := by
  intro r m
  have f := List.all_eq_true.mp a.2.1 r m
  rw [Bool.and_eq_true] at f
  have t := f.1;unfold test at t
  simp only [Bool.and_eq_true,beq_iff_eq] at t
  have v := f.2;unfold admissible at v
  rw [decide_eq_true_eq] at v
  refine ⟨checked (denPos r.n) (by omega) (size _ _) t.1.1.1 t.1.1.2,t.1.2,t.2,?_,?_⟩
  · rw [t.1.2];exact v.2.2.1
  rw [t.1.2,t.2];exact v.2.2.2
end Grid68
