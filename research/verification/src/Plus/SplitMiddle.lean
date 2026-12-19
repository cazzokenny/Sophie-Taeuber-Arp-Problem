import Plus.SplitFrame
open Contact Rect
namespace Split20
set_option maxHeartbeats 2500000
variable {x y z a b c S t w h : Rat} {xs ys : List Box} {n m : Nat}

variable {p : Nat}

/-- Outer side p. The leg to be clipped has length 2 and the extra
area in each terminal rectangle is 2. S=p+2 is the completed side. -/
def amount (p : Nat) : Rat := 3*(p:Rat)
def side (p : Nat) : Rat := (p:Rat)+2
def width (p r : Nat) : Rat := ((r:Rat)*amount p+2)/side p

theorem scales (r : p=3*m+2) (l : 3≤m) :
    0<amount p ∧ 0<side p ∧ 2*side p<amount p+2 ∧
    side p*side p=((m:Rat)+2)*amount p+4 := by
  have j := Rat.natCast_inj.mpr r
  rw [Rat.natCast_add,Rat.natCast_mul,show ((3:Nat):Rat)=3 by decide,show ((2:Nat):Rat)=2 by decide] at j
  have b := Rat.natCast_le_natCast.mpr l
  rw [show ((3:Nat):Rat)=3 by decide] at b
  unfold side amount;grind

theorem weightEq (p n : Nat) : width p n*side p=(n:Rat)*amount p+2 := by
  have h : 0≤(p:Rat) := Rat.natCast_nonneg
  exact Rat.div_mul_cancel (by unfold side;grind)

theorem bounds (r : p=3*m+2) (l : 3≤m) (v : 2≤n) :
    2*amount p<width p n*side p ∧ 0<width p n := by
  obtain ⟨a,b,_⟩ := scales r l
  have j := Rat.natCast_le_natCast.mpr v
  rw [show ((2:Nat):Rat)=2 by decide] at j
  have k := Rat.mul_le_mul_of_nonneg_right j (show 0≤amount p by grind)
  have := weightEq p n
  exact ⟨by grind,Peel.small b (by grind)⟩

theorem widthSum (r : p=3*m+2) (l : 3≤m) (o : m%2=1) (i : choices m) :
    width p (left i)+width p (right i)=side p := by
  obtain ⟨_,b,_,c⟩ := scales r l
  have u := Rat.natCast_inj.mpr (ranges o i).2.2.2.2.2.2
  rw [Rat.natCast_add,Rat.natCast_add,show ((2:Nat):Rat)=2 by decide] at u
  have f := weightEq p (left i);have g := weightEq p (right i)
  apply Peel.canc b;grind

theorem widthInj (r : p=3*m+2) (l : 3≤m) {j k : Nat} (e : width p j=width p k) : j=k := by
  have i := weightEq p j
  have o := weightEq p k
  exact Rat.natCast_inj.mp (Peel.canc (scales r l).1 (by grind))

def Built (p : Nat) {m : Nat} (i : choices m) (xs ys : List Box) :=
  Frame (amount p) 2 (side p) (width p (left i)) (width p (right i)) (left i) (right i) xs ys

theorem middle (r : p=3*m+2) (l : 3≤m) (o : m%2=1) (i : choices m) :
    ∃ xs ys,Built p i xs ys := by
  have k := ranges o i
  obtain ⟨a,b,_⟩ := scales r l
  obtain ⟨u,v⟩ := bounds r l k.1
  obtain ⟨j,h⟩ := bounds (n:=right i) r l (by omega)
  obtain ⟨xs,f⟩ := columns a (by decide : (0:Rat)<2) v b (by omega) (weightEq p (left i))
  obtain ⟨ys,g⟩ := columns a (by decide : (0:Rat)<2) h b (by omega) (weightEq p (right i))
  exact ⟨xs,ys,f,g,widthSum r l o i,u,j,by omega,by omega⟩

theorem clipping (r : p=3*m+2) (l : 3≤m) {i : choices m} (H : Built p i xs ys) :
    ∀ e∈xs++ys,e.l=0 → e.b=0 → 2<e.w ∧ 2<e.h := by
  have k := (scales r l).2.2.1
  have v := H.sum;have j := H.first.pos;have q := H.second.pos
  intro e u
  rcases List.mem_append.mp u with b|b
  · exact H.first.fits (by grind) (by grind) (by decide) k e b
  exact H.second.fits (by grind) (by grind) (by decide) k e b
end Split20
