import Plus.BorderSum
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


def start (up : Bool) (s : Int) := if up then 0 else -s
def Packed (up : Bool) (s k : Int) (ps : List Box) :=
  ∀ x y,k≤x → x<s → start up s≤y → y<start up s+s → 0<screen up (team up ps) x y

variable (H : Setup p m s k t ps)
include H

theorem sealArm (h : Packed up s k ps) :
    (team up ps).length=m ∧
    ∀ q∈ps,kind up q → k≤lft up q ∧ start up s≤q.c ∧ q.d≤start up s+s := by
  have a := H.grid.side
  have b := short H
  have i : -s≤start up s ∧ start up s≤0 := by unfold start;split <;> omega
  have total := billVolume (up:=up) (ps:=team up ps) (by
    intro q n
    obtain ⟨n,w⟩ := teamMem.mp n
    have := bounds H n
    refine ⟨ok H n,w,?_⟩;unfold lft rgt;split <;> omega) a
  let F := window k s (start up s) (start up s+s)
  let G := screen up (team up ps)
  have cmp : ∀ x y,-s≤x → x<s → -s≤y → y<s → F x y≤G x y := by
    intro x y _ _ _ _
    dsimp only [F,G,window]
    split
    · next e => exact h _ _ e.1 e.2.1 e.2.2.1 e.2.2.2
    · exact clearScreen _ _ _ _
  have cf : volume s F=(s-k)*s := by
    unfold F
    rw [winVolume (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      show start up s+s-start up s=s by omega]
  have cg : volume s G=volume s F := by
    have x : volume s F≤volume s G :=
      accLe (fun y i j => accLe (fun x u v => cmp x y u v i j))
    have z := areaLimit H up
    change 2*volume s G=_ at total
    rw [show 2*(s-k)*s=2*((s-k)*s) by grind] at z
    omega
  constructor
  · have v := exactCost H up
    change 2*volume s G=_ at total
    rw [←total,cg,cf,show (p:Int)*(2*((s-k)*s))=2*((p:Int)*(s-k))*s by grind,H.unit] at v
    have z : 0<6*s^2 := by have := Int.mul_pos a a;grind
    have r : (m:Int)* (6*s^2)=((team up ps).length:Int)*(6*s^2) := by grind
    have := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt z) r
    omega
  intro q n w
  have o := ok H n;have d := bounds H n
  have bb : -s≤lft up q ∧ lft up q<rgt up q ∧ rgt up q≤s ∧ q.c<q.d := by
    unfold Box.ok at o;unfold lft rgt;split <;> omega
  have inside (y : Int) (lo : q.c≤y) (hi : y<q.d) :
      k≤lft up q ∧ lft up q<s ∧ start up s≤y ∧ y<start up s+s := by
    have u := equalVolumes cmp (Int.le_of_eq cg) bb.1 (by omega) (y:=y) (by omega) (by omega)
    have f : 0<G (lft up q) y :=
      seen (teamMem.mpr ⟨n,w⟩) (Int.le_refl _) bb.2.1 lo hi
    rw [←u] at f;unfold F window at f;split at f <;> omega
  have := inside q.c (by omega) (by omega)
  have := inside (q.d-1) (by omega) (by omega)
  omega

theorem topPacked : Packed true s k ps := by
  intro z y l r i j
  simp only [start,↓reduceIte] at i j
  obtain ⟨q,n,h,a,_⟩ := topRun H i (by omega) l r
  simp only [Box.has,below] at a
  exact seen (q:=q) (teamMem.mpr ⟨n,h⟩) (by simp [lft];omega)
    (by simp [rgt];omega) (by omega) (by omega)

theorem topBound (n : q∈ps) (v : alongZ q) : k≤q.e ∧ 0≤q.c :=
  ⟨((sealArm H (topPacked H)).2 q n v).1,((sealArm H (topPacked H)).2 q n v).2.1⟩

end Border19
