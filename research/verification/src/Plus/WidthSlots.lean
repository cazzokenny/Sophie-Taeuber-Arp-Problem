import Plus.WidthMax
open Mixed
namespace Drift
open Dir
set_option maxHeartbeats 1800000
structure V (K : Type) where
  x : K
  y : K
  z : K
  v : K

variable {K : Type} [Lean.Grind.CommRing K]
def Q (u : V K) := u.x*u.y+u.y*u.z+u.z*u.x-u.v^2
def L (u : V K) := u.x+u.v
def mixedQ (u w : V K) := u.x*(w.y+w.z)+u.y*(w.x+w.z)+u.z*(w.x+w.y)-2*u.v*w.v
def distance (u w : V K) := mixedQ u w-Q u-Q w
def scaleV (m : K) (u : V K) : V K := ⟨m*u.x,m*u.y,m*u.z,m*u.v⟩
def subV (u w : V K) : V K := ⟨u.x-w.x,u.y-w.y,u.z-w.z,u.v-w.v⟩
theorem dist (u w : V K) : distance u w = -Q (subV u w) := by
  simp only [distance,Q,subV,mixedQ];grind
def localZ (t : Six Rat) (i : Dir) : V Rat :=
  let a := get (C t) i
  let d := get (C t) (opp i)
  let u := (a-d)/2
  ⟨(a+d)/2,get (C t) (nxt i)+u,get (C t) (prev i)+u,u⟩
def valid (s : V Rat) :=
  0 ≤ s.x+s.v ∧ 0 ≤ s.x-s.v ∧ 0 ≤ s.y+s.v ∧
  0 ≤ s.y-s.v ∧ 0 ≤ s.z+s.v ∧ 0 ≤ s.z-s.v
def turn (s : Six Rat) : Six Rat := ⟨s.d,s.e,s.f,s.a,s.b,s.c⟩

theorem slots (s : Six Rat) (r : Dir) (u : sides (C s)) :
    valid (localZ s r) ∧ L (localZ s r)=get (C s) r ∧
    sum s=2*((localZ s r).x+(localZ s r).y+(localZ s r).z) ∧
    area s=2*Q (localZ s r) := by
  cases r <;> simp only [valid,L,localZ,Q,area,form,sum,dot,sides,C,get,nxt,prev,opp] at * <;> grind

theorem distanceTurn (t s : Six Rat) (i : Dir) (eq : area s=area t) :
    distance (localZ t i) (localZ s (opp i)) = D t (turn s) ∧
    D t (turn s)=D t s-4*(localZ t i).v*(localZ s (opp i)).v := by
  cases i <;> simp only [distance,mixedQ,Q,localZ,D,form,area,dot,C,turn,opp,nxt,prev,get] at * <;> grind

variable {t : Six Rat} {N : Dir → Six Rat}

theorem commonLength (h : Junctions t N) (i : Dir) :
    get (C t) i = get (C (N i)) (opp i) := by
  have a := h.common i;have b := h.left i;have c := h.right i
  clear h
  cases i <;> simp only [C,get,opp,nxt,prev] at * <;> grind

theorem rigidTurn (h : Complete t N) (i : Dir) :
    0 ≤ D t (turn (N i)) ∧ (D t (turn (N i)) = 0 → related t (turn (N i)) 1) := by
  have f := h.valid i
  have a : sides (C (turn (N i))) := by simp only [turn,sides,C] at *;grind
  have x : area (turn (N i))=area t := by
    rw [←h.equal i];simp only [area,dot,form,C,turn];grind
  have u := h.positive
  have v : below (turn (N i)) (turn (N i)) := by unfold below;grind
  have w := mixed (R:=area t) h.good a (by grind) (by grind) v (by rw [x];grind)
  refine ⟨?_,fun eq => equalScale h.good a rfl x v u ?_⟩ <;>
    simp only [D,form] at * <;> grind
#print axioms rigidTurn
end Drift
