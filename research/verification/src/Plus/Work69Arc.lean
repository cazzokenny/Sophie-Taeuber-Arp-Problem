import Plus.Work69WalkCorner
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Rim69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

variable {a : Int}

theorem onArc (u : 7≤k) (g : Dissection s k ps) (l : 0≤a) (e : a<s) :
    ∃v,arc s a v ∧ hits s ps v := by
  apply Classical.byContradiction
  intro n
  obtain ⟨q,m,h⟩ := tooWide (inputGrid (Join20.equalOfPerfect g)).1 l e
    (fun v f b => n ⟨v,f,b⟩)
  have eq := g.areas q m
  rw [count_area _ (g.valid _ m)] at eq
  have t := Int.mul_pos g.side g.side
  have x := Int.mul_le_mul_of_nonneg_right h (by omega : (0:Int)≤k)
  have y := Int.mul_le_mul_of_nonneg_left (by omega : (7:Int)≤k) (Int.le_of_lt t)
  grind

def Tip (s : Int) (ps : List Box) (v : V) :=
  ¬Deep (hex s) v ∧ hits s ps v

theorem endpoint (u : arc s a v) (y : hits s ps v) : Tip s ps v := by
  refine ⟨?_,y⟩
  simp only [arc,Deep,hex] at u ⊢;omega

theorem rotateTip : Tip s ps v ↔ Tip s (ps.map turn) (spin v) := by
  have e : turn (hex s)=hex s := by simp [turn,hex]
  have x : Deep (hex s) v ↔ Deep (hex s) (spin v) := by
    simp only [Deep,V.z,spin,hex];omega
  have a (d : D) : cuts (hex s) ps v d ↔ cuts (hex s) (ps.map turn) (spin v) (nxt d) := by
    have z := spun (hex s) v d
    rw [e] at z
    simp only [cuts,←Floor69.spunGates,Net45.rotate,undoSpin,pn,z]
  unfold Tip hits
  rw [x]
  refine and_congr_right' ?_
  constructor
  · rintro ⟨d,f⟩;exact ⟨_,(a d).mp f⟩
  rintro ⟨d,f⟩
  exact ⟨_,(a (prev d)).mpr (by rw [np];exact f)⟩

theorem Tip.undo (h : Tip s (ps.map turn) v) : Tip s ps (Net45.undo v) := by
  apply rotateTip.mpr;rw [unspin];exact h

def Four (s : Int) (ps : List Box) :=
  ∃x y z w,Tip s ps x ∧ Tip s ps y ∧ Tip s ps z ∧ Tip s ps w ∧
    x≠y ∧ x≠z ∧ x≠w ∧ y≠z ∧ y≠w ∧ z≠w

theorem Four.undo (h : Four s (ps.map turn)) : Four s ps := by
  obtain ⟨x,y,z,w,i,j,k,l,u,v,m,n,a,b⟩ := h
  have ne {x y : V} (f : x≠y) : Net45.undo x≠Net45.undo y := by
    intro eq;have := congrArg spin eq;rw [unspin,unspin] at this;exact f this
  exact ⟨_,_,_,_,i.undo,j.undo,k.undo,l.undo,ne u,ne v,ne m,ne n,ne a,ne b⟩

end Rim69
