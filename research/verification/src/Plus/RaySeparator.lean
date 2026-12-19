import Plus.RayAxes
import Plus.RaySectors
import Poly
open Poly Junction Peel Few
namespace HalfNet
open D
set_option maxHeartbeats 1400000
variable {s : Int} {k : Nat} {ps : List Box} {v : V}

theorem whole (h : Dissection s k ps) : Part s k (hex s) ps := by
  have p := h.side
  refine ⟨by simp only [hex,Box.ok];omega,h.valid,?_,h.covers,h.separate⟩
  intro q n
  have e := h.areas q n
  rw [count_area _ (h.valid q n)] at e
  unfold weight;grind

theorem noTwo : ¬Attainable 2 := by
  rintro ⟨s,ps,h⟩
  exact (whole h).noTwo (by simp only [Central,hex];omega) h.side (by decide) h.count

def reversedY (ps : List Box) (v : V) := runs ps v W ∧ runs ps v D.R ∧ runs ps v N
def containsY (s : Int) (ps : List Box) :=
  ∃ v : V, inside s v.x v.y ∧ (full ps v ∨ reversedY ps v)
def containsChord (s : Int) (ps : List Box) :=
  ∃ (d : Axis) (t : Int), -s<t ∧ t<s ∧ ∀ p∈ps,lineAt d t p

theorem noReversed (g : Part s k (hex s) ps) (l : 0<k) (u : k≤9)
    (a : inside s v.x v.y) (h : reversedY ps v) : False := by
  have w := moved invertAction g
  rw [show invert (hex s)=hex s by simp [invert,hex,turn]] at w
  apply noFull (v:=⟨-v.x,-v.y⟩) w l u (by simp only [inside] at *;omega)
  refine ⟨?_,?_,?_⟩
  all_goals
    intro p m
    obtain ⟨r,f,rfl⟩ := List.mem_map.mp m
    have := h.1 r f
    have := h.2.1 r f
    have := h.2.2 r f
    simp only [stopAt,invert,turn,V.z] at *;omega

/-- Studies 01 and 02. The only geometric input is the dissection.
    No list of subregions or prior classification of seams is assumed. -/
theorem separator (h : Dissection s k ps) (l : 3≤k) (u : k≤9) :
    ¬containsY s ps ∧ ¬containsChord s ps := by
  have g := whole h
  constructor
  · rintro ⟨v,a,e|e⟩
    · exact noFull g (by omega) u a e
    exact noReversed g (by omega) u a e
  rintro ⟨d,t,a,b,e⟩
  exact noLine g l u d a b e
#print axioms noTwo
#print axioms separator
end HalfNet
