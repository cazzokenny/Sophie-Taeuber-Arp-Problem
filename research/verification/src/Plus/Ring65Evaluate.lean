import Plus.Ring65WS
import Plus.Ring65WR
import Plus.Ring65SS
import Plus.Ring65SR
import Plus.Ring65SE
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem formulas (h : TypeOK i j) : Identity i j := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact idWS
  · exact idWR
  · exact idSS
  · exact idSR
  exact idSE

theorem windDeep (n : Nat) (h : Deep (hex s) v) : Deep (hex s) (wind spin n v) := by
  induction n generalizing v with
  | zero => exact h
  | succ _ ih => exact ih (dspin h)
theorem windLine (n : Nat) (h : toward v d w) :
    toward (wind spin n v) (wind nxt n d) (wind spin n w) := by
  induction n generalizing v d w with
  | zero => exact h
  | succ _ ih => exact ih (tspin h)

def Known (d i j : D) := TypeOK (wind nxt (orbit d) i) (wind nxt (orbit d) j)
def value (s : Int) (v w : V) (d i j : D) :=
  surface s (wind spin (orbit d) v).x (wind spin (orbit d) v).y
    (wind spin (orbit d) w).x (wind nxt (orbit d) i) (wind nxt (orbit d) j)

theorem wingValue (a : Deep (hex s) v) (b : Deep (hex s) w) (u : toward v E w)
    (h : TypeOK i j) :
    (wing s v w i j).area=surface s v.x v.y w.x i j := by
  obtain ⟨x,y⟩ := v;obtain ⟨z,t⟩ := w
  have e : y=t := u.1;subst t
  exact formulas h s x y z a.1 b.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 b.2.2.2.2.2 u.2

theorem evaluate (a : Deep (hex s) v) (b : Deep (hex s) w) (u : toward v d w)
    (h : Known d i j) :
    (region s v w d i j).area=value s v w d i j := by
  rw [region,mouthArea]
  have z := windLine (orbit d) u
  rw [show wind nxt (orbit d) d=E by cases d <;> rfl] at z
  exact wingValue (windDeep _ a) (windDeep _ b) z h

theorem negSq_flip (a : Int) : negSq (-a)=a^2-negSq a := by
  simp only [negSq,Int.min_def];grind
theorem negSq_pos {a : Int} (h : 0≤a) : negSq a=0 := by
  simp only [negSq,Int.min_def];grind
theorem negSq_neg {a : Int} (h : a<0) : negSq a=a^2 := by
  simp only [negSq,Int.min_def];grind
#print axioms evaluate

end Ring65
