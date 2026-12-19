import Plus.NetTravel
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

theorem dspin (t : Deep (hex s) v) : Deep (hex s) (spin v) := by
  simp only [spin,hex,Deep,V.z] at *;omega
theorem tspin (t : toward v d w) : toward (spin v) (nxt d) (spin w) := by
  cases d <;> simp only [spin,toward,V.z,nxt] at * <;> omega
theorem tundo (t : toward v d w) : toward (undo v) (prev d) (undo w) := by
  cases d <;> simp only [undo,toward,V.z,prev] at * <;> omega
theorem aundo (t : ahead (spin v) (nxt d) w) : ahead v d (undo w) := by
  rcases t with rfl|t
  · rw [undoSpin];exact .inl rfl
  have := tundo t;rw [undoSpin,pn] at this;exact .inr this
theorem Wall.rot (t : Wall F v d w) : Wall (rotate F) (spin v) (nxt d) (spin w) := by
  refine ⟨tspin t.1,?_⟩
  intro x y z
  rw [rotate,pn];apply t.2 _ (aundo y)
  have := tundo z;rwa [undoSpin,pn] at this
theorem Beam.rot (t : Beam F v d) : Beam (rotate F) (spin v) (nxt d) := by
  intro x h;rw [rotate,pn];exact t _ (aundo h)
theorem Meter.rot (g : Meter s k F) : Meter s k (rotate F) := by
  refine ⟨g.pos,rotateLocal g.loc,?_,?_⟩
  · intro v d t
    have w := g.cap _ _ (show F (undo v) (prev d) from t)
    rwa [spun,unspin,np,show turn (hex s)=hex s by simp [hex,turn]] at w
  intro q a n b c
  have u := g.read (unturn q) (by simp only [Box.ok,unturn] at *;omega)
    (fun t => n (by rw [←cancel' q,t];simp [hex,turn]))
    (by simp only [Under,unturn,hex] at *;omega) (by
      intro v d h l
      rw [(rotated _ v d).2,cancel']
      rw [(rotated _ v d).1,cancel'] at l
      exact c _ _ (by rw [rotate,undoSpin,pn];exact h) l)
  unfold Price Junction.weight at *
  rwa [←areaTurn,cancel'] at u
def negV (v : V) : V := ⟨-v.x,-v.y⟩
def negF (F : Gates) := rotate (rotate (rotate F))
theorem spin3 (v : V) : spin (spin (spin v))=negV v := by simp [negV,spin];omega
theorem next3 (d : D) : nxt (nxt (nxt d))=rev d := by cases d <;> rfl
theorem Beam.neg (t : Beam F v d) : Beam (negF F) (negV v) (rev d) := by
  rw [←spin3,←next3];exact t.rot.rot.rot
theorem Wall.neg (t : Wall F v d w) : Wall (negF F) (negV v) (rev d) (negV w) := by
  rw [←spin3,←spin3,←next3];exact t.rot.rot.rot
theorem dneg (t : Deep (hex s) v) : Deep (hex s) (negV v) := by
  rw [←spin3];exact dspin (dspin (dspin t))
theorem Meter.neg (g : Meter s k F) : Meter s k (negF F) := g.rot.rot.rot

theorem shutBoth (o : Local F) (h : Shut F q) (t : F v d) : q.has (A v d) ↔ q.has (B v d) := by
  refine ⟨h _ _ t,?_⟩
  have := h _ _ (o.back v d t)
  rwa [(atOther v d).1,(atOther v d).2] at this

end Net45
