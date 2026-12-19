import Plus.NetRotate
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

def rv (v : V) : V := ⟨-v.y,-v.x⟩
def rd : D → D | E=>S | S=>E | N=>W | W=>N | L=>L | R=>R
def rf (F : Gates) : Gates := fun v d => F (rv v) (rd d)
theorem vv (v : V) : rv (rv v)=v := by simp [rv]
theorem dd (d : D) : rd (rd d)=d := by cases d <;> rfl
theorem trv (t : toward v d w) : toward (rv v) (rd d) (rv w) := by
  cases d <;> simp only [rv,rd,toward,V.z] at * <;> omega
theorem arv (t : ahead (rv v) (rd d) w) : ahead v d (rv w) := by
  rcases t with rfl|t
  · rw [vv];exact .inl rfl
  have := trv t;rw [vv,dd] at this;exact .inr this
theorem Beam.reflect (t : Beam F v d) : Beam (rf F) (rv v) (rd d) := by
  intro x a;rw [rf,dd];exact t _ (arv a)
theorem Wall.reflect (t : Wall F v d w) : Wall (rf F) (rv v) (rd d) (rv w) := by
  refine ⟨trv t.1,?_⟩
  intro x a b;rw [rf,dd];apply t.2 _ (arv a)
  have := trv b;rwa [vv,dd] at this
theorem reflectLocal (t : Local F) : Local (rf F) := by
  constructor
  · intro v d h
    have j := t.back _ _ (show F (rv v) (rd d) from h)
    rw [rf,show rv (step v d)=step (rv v) (rd d) by cases d <;> simp [rv,step,rd] <;> omega,
      show rd (rev d)=rev (rd d) by cases d <;> rfl];exact j
  intro v d a b c i
  unfold rf at *
  apply t.fill _ _ c
  · rw [show nxt (rd (nxt (nxt d)))=rd (nxt d) by cases d <;> rfl];exact b
  rw [show nxt (nxt (rd (nxt (nxt d))))=rd d by cases d <;> rfl];exact a

theorem reflectCells (q : Box) (v : V) (d : D) :
    ((Trident.backwards q).has (A v d) ↔ q.has (B (rv v) (rd d))) ∧
    ((Trident.backwards q).has (B v d) ↔ q.has (A (rv v) (rd d))) := by
  cases d <;> simp only [rv,rd,Trident.backwards,Box.has,A,B,rev,nxt] <;> omega
theorem Meter.reflect (g : Meter s k F) : Meter s k (rf F) := by
  have f := reflectLocal g.loc
  refine ⟨g.pos,f,?_,?_⟩
  · intro v d t
    have w := g.cap _ _ (show F (rv v) (rd d) from t)
    have u := reflectCells (hex s) v d
    rw [show Trident.backwards (hex s)=hex s by simp [Trident.backwards,hex]] at u
    exact ⟨u.1.mpr w.2,u.2.mpr w.1⟩
  intro q a n b c
  have u := g.read (Trident.backwards q) (by simp only [Box.ok,Trident.backwards] at *;omega)
    (fun t => n (by
      have z := congrArg Trident.backwards t
      cases q;simpa [Trident.backwards,hex] using z))
    (by simp only [Under,Trident.backwards,hex] at *;omega) (by
      intro v d h l
      rw [(reflectCells q v d).1] at l
      rw [(reflectCells q v d).2]
      exact (shutBoth f c (by rw [rf,vv,dd];exact h)).mpr l)
  unfold Price Junction.weight at *
  rwa [show (Trident.backwards q).area=q.area by simp only [Trident.backwards,Box.area];grind] at u

end Net45
