import Plus.Ring65Tight
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

def LeftOK (i : D) := i=W ∨ i=S ∨ i=R
def RightOK (i : D) := i=E ∨ i=S ∨ i=R

def Down (v w : V) (i j : D) (t : Cell) :=
  t.y<v.y ∧ (i=S → v.x≤t.x) ∧ (i=R → v.z≤t.z) ∧
    (j=S → t.x<w.x) ∧ (j=R → t.z<w.z)
def raw (s : Int) (v w : V) (i j : D) : Box :=
  ⟨if i=S then v.x else -s,if j=S then w.x else s,-s,v.y,
    if i=R then v.z else -s,if j=R then w.z else s⟩
def wing (s : Int) (v w : V) (i j : D) := tight (raw s v w i j)

theorem wingHas (a : Deep (hex s) v) (b : Deep (hex s) w) (t : Cell) :
    (wing s v w i j).has t ↔ (hex s).has t ∧ Down v w i j t := by
  rw [wing,exactTight]
  simp only [raw,Box.has,Down,Deep,hex] at *
  split <;> split <;> split <;> split <;> grind

theorem wingOK (a : Deep (hex s) v) (b : Deep (hex s) w) (u : toward v E w) :
    (wing s v w i j).ok := by
  apply tightValid (B v E)
  rw [←exactTight,show tight (raw s v w i j)=wing s v w i j from rfl,wingHas a b]
  simp only [A,B,nxt,rev,Down,Box.has,Deep,hex,toward,V.z] at *
  exact ⟨by omega,by omega,by intro;omega,by intro;omega,by intro;omega,by intro;omega⟩

theorem wingProper (a : Deep (hex s) v) : wing s v w i j≠hex s := by
  intro t
  have u := congrArg Box.d t
  simp only [wing,tight,raw,hex,Deep] at a u;omega

theorem freeS (o : Local F) (l : Beam F v S) (t : F x N) :
    ¬(x.x=v.x ∧ x.y<v.y) := by
  intro h;apply l (step x N) _ (o.back _ _ t)
  cases x;cases v;simp only [step,ahead,toward,V.mk.injEq] at *;omega

theorem freeR (l : Beam F v R) (t : F x R) : ¬(x.z=v.z ∧ x.y≤v.y) := by
  intro h;apply l x _ t
  cases x;cases v;simp only [ahead,toward,V.mk.injEq,V.z] at *;omega

theorem gateN (o : Local F) (u : toward v E w)
    (l : Beam F v i) (r : Beam F w j) (t : F x N) :
    Down v w i j (A x N) ↔ Down v w i j (B x N) := by
  have k : i=S → ¬(x.x=v.x ∧ x.y<v.y) := fun e => freeS o (e ▸ l) t
  have z : j=S → ¬(x.x=w.x ∧ x.y<w.y) := fun e => freeS o (e ▸ r) t
  simp only [Down,A,B,nxt,rev,toward] at *
  grind

theorem gateR (u : toward v E w) (l : Beam F v i) (r : Beam F w j) (t : F x R) :
    Down v w i j (A x R) ↔ Down v w i j (B x R) := by
  have k : i=R → ¬(x.z=v.z ∧ x.y≤v.y) := fun e => freeR (e ▸ l) t
  have z : j=R → ¬(x.z=w.z ∧ x.y≤w.y) := fun e => freeR (e ▸ r) t
  simp only [Down,A,B,nxt,rev,toward,V.z] at *
  grind
#print axioms wingHas

end Ring65
