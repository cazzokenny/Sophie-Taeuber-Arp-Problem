import Poly.Geometry
import Plus.ZigClear
import Plus.RayStar
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}
abbrev Gates := V → D → Prop
def step (v : V) (d : D) : V := match d with
 | E => ⟨v.x+1,v.y⟩ | N => ⟨v.x,v.y+1⟩ | L => ⟨v.x-1,v.y+1⟩
 | W => ⟨v.x-1,v.y⟩ | S => ⟨v.x,v.y-1⟩ | R => ⟨v.x+1,v.y-1⟩

structure Local (F : Gates) : Prop where
  back : ∀ v d, F v d → F (step v d) (rev d)
  fill : ∀ v d, F v d → F v (nxt d) → F v (nxt (nxt d)) → ∀ j,F v j

def Under (q p : Box) := p.a≤q.a ∧ q.b≤p.b ∧ p.c≤q.c ∧ q.d≤p.d ∧ p.e≤q.e ∧ q.f≤p.f
def size (q : Box) := q.b-q.a+(q.d-q.c)+(q.f-q.e)
def Clear (F : Gates) (q : Box) := ∀ v d, both q v d → F v d
def Shut (F : Gates) (q : Box) := ∀ v d, F v d → q.has (A v d) → q.has (B v d)
def Extend (F : Gates) (p q : Box) :=
  ∃ r : Box, r.ok ∧ Under r p ∧ Under q r ∧ size q<size r ∧ Clear F r

theorem below (g : Under q p) (a : q.has t) : p.has t := by unfold Under Box.has at *;omega
theorem less (g : Under q p) : size q≤size p := by unfold size Under at *;omega
theorem cellEq (a : t.x=u.x) (b : t.y=u.y) (c : t.z=u.z) : t=u := by
  cases t;cases u;simp only [Cell.mk.injEq];exact ⟨a,b,c⟩
theorem atOther (v : V) (d : D) : A (step v d) (rev d)=B v d ∧ B (step v d) (rev d)=A v d := by
  cases d <;> constructor <;> apply cellEq <;> simp only [A,B,step,rev,nxt] <;> omega

def spin (v : V) : V := ⟨-v.y,v.x+v.y⟩
def undo (v : V) : V := ⟨v.x+v.y,-v.x⟩
def prev : D → D | E=>R | N=>E | L=>N | W=>L | S=>W | R=>S
def unturn (p : Box) : Box := ⟨p.e,p.f,-p.b,-p.a,p.c,p.d⟩
def rotate (F : Gates) : Gates := fun w d => F (undo w) (prev d)
theorem rotateLocal {F : Gates} (h : Local F) : Local (rotate F) := by
  constructor
  · intro v d f;unfold rotate
    have t := h.back _ _ (show F (undo v) (prev d) from f)
    rw [show undo (step v d)=step (undo v) (prev d) by cases d <;> simp [prev,step,undo] <;> omega,
        show prev (rev d)=rev (prev d) by cases d <;> rfl]
    exact t
  intro v d a b c j
  unfold rotate at *
  rw [show prev (nxt d)=nxt (prev d) by cases d <;> rfl] at b
  rw [show prev (nxt (nxt d))=nxt (nxt (prev d)) by cases d <;> rfl] at c
  exact h.fill _ _ a b c _

theorem rotated (p : Box) (v : V) (d : D) :
    (p.has (A v d) ↔ (turn p).has (A (spin v) (nxt d))) ∧
    (p.has (B v d) ↔ (turn p).has (B (spin v) (nxt d))) := by
  cases d <;> simp only [turn,A,B,spin,Box.has,nxt,rev] <;> omega
theorem spun (p : Box) (v : V) (d : D) :
    both p v d ↔ both (turn p) (spin v) (nxt d) := and_congr (rotated p v d).1 (rotated p v d).2
theorem unspin (v : V) : spin (undo v)=v := by cases v;simp [spin,undo];omega
theorem undoSpin (v : V) : undo (spin v)=v := by cases v;simp [spin,undo];omega
theorem cancel (p : Box) : unturn (turn p)=p := by simp [turn,unturn]
theorem cancel' (p : Box) : turn (unturn p)=p := by simp [turn,unturn]
theorem pn (d : D) : prev (nxt d)=d := by cases d <;> rfl
theorem np (d : D) : nxt (prev d)=d := by cases d <;> rfl
theorem turnOk (a : p.ok) : (turn p).ok := by simp only [Box.ok,turn] at *;omega
theorem spinUnder (a : Under q p) : Under (turn q) (turn p) := by simp only [Under,turn] at *;omega

variable {F : Gates}
theorem spinClear (g : Clear F q) : Clear (rotate F) (turn q) := by
  intro v d t
  apply g
  rw [spun,unspin,np];exact t
theorem unwind (g : Extend (rotate F) (turn p) (turn q)) : Extend F p q := by
  obtain ⟨r,a,b,c,l,f⟩ := g
  refine ⟨unturn r,?_,?_,?_,?_,?_⟩
  · simp only [Box.ok,unturn] at *;omega
  · simp only [Under,turn,unturn] at *;omega
  · simp only [Under,turn,unturn] at *;omega
  · simp only [size,turn,unturn] at *;omega
  intro v d k
  rw [spun,cancel'] at k
  have t := f _ _ k
  rwa [rotate,undoSpin,pn] at t

structure Window (F : Gates) (p q : Box) : Prop where
  loc : Local F
  cap : ∀ v d,F v d → both p v d
  ok : q.ok
  sub : Under q p
  pass : Clear F q

theorem Window.rot (k : Window F p q) : Window (rotate F) (turn p) (turn q) := by
  refine ⟨rotateLocal k.loc,?_,turnOk k.ok,spinUnder k.sub,spinClear k.pass⟩
  intro v d l
  have a := k.cap _ _ (show F (undo v) (prev d) from l)
  rwa [spun,unspin,np] at a
end Net45
