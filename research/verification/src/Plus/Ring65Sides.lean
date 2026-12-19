import Plus.Ring65Center
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

def orbit (d : D) : Nat := match d with
  | E => 0 | N => 5 | L => 4 | W => 3 | S => 2 | R => 1
def wind {α : Type} (f : α → α) : Nat → α → α
  | 0,u => u
  | n+1,u => wind f n (f u)
def setBack : Nat → Box → Box
  | 0,p => p
  | n+1,p => unturn (setBack n p)
def mouth (s : Int) (v w : V) (n : Nat) (i j : D) : Box :=
  setBack n (wing s (wind spin n v) (wind spin n w) (wind nxt n i) (wind nxt n j))
def region (s : Int) (v w : V) (d i j : D) := mouth s v w (orbit d) i j
def Accept (d i j : D) :=
  LeftOK (wind nxt (orbit d) i) ∧ RightOK (wind nxt (orbit d) j)
def Compatible (j a b c z : D) := (j=N ∨ j=L) ∧
    Accept E a b ∧ Accept j b c ∧ Accept W c z ∧ Accept S z a

theorem portPrice (n : Nat) (g : Meter s k F) (a : Deep (hex s) v)
    (b : Deep (hex s) w) (u : Wall F v d w) (l : Beam F v i) (r : Beam F w j)
    (e : wind nxt n d=E) (m : LeftOK (wind nxt n i)) (q : RightOK (wind nxt n j)) :
    Valid s k (mouth s v w n i j) := by
  induction n generalizing F v w d i j with
  | zero =>
    change d=E at e;subst d
    exact wingPaid g a b u m q l r
  | succ n ih =>
    exact (ih g.rot (dspin a) (dspin b) u.rot l.rot r.rot e m q).back

theorem regionPrice (g : Meter s k F) (a : Deep (hex s) v) (b : Deep (hex s) w)
    (u : Wall F v d w) (l : Beam F v i) (r : Beam F w j) (o : Accept d i j) :
    Valid s k (region s v w d i j) :=
  portPrice _ g a b u l r (by cases d <;> rfl) o.1 o.2

def faces (s : Int) (v w x y : V) (j a b c z : D) : List Box :=
  [center v w x,region s v w E a b,region s w x j b c,region s x y W c z,region s y v S z a]

theorem Shell.paid (a : Shell s k F v w x y E j W S r₁ r₂ r₃ r₄)
    (o : Compatible j r₁ r₂ r₃ r₄) : ∀q∈faces s v w x y j r₁ r₂ r₃ r₄, Valid s k q := by
  obtain ⟨k,m,n,l,r⟩ := o
  simp [faces]
  exact ⟨a.centerPaid k,regionPrice a.meter a.a a.b a.ab a.ra a.rb m,
    regionPrice a.meter a.b a.c a.bc a.rb a.rc n,regionPrice a.meter a.c a.z a.cz a.rc a.rz l,
    regionPrice a.meter a.z a.a a.za a.rz a.ra r⟩
#print axioms Shell.paid

end Ring65
