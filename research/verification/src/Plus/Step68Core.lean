import Std
namespace Core68
set_option maxHeartbeats 1400000
def A : Rat := 3/79
def W : Rat := 26*A
def w : Rat := 1872/1975
def h : Rat := 575/624

theorem dimensions : w*h=23*A ∧ W-w*h=3*A ∧ 1<w+h ∧
    (W-w)*(1-h)<A ∧ (W-h)*(1-w)<A ∧ 3*A<(75/79:Rat)^2/2 ∧
    w<W ∧ h<W ∧ W<1 ∧ w≠h := by decide +kernel

def first (x y : Rat) := (x=W ∧ y=1-A/W) ∨ (x=W-A ∧ y=1)
def orient (u v : Rat) := (u=w ∧ v=h) ∨ (u=h ∧ v=w)
def corner (x y u v : Rat) :=
  (x-u)*(v+(x-u)/2)=A ∨ (y-v)*(u+(y-v)/2)=A
instance (x y u v : Rat) : Decidable (corner x y u v) := by unfold corner;infer_instance
def share (x y : Rat) := x=w ∨ x=h ∨ y=w ∨ y=h
instance (x y : Rat) : Decidable (share x y) := by unfold share;infer_instance

variable {x y u v l r : Rat}
theorem noCorner (f : first x y) (o : orient u v) : ¬corner x y u v := by
  rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

def turn (l r : Rat) := (l=W-A/(1-A/W) ∧ r=1-A/W) ∨ (l=W-A ∧ r=1-A/(W-A))
theorem onlyTurn (t : turn l r) (e : share l r) :
    l=w ∧ r=25/26 ∧ r-h=A/w ∧ l*r=24*A := by
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · decide +kernel
  exact False.elim ((by decide +kernel : ¬share (W-A) (1-A/(W-A))) e)

theorem obstruction (f : first x y) (o : orient u v)
    (casesLeft : corner x y u v ∨ (turn l r ∧ share l r)) :
    l=w ∧ (l,r-h)=(w,A/w) := by
  obtain ⟨t,e⟩ := casesLeft.resolve_left (noCorner f o)
  obtain ⟨k,_,j,_⟩ := onlyTurn t e
  exact ⟨k,by rw [k,j]⟩
end Core68
