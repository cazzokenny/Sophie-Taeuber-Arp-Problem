import Poly.Cells
open Poly
namespace HalfNet
set_option maxHeartbeats 1700000

structure V where
  x : Int
  y : Int
deriving DecidableEq
def V.z (v : V) := v.x+v.y
def interior (s : Int) (v : V) := 0<v.x ∧ 0<v.y ∧ v.y<s ∧ v.z<2*s
def domain (s : Int) (t : Cell) := 0≤t.x ∧ 0≤t.y ∧ t.y<s ∧ t.z<2*s
def touch (p : Box) (v : V) :=
  p.a≤v.x ∧ v.x≤p.b ∧ p.c≤v.y ∧ v.y≤p.d ∧ p.e≤v.z ∧ v.z≤p.f
def split (p q : Box) := p.b≤q.a ∨ q.b≤p.a ∨ p.d≤q.c ∨ q.d≤p.c ∨ p.f≤q.e ∨ q.f≤p.e
def bounds (s : Int) (p : Box) := 0≤p.a ∧ 0≤p.c ∧ p.d≤s ∧ p.f≤2*s
/-- Two windows share all local constraints and the junction-count argument. -/
def inWin (s : Int) : Bool → Cell → Prop
  | false => domain s
  | true => (hex s).has
def deep (s : Int) : Bool → V → Prop
  | false => interior s
  | true => fun v => -s<v.x ∧ v.x<s ∧ -s<v.y ∧ v.y<s ∧ -s<v.z ∧ v.z<s
def withinWin (s : Int) : Bool → Box → Prop
  | false => bounds s
  | true => fun p => -s≤p.a ∧ p.b≤s ∧ -s≤p.c ∧ p.d≤s ∧ -s≤p.e ∧ p.f≤s
structure Mesh (s : Int) (wide : Bool) (ps : List Box) : Prop where
  size : ps.length≤4
  pos : 0<s
  ok : ∀ p∈ps,p.ok
  inside : ∀ p∈ps,withinWin s wide p
  sep : ∀ p∈ps, ∀ q∈ps,p≠q → split p q
  cover : ∀ t,inWin s wide t → ∃ p ∈ ps,p.has t
  nonsquare : ps.length=4 → ∀ p∈ps,∀ u : Int, p.area≠u^2

abbrev Board (s : Int) (ps : List Box) := Mesh s false ps

def here (ps : List Box) (v : V) (p : Box) := p∈ps ∧ touch p v
def joint (ps : List Box) (v : V) :=
  ∃ a b c, here ps v a ∧ here ps v b ∧ here ps v c ∧ a≠b ∧ a≠c ∧ b≠c

inductive D | E | N | L | W | S | R
deriving DecidableEq, Repr
open D
def nxt : D → D
  | E => N | N => L | L => W | W => S | S => R | R => E
def rev : D → D
  | E => W | N => S | L => R | W => E | S => N | R => L
def A (v : V) : D → Cell
  | E => ⟨v.x,v.y,v.x+v.y,by omega,by omega⟩
  | N => ⟨v.x-1,v.y,v.x+v.y,by omega,by omega⟩
  | L => ⟨v.x-1,v.y,v.x+v.y-1,by omega,by omega⟩
  | W => ⟨v.x-1,v.y-1,v.x+v.y-1,by omega,by omega⟩
  | S => ⟨v.x,v.y-1,v.x+v.y-1,by omega,by omega⟩
  | R => ⟨v.x,v.y-1,v.x+v.y,by omega,by omega⟩
def B (v : V) (d : D) := A v (nxt (nxt (rev d)))
def both (p : Box) (v : V) (d : D) := p.has (A v d) ∧ p.has (B v d)
def ray (ps : List Box) (v : V) (d : D) := ∀ p∈ps, ¬ both p v d
def stopAt (v : V) (d : D) (p : Box) := match d with
  | E => v.y≤p.c ∨ p.d≤v.y ∨ p.b≤v.x ∨ p.f≤v.z
  | W => v.y≤p.c ∨ p.d≤v.y ∨ v.x≤p.a ∨ v.z≤p.e
  | N => v.x≤p.a ∨ p.b≤v.x ∨ p.d≤v.y ∨ p.f≤v.z
  | S => v.x≤p.a ∨ p.b≤v.x ∨ v.y≤p.c ∨ v.z≤p.e
  | L => v.z≤p.e ∨ p.f≤v.z ∨ v.x≤p.a ∨ p.d≤v.y
  | R => v.z≤p.e ∨ p.f≤v.z ∨ p.b≤v.x ∨ v.y≤p.c
def runs (ps : List Box) (v : V) (d : D) := ∀ p∈ps,stopAt v d p
def toward (v : V) (d : D) (w : V) := match d with
  | E => v.y=w.y ∧ v.x<w.x
  | W => v.y=w.y ∧ w.x<v.x
  | N => v.x=w.x ∧ v.y<w.y
  | S => v.x=w.x ∧ w.y<v.y
  | L => v.z=w.z ∧ w.x<v.x
  | R => v.z=w.z ∧ v.x<w.x

variable {s : Int} {ps : List Box} {v w : V} {p q : Box} {d : D}
theorem covered (h : interior s v) (d : D) : domain s (A v d) ∧ domain s (B v d) := by
  cases d <;> simp only [domain,interior,A,B,nxt,rev,V.z] at * <;> omega
theorem inWinBoth {wide : Bool} (h : deep s wide v) (d : D) :
    inWin s wide (A v d) ∧ inWin s wide (B v d) := by
  cases wide
  · exact covered h d
  cases d <;> simp only [inWin,deep,Box.has,hex,A,B,nxt,rev,V.z] at * <;> omega

theorem atEnd (d : D) (e : p.has (A v d)) : touch p v := by
  cases d <;> simp only [Box.has,touch,A,V.z] at * <;> omega
theorem away (h : toward v d w) : v≠w := by
  intro a;subst w;cases d <;> simp [toward] at h
theorem unique {wide : Bool} (b : Mesh s wide ps) (x : p∈ps) (y : q∈ps) {t : Cell}
    (l : p.has t) (r : q.has t) : p=q := by
  by_cases e : p=q
  · exact e
  have := b.sep _ x _ y e
  unfold split at this;unfold Box.has at l r;omega
end HalfNet
