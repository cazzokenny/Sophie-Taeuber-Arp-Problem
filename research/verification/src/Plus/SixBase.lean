import Plus.RaySeparator
import Plus.GridTangent

/- A six-tile separation proof, independent of the topology of the junction graph. -/
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 1600000

structure Table (s : Int) (a b c d e f : Box) : Prop where
  pos : 0<s
  part : Part s 6 (hex s) [a,b,c,d,e,f]

structure Tile (s : Int) (p : Box) : Prop where
  pos : 0<s
  ok : p.ok
  inside : -s≤p.a ∧ p.b≤s ∧ -s≤p.c ∧ p.d≤s ∧ -s≤p.e ∧ p.f≤s
  area : p.area=s^2

def R : Nat → Box → Box → Prop
| 0,p,q => p.b ≤ q.a
| 1,p,q => p.f ≤ q.e
| 2,p,q => p.d ≤ q.c
| 3,p,q => q.b ≤ p.a
| 4,p,q => q.f ≤ p.e
| _,p,q => q.d ≤ p.c

def Pair (p q : Box) :=
  R 0 p q ∨ R 1 p q ∨ R 2 p q ∨ R 3 p q ∨ R 4 p q ∨ R 5 p q

variable {s : Int} {a b c d e f p q r : Box}

theorem Table.member (h : Table s a b c d e f) (m : p∈[a,b,c,d,e,f]) : Tile s p := by
  have g := h.part
  have x := g.ok _ m
  have i := coordinates x (subset g m)
  have j := g.areas _ m
  unfold weight at j;norm_cast at j
  exact ⟨h.pos,x,by simp only [hex] at i;omega,by grind⟩

theorem Table.first (h : Table s a b c d e f) : Tile s a := h.member (by simp)
theorem Table.second (h : Table s a b c d e f) : Tile s b := h.member (by simp)
theorem Table.third (h : Table s a b c d e f) : Tile s c := h.member (by simp)
theorem Table.fourth (h : Table s a b c d e f) : Tile s d := h.member (by simp)
theorem Table.fifth (h : Table s a b c d e f) : Tile s e := h.member (by simp)

theorem Table.sixth (h : Table s a b c d e f) : Tile s f := h.member (by simp)

theorem Table.pair (h : Table s a b c d e f) : Pair a b := by
  have uniqueAB := (List.pairwise_cons.mp h.part.unique).1 b (by simp)
  have ne : a≠b := by intro t;rw [t] at uniqueAB;exact uniqueAB (.refl _)
  have l : ∀ t,a.has t → ¬ b.has t := by
    intro t u v
    have k := h.part.cover t
    have w := either (ps:=[a,b,c,d,e,f]) (by simp) (by simp) ne u v
    rw [k] at w;unfold Box.ind at w;grind
  have u := Few.separate h.first.ok h.second.ok l
  simp only [Few.Before,Pair,R] at *
  grind

theorem Table.permute {i j k l m n : Box} (h : Table s a b c d e f)
    (perm : [a,b,c,d,e,f].Perm [i,j,k,l,m,n]) : Table s i j k l m n := by
  have g := h.part
  refine ⟨h.pos,g.valid,fun _ u => g.ok _ (perm.mem_iff.mpr u),
    fun _ u => g.areas _ (perm.mem_iff.mpr u),?_,perm.pairwise g.unique (fun h c => h c.symm)⟩
  intro t
  suffices z : ∀ {xs ys : List Box}, xs.Perm ys → mass t xs=mass t ys by
    exact (z perm).symm.trans (g.cover t)
  intro xs ys v
  induction v with
  | nil => rfl
  | cons x _ ih => rw [mass,mass,ih]
  | swap x y l => simp only [mass];grind
  | trans _ _ ix iy => exact ix.trans iy

theorem Table.rot (h : Table s a b c d e f) :
    Table s (turn a) (turn b) (turn c) (turn d) (turn e) (turn f) := by
  have t := moved rotate h.part
  rw [show turn (hex s)=hex s by simp [hex,turn]] at t
  exact ⟨h.pos,t⟩
theorem Table.mir (h : Table s a b c d e f) :
    Table s (mirror a) (mirror b) (mirror c) (mirror d) (mirror e) (mirror f) := by
  have t := moved reflect h.part
  rw [show mirror (hex s)=hex s by rfl] at t
  exact ⟨h.pos,t⟩

theorem follow (i : Nat) (x : R i p q) (y : R i q r) (t : Tile s q) : R i p r := by
  have g := t.ok
  match i with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp only [Box.ok,R] at *;omega

theorem starting (h : Attainable 6) : ∃ s a b c d e f, Table s a b c d e f := by
  obtain ⟨s,ps,h⟩ := h
  have t := h.count
  match ps with
  | [a,b,c,d,e,f] => exact ⟨s,a,b,c,d,e,f,h.side,whole h⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ => simp at t

end SixTiles
