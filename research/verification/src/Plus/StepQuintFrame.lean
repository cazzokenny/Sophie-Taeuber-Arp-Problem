import Plus.StepArmResult
import Plus.GridTangent
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 3000000
variable {s : Int} {a b c d e p q : Box}

/-- The five-piece parent has spans 15/17 and 1 after division by s. -/
def span (s : Int) := 15*s / 17

structure Table (s : Int) (a b c d e : Box) : Prop where
  pos : 0<s
  wide : 17*span s=15*s
  part : Part s 17 (tile (span s) s 0) [a,b,c,d,e]

structure Tile (s : Int) (p : Box) : Prop where
  pos : 0<s
  ok : p.ok
  inside : 0≤p.a ∧ 17*p.b≤15*s ∧ 0≤p.c ∧ p.d≤s ∧ 0≤p.e ∧ 17*p.f≤32*s
  area : 17*p.area=6*s^2

def R : Nat → Box → Box → Prop
| 0,p,q => p.b ≤ q.a
| 1,p,q => p.f ≤ q.e
| 2,p,q => p.d ≤ q.c
| 3,p,q => q.b ≤ p.a
| 4,p,q => q.f ≤ p.e
| _,p,q => q.d ≤ p.c

def Pair (p q : Box) :=
  R 0 p q ∨ R 1 p q ∨ R 2 p q ∨ R 3 p q ∨ R 4 p q ∨ R 5 p q



theorem Table.member (h : Table s a b c d e) (m : p∈[a,b,c,d,e]) : Tile s p := by
  have g := h.part
  have x := g.ok _ m
  have i := coordinates x (subset g m)
  have j := g.areas _ m
  unfold weight at j;norm_cast at j
  exact ⟨h.pos,x,by have := h.wide;simp only [tile] at i;omega,by grind⟩

theorem Table.first (h : Table s a b c d e) : Tile s a := h.member (by simp)
theorem Table.second (h : Table s a b c d e) : Tile s b := h.member (by simp)
theorem Table.third (h : Table s a b c d e) : Tile s c := h.member (by simp)
theorem Table.fourth (h : Table s a b c d e) : Tile s d := h.member (by simp)
theorem Table.fifth (h : Table s a b c d e) : Tile s e := h.member (by simp)

theorem Table.pair (h : Table s a b c d e) : Pair a b := by
  have f := (List.pairwise_cons.mp h.part.unique).1 b (by simp)
  have ne : a≠b := by intro t;rw [t] at f;exact f (.refl _)
  have l : ∀ t,a.has t → ¬ b.has t := by
    intro t u v
    have k := h.part.cover t
    have w := either (ps:=[a,b,c,d,e]) (by simp) (by simp) ne u v
    rw [k] at w;unfold Box.ind at w;grind
  have u := Few.separate h.first.ok h.second.ok l
  simp only [Few.Before,Pair,R] at *
  grind

theorem relabel {xs ys : List Box} {r : Box} (g : Part s 17 r xs)
    (f : xs.Perm ys) : Part s 17 r ys := by
  refine ⟨g.valid,fun _ u => g.ok _ (f.mem_iff.mpr u),
    fun _ u => g.areas _ (f.mem_iff.mpr u),?_,f.pairwise g.unique (fun h c => h c.symm)⟩
  intro t
  suffices z : ∀ {l m : List Box}, l.Perm m → mass t l=mass t m by
    exact (z f).symm.trans (g.cover t)
  intro l m v
  induction v with
  | nil => rfl
  | cons x _ ih => rw [mass,mass,ih]
  | swap x y l => simp only [mass];grind
  | trans _ _ ix iy => exact ix.trans iy

theorem Table.permute {i j k l m : Box} (h : Table s a b c d e)
    (f : [a,b,c,d,e].Perm [i,j,k,l,m]) : Table s i j k l m :=
  ⟨h.pos,h.wide,relabel h.part f⟩

def flipBox (s : Int) := Arm05.half (span s) s
theorem Table.rev (h : Table s a b c d e) :
    Table s (flipBox s a) (flipBox s b) (flipBox s c) (flipBox s d) (flipBox s e) :=
  ⟨h.pos,h.wide,Arm05.rotated h.part⟩

theorem pass (s : Int) (i : Nat) (h : R i a b) :
    R i (flipBox s b) (flipBox s a) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp only [R,flipBox,Arm05.half,move,turn] at *;omega
theorem follow {r : Box} (i : Nat) (x : R i p q) (y : R i q r) (t : Tile s q) : R i p r := by
  have g := t.ok
  match i with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp only [Box.ok,R] at *;omega

end Quint05
