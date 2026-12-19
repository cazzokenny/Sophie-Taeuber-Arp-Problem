import Plus.StepPanChord
open Poly Junction Peel Few HalfNet 
namespace Pan04
set_option maxHeartbeats 5000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

structure Table (s : Int) (a b c d e : Box) : Prop where
  pos : 0<s
  part : Part s 10 (U s) [a,b,c,d,e]
  bad : ¬ required s 5 [a,b,c,d,e]

theorem Table.noCut (g : Table s a b c d e) : ¬chord s [a,b,c,d,e] :=
  fun u => g.bad (Case.chord ⟨g.pos,by decide,rfl,g.part⟩ u)

structure Tile (s : Int) (p : Box) : Prop where
  pos : 0<s
  ok : p.ok
  inside : 0≤p.a ∧ p.b≤2*s ∧ 0≤p.c ∧ p.d≤s ∧ 0≤p.e ∧ p.f≤2*s
  area : 10*p.area=6*s^2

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
  exact ⟨h.pos,x,by simp only [U] at i;omega,by grind⟩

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

theorem relabel {xs ys : List Box} {r : Box} (g : Part s 10 r xs)
    (f : xs.Perm ys) : Part s 10 r ys := by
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
  ⟨h.pos,relabel h.part f,by
    rintro ⟨w,y,p,z,r⟩
    exact h.bad ⟨w,y,p,f.mem_iff.mpr z,r⟩⟩

def flipBox (s : Int) := HalfNet.M s
theorem Table.rev (h : Table s a b c d e) :
    Table s (flipBox s a) (flipBox s b) (flipBox s c) (flipBox s d) (flipBox s e) := by
  have g : Case s 5 [a,b,c,d,e] := ⟨h.pos,by decide,rfl,h.part⟩
  refine ⟨h.pos,g.mirror.part,?_⟩
  rintro ⟨w,y,p,z,r⟩
  exact h.bad ⟨w,y,liftM (ps:=[a,b,c,d,e]) z r⟩

def reflectDir : Nat → Nat
| 0 => 4
| 1 => 3
| 2 => 2
| 3 => 1
| 4 => 0
| _ => 5

theorem pass (s : Int) (i : Nat) (h : R (reflectDir i) a b) :
    R i (flipBox s a) (flipBox s b) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp only [R,reflectDir,flipBox,HalfNet.M] at *;omega
theorem follow {r : Box} (i : Nat) (x : R i p q) (y : R i q r) (t : Tile s q) : R i p r := by
  have g := t.ok
  match i with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp only [Box.ok,R] at *;omega

end Pan04
