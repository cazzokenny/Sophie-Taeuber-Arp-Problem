import Plus.ZigPath
open Poly Peel
namespace Zig
set_option maxHeartbeats 1500000

/-- The horizontal extensions at the two ends of a diagonal. -/
def left (a c y V : Int) : Box := ⟨0,a,y,y+V+a-c,y,y+V+a⟩
def right (s a b y V : Int) : Box := ⟨a,s,y+a-b,y+V,y+a,y+V+s⟩

theorem pieces {s a b c y V : Int} (lc : 0<c) (ca : c≤a) (ab : a≤b)
    (bs : b<s) (v : 0<V) :
    (left a c y V).ok ∧ (right s a b y V).ok ∧
    (left a c y V).area=2*a*V+a^2-c^2 ∧
    (right s a b y V).area=2*(s-a)*V+(s-a)^2-(s-b)^2 := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Box.ok,left];omega
  · simp only [Box.ok,right];omega
  all_goals simp only [Box.area,left,right];grind

structure Layout (s h : Int) (p n : Nat) (a y V : Nat → Int) : Prop where
  sides : 0<h ∧ h≤s
  inside : ∀ i,i≤n → 0<a i ∧ a i<s ∧ 0<V i
  diagonal : ∀ i,i<n → a (i+1)<a i ∧ y (i+1)=y i+V i+a i-a (i+1)
  start : y 0=0
  finish : y n+V n=h
  weights : ∀ i,i≤n → ∃ l r : Nat, 0<l ∧ 0<r ∧
    Junction.weight s p l (left (a i) (a (min (i+1) n)) (y i) (V i)) ∧
    Junction.weight s p r (right s (a i) (a (i-1)) (y i) (V i))

variable {s h : Int} {p n : Nat} {a y V : Nat → Int}
theorem Layout.monotone (z : Layout s h p n a y V) (i j : Nat) (l : i<j) (b : j≤n) :
    a j<a i ∧ y i+V i+a i≤y j+a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have t := z.diagonal j (by omega)
    have q := (z.inside j (by omega)).2.2
    by_cases k : i=j
    · subst i;omega
    have := ih (by omega) (by omega)
    omega

def unit (s i : Int) := (i:Rat)/s
theorem unitEq (b : 0<s) (i : Int) : unit s i*s=(i:Rat) :=
  Rat.div_mul_cancel (by have := castPos b;grind)
theorem scaledStep {a b c y v : Int} {i j : Nat} (S : 0<s)
    (lc : 0<c) (ca : c≤a) (ab : a≤b) (bs : b<s) (pv : 0<v)
    (w : Junction.weight s p i (left a c y v))
    (r : Junction.weight s p j (right s a b y v)) :
    Step p (unit s a) (unit s b) (unit s c) (unit s v) i j := by
  obtain ⟨_,_,u,k⟩ := pieces (y:=y) lc ca ab bs pv
  unfold Junction.weight at w r
  rw [u] at w;rw [k] at r
  have a1 := congrArg (fun t : Int => (t:Rat)) w
  have b1 := congrArg (fun t : Int => (t:Rat)) r
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_sub,Rat.intCast_ofNat,
    Rat.intCast_natCast] at a1 b1
  rw [←unitEq S a,←unitEq S c,←unitEq S v] at a1
  rw [←unitEq S a,←unitEq S b,←unitEq S v] at b1
  have z := Rat.mul_pos (castPos S) (castPos S)
  exact ⟨canc z (by grind),canc z (by grind)⟩

theorem Layout.path (hn : 1≤n) (z : Layout s h p n a y V) :
    Path p n (fun i => unit s (a i)) (fun i => unit s (V i)) := by
  have w := z.sides
  have S : 0<s := by omega
  have P := castPos S
  constructor
  · intro i g
    obtain ⟨u,l,t⟩ := z.inside i g
    have l1 := Rat.intCast_lt_intCast.mpr l
    have u1 := castPos u;have t1 := castPos t
    exact ⟨small P (by rw [unitEq S];grind),small P (by rw [unitEq S];grind),
      small P (by rw [unitEq S];grind)⟩
  · intro i j l k
    apply small P
    rw [unitEq S,unitEq S];exact Rat.intCast_lt_intCast.mpr (z.monotone i j l k).1
  · intro i l
    obtain ⟨u,v,m,k,w1,w2⟩ := z.weights i l
    have b1 := z.inside (i-1) (by omega)
    have c1 := z.inside (min (i+1) n) (by omega)
    have d : a (min (i+1) n)≤a i := by
      by_cases e : i=n
      · rw [Nat.min_eq_right (by omega),e];exact Int.le_refl _
      rw [Nat.min_eq_left (by omega)];exact Int.le_of_lt (z.diagonal i (by omega)).1
    have b : a i≤a (i-1) := by
      by_cases e : i=0
      · subst i;exact Int.le_refl _
      exact Int.le_of_lt (z.monotone (i-1) i (by omega) l).1
    exact ⟨u,v,m,k,scaledStep S c1.1 d b b1.2.1 (z.inside i l).2.2 w1 w2⟩
  · have f := z.monotone 0 n hn (by omega)
    have := z.start;have := z.finish
    have k := Rat.intCast_le_intCast.mpr (show V 0+V n+a 0-a n≤s by omega)
    simp only [Rat.intCast_sub,Rat.intCast_add] at k
    rw [←unitEq S (V 0),←unitEq S (V n),←unitEq S (a 0),←unitEq S (a n)] at k
    exact Rat.le_of_mul_le_mul_right (by grind) P

theorem zigzag (hp : IsPrime p) (big : 11≤p) (hn : 1≤n) :
    ¬Layout s h p n a y V := fun z => noPath hp big hn (z.path hn)
#print axioms zigzag
end Zig
