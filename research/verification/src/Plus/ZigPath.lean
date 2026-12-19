import Plus.ZigBound
open Poly Peel
namespace Zig
set_option maxHeartbeats 1400000
structure Path (p n : Nat) (x V : Nat → Rat) : Prop where
  valid : ∀ i, i≤n → 0<x i ∧ x i<1 ∧ 0<V i
  dec : ∀ i j, i<j → j≤n → x j<x i
  step : ∀ i, i≤n → ∃ a b : Nat, 0<a ∧ 0<b ∧ Step p (x i) (x (i-1)) (x (min (i+1) n)) (V i) a b
  height : V 0+V n+x 0-x n≤1

variable {p n s : Nat} {x V : Nat → Rat} {A : Nat → Int}
theorem Path.turn (w : Path p n x V) :
    Path p n (flip x n) (fun i => V (n-i)) := by
  constructor
  · intro i _
    obtain ⟨a,b,z⟩ := w.valid (n-i) (by omega)
    unfold flip;grind
  · intro i j h k
    have := w.dec (n-j) (n-i) (by omega) (by omega)
    unfold flip;grind
  · intro i k
    obtain ⟨a,b,u,v,e,f⟩ := w.step (n-i) (by omega)
    refine ⟨b,a,v,u,?_⟩
    unfold Step flip
    rw [show n-(i-1)=min (n-i+1) n by omega,show n-min (i+1) n=n-i-1 by omega]
    grind
  · have h := w.height;simp only [flip,Nat.sub_zero,Nat.sub_self];grind

theorem Path.modular (hp : IsPrime p) (w : Path p n x V) (m : Scaled x n s A) : rule s A := by
  intro j
  by_cases l : j+1≤n
  · obtain ⟨a,b,_,_,e⟩ := w.step (j+1) l
    exact e.modular hp (m.atI l) (m.atI (by omega)) (m.grid (j+2))
  have h (i : Nat) (t : n≤i) : A i=A n := by
    have k := m.flat i;rw [Nat.min_eq_right t] at k;exact k.symm
  rw [h j (by omega),h (j+1) (by omega),h (j+2) (by omega)]
  exact ⟨0,by grind⟩

theorem Path.start (hp : IsPrime p) (big : 11≤p) (hn : 1≤n)
    (w : Path p n x V) (m : Scaled x n s A) :
    (p∣s → 1≤2*V 0) ∧
    (¬p∣s → 1<2*(x 0-x 1) ∧ 2∣s ∧ 2∣A 0 ∧ ¬2∣A 1) := by
  obtain ⟨i,j,_,u,e⟩ := w.step 0 (by omega)
  rw [show min (0+1) n=1 by omega] at e
  exact endpoint hp big hn m e u (w.valid 0 (by omega)).2.1 (w.valid 1 hn).1
    (w.dec 0 1 (by decide) hn) (w.modular hp m)

/-- Rational abscissae, positive weights and the area equations already
suffice if the two vertical ends and total diagonal rise fit in unit height. -/
theorem noPath (hp : IsPrime p) (big : 11≤p) (hn : 1≤n) (w : Path p n x V) : False := by
  obtain ⟨s,A,z⟩ := scales x n
  have u := w.start hp big hn z
  have v := w.turn.start hp big hn z.flipGrid
  have l := w.height
  have h := w.dec 0 n hn (by omega)
  by_cases d : p∣s
  · have a := u.1 d
    have b := v.1 d
    simp only [Nat.sub_zero] at b;grind
  obtain ⟨a,even,_,odd⟩ := u.2 d
  obtain ⟨b,_,q,_⟩ := v.2 d
  simp only [flip,Nat.sub_zero] at b q
  by_cases k : n=1
  · rw [k] at q;omega
  have y : x (n-1)≤x 1 := by
    by_cases t : n-1=1
    · rw [t];grind
    exact Rat.le_of_lt (w.dec 1 (n-1) (by omega) (by omega))
  have z0 := (w.valid 0 (by omega)).2.2
  have z1 := (w.valid n (by omega)).2.2
  grind
#print axioms noPath
end Zig
