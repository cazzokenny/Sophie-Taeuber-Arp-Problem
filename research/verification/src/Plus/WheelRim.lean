import Plus.WheelConjugate
namespace Wheel12
open Peel
set_option maxHeartbeats 1400000
variable {n m i : Nat} {u : Nat → Rat}

def centre (m i : Nat) := mass (m+m)*level 1 m i
def rimModel (m : Nat) := reciprocal (centre m)
theorem Rim.start (q : Rim n u) (p : 0<n) : integrate u 0=mass n := by
  have t := q.dual.pairing p;rw [q.ends] at t;grind

theorem Rim.spokes (q : Rim n u) (p : 0<n) : Cycle n 1 (integrate u) :=
  q.dual.spoke (by rw [q.start p];have := massPos p;grind)

theorem rimExample (h : 0<m) : Rim (m+m) (rimModel m) := by
  have d := (levelCycle (by decide : (0:Rat)<1) m).dual
  apply d.rim (by omega)
  rw [level];grind

theorem rimCriterion (p : 0<n) : (∃ u, Rim n u) ↔ n%2=0 := by
  constructor
  · rintro ⟨u,s⟩; exact ((s.spokes p).forced p oddOne).1
  · intro h;rw [show n=n/2+n/2 by omega];exact ⟨_,rimExample (m:=n/2) (by omega)⟩

theorem Rim.centreValue (q : Rim (m+m) u) (p : 0<m) (h : i≤m+m) :
    integrate u i = centre m i := by
  have h' : 0<m+m := by omega
  rw [(q.spokes h').canonical (by decide) oddOne p h,q.start h'];rfl

theorem rimUnique (q : Rim (m+m) u) (p : 0<m) (h : i<m+m) :
    u i=rimModel m i := by
  have a := q.dual.run i h
  rw [q.centreValue p (show i+1≤m+m by omega),q.centreValue p (show i≤m+m by omega)] at a
  apply Eq.symm;apply asInv;rw [Rat.mul_comm];exact a

theorem rimMirror (q : Rim (m+m) u) (p : 0<m) {j : Nat} (h : i+j+1=m+m) :
    u i= -u j := by
  have a := q.dual.run i (by omega);have b := q.dual.run j (by omega)
  have t : ∀ i j, i+j=m+m → integrate u i=integrate u j := by
    intro i j v
    rw [q.centreValue p (show i≤m+m by omega),q.centreValue p (show j≤m+m by omega)]
    unfold centre;rw [mirrored (by decide) v]
  rw [t (i+1) j (by omega),t i (j+1) (by omega)] at a;grind

/-- Indices 0 to n-1 correspond to rim edges in the spoke problem
and to spokes in the rim problem. The next n-1 are their counterparts. -/
def spokeDrop (n : Nat) (x : Nat → Rat) (e : Nat) :=
  if e<n then x (e+1)-x e else x (e-n+1)
def rimDrop (n : Nat) (u : Nat → Rat) (e : Nat) :=
  if e<n then u e else u (e-n+1)-u (e-n)

theorem reciprocalDrops (q : Rim (m+m) u) (p : 0<m) {e : Nat} (h : e+1<(m+m)+(m+m)) :
    mass (m+m)*spokeDrop (m+m) (level 1 m) e * rimDrop (m+m) u e=1 := by
  unfold spokeDrop rimDrop
  by_cases l : e<m+m
  · rw [if_pos l, if_pos l]
    have a := q.dual.run e l
    rw [q.centreValue p (show e+1≤m+m by omega),q.centreValue p (show e≤m+m by omega)] at a
    unfold centre at a;grind
  · rw [if_neg l, if_neg l]
    have a := q.dual.cross (e-(m+m)) (by omega)
    rw [q.centreValue p (show e-(m+m)+1≤m+m by omega)] at a;exact a
end Wheel12
