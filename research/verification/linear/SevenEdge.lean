import Reconstruction
open Poly HalfNet Rebuild77 System75 Search74

namespace Twin89
set_option maxHeartbeats 3000000
variable {s a b : Int}

def mass (s a b : Int) := (s+a+b)^2-(max 0 a)^2-(max 0 b)^2

/-- Across a corner pair, reflection changes (a,b) to (a+b,-b).
The lost triangular caps have squared positive parts as areas. -/
theorem rightArea (h : small s ⟨a,b⟩) :
    (Poly.tight ⟨-s,a,-s,b,-s,s⟩).area=mass s a b := by
  simp only [small,V.z] at h
  simp only [Poly.tight,Box.area,mass]
  grind

theorem leftArea (h : small s ⟨a,b⟩) :
    (Poly.tight ⟨-s,s,b,s,-s,a+b⟩).area=mass s (a+b) (-b) := by
  simp only [small,V.z] at h
  simp only [Poly.tight,Box.area,mass]
  grind

theorem monotone (h : 0<b) : (max 0 a)^2≤(max 0 (a+b))^2 := by
  have p : 0≤max 0 (a+b)-max 0 a := by omega
  have q : 0≤max 0 (a+b)+max 0 a := by omega
  have := Int.mul_nonneg p q
  grind

theorem unequal (l : -s<a) (h : 0<b) :
    mass s (a+b) (-b)<mass s a b := by
  have pos := Int.mul_pos (by omega : 0<s+a) h
  have m := monotone (a:=a) h
  unfold mass
  rw [show max 0 (-b)=0 by omega,show max 0 b=b by omega]
  grind

theorem level (h : small s ⟨a,b⟩) (e : mass s (a+b) (-b)=mass s a b) : b=0 := by
  simp only [small,V.z] at h
  by_cases p : 0<b
  · have := unequal h.1 p
    omega
  by_cases n : b<0
  · have z := unequal (a:=a+b) h.2.2.2.2.1 (b:=-b) (by omega)
    rw [show a+b+-b=a by omega,Int.neg_neg] at z
    omega
  omega

theorem impossible (z : 0<s) (h : small s ⟨a,b⟩)
    (u : 7*(Poly.tight ⟨-s,s,b,s,-s,a+b⟩).area=6*s^2)
    (v : 7*(Poly.tight ⟨-s,a,-s,b,-s,s⟩).area=6*s^2) : False := by
  rw [leftArea h] at u
  rw [rightArea h] at v
  have := level h (by omega)
  subst b
  simp only [small,V.z] at h
  by_cases t : a≤0
  · have w : 7*(s+a)^2=6*s^2 := by
      rw [mass,show max 0 a=0 by omega] at v
      simpa using v
    exact Floor69.shortMass (k:=7) (m:=1) (by unfold Floor69.Range;decide)
      z (t:=s+a) (by omega) (by omega) (by simpa using w)
  have j := Int.mul_pos z (by omega : 0<a)
  have p := Int.mul_pos z z
  rw [mass,show max 0 a=a by omega,show max (0:Int) 0=0 by rfl] at v
  clear u h
  grind

#print axioms impossible
end Twin89
