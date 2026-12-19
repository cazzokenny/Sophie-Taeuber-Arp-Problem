import Plus.Work69Boundary
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem Trace.symm (h : Trace s ps v w) : Trace s ps w v :=
  fun F u _ m _ n a b => (h F u _ n _ m b a).symm

theorem line (g : Division (hex s) ps) (t : 0<s)
    {a : Int} (l : 0≤a) (r : a≤s) : Trace s ps ⟨0,-s⟩ ⟨a,-s⟩ := by
  apply Rim69.advance (P:=fun i => Trace s ps ⟨0,-s⟩ ⟨i,-s⟩) l (base g (by omega) (by omega) t)
  intro i b h ih F u p m q n x y
  obtain ⟨z,j,f⟩ := g.get (t:=A ⟨i-1,-s⟩ E) (by simp only [A,Box.has,hex];omega)
  have v := atEnd E f
  have w : touch z ⟨i,-s⟩ := by simp only [touch,Box.has,A,V.z] at f ⊢;omega
  exact (ih F u p m z j x v).trans (base g (by omega) (by omega) t F u z j q n w y)

def Home (s : Int) (ps : List Box) (v : V) := Trace s ps ⟨0,-s⟩ v

theorem homeTurn (g : Division (hex s) ps) (t : 0<s)
    (h : Home s (ps.map turn) (spin v)) : Home s ps v := by
  have a := Floor69.turnDivision g
  obtain ⟨p,m,z⟩ := a.get (t:=A ⟨0,-s⟩ E) (by simp only [A,Box.has,hex];omega)
  apply Trace.unwind
  rw [show spin ⟨0,-s⟩=⟨s,-s⟩ by simp [spin]]
  exact (line a t (Int.le_of_lt t) (Int.le_refl _)).symm.join h m (atEnd E z)

theorem homeBase (g : Division (hex s) ps) (t : 0<s)
    (h : touch (hex s) v) (x : v.y= -s) : Home s ps v := by
  cases v
  simp only [touch,hex,V.z] at h x
  subst_vars
  exact line g t (by omega) (by omega)

theorem spinTouch (h : touch (hex s) v) : touch (hex s) (spin v) := by
  simp only [touch,hex,spin,V.z] at h ⊢;omega

theorem alongRim (g : Division (hex s) ps) (t : 0<s)
    (l : touch (hex s) v) (u : ¬Deep (hex s) v) : Home s ps v := by
  have a : v.y= -s ∨ v.z= -s ∨ v.x= -s ∨ v.y=s ∨ v.z=s ∨ v.x=s := by
    simp only [touch,Deep,hex] at l u;omega
  have r {ps : List Box} (g : Division (hex s) ps) := Floor69.turnDivision g
  rcases a with a|a|a|a|a|a
  · exact homeBase g t l a
  · exact homeTurn g t (homeBase (r g) t (spinTouch l) a)
  · apply homeTurn g t;apply homeTurn (r g) t
    exact homeBase (r (r g)) t (spinTouch (spinTouch l)) (by simp only [spin];omega)
  · apply homeTurn g t;apply homeTurn (r g) t;apply homeTurn (r (r g)) t
    exact homeBase (r (r (r g))) t (spinTouch (spinTouch (spinTouch l))) (by simp only [spin];omega)
  · apply homeTurn g t;apply homeTurn (r g) t;apply homeTurn (r (r g)) t
    apply homeTurn (r (r (r g))) t
    exact homeBase (r (r (r (r g)))) t (spinTouch (spinTouch (spinTouch (spinTouch l))))
      (by unfold V.z at a;simp only [spin];omega)
  apply homeTurn g t;apply homeTurn (r g) t;apply homeTurn (r (r g)) t
  apply homeTurn (r (r (r g))) t;apply homeTurn (r (r (r (r g)))) t
  exact homeBase (r (r (r (r (r g))))) t (spinTouch (spinTouch (spinTouch (spinTouch (spinTouch l)))))
    (by simp only [spin];omega)

end Dual69
