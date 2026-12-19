import Plus.CutBands
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable (H : Data p s k ps C D)
include H


theorem endShift (y : Int) : V ps s (y+1) s=U ps s y s := by
  have := H.g.side
  rw [slide H (by omega) (by omega),gateZero H (.inr rfl),Int.add_zero]

/-- Count all active horizontal slots above the cut at height y. -/
theorem rowCount (a : -s≤y) (b : y<s) :
    U ps s y s=s+(if C.d≤y then k else 0)-(if D.c≤y then k else 0) := by
  have r := H.g.side;have h := H.cap.pos;have l := bounds H
  have f (i : Int) (u : -s≤i) (v : i<s) :
      U ps s i s=V ps s i s+(if i= -s then s else 0)+
        (if i=C.d then k else 0)-(if i=D.c then k else 0) := by
    have c := totalShift H (x:=s) (by omega) i
    rw [if_neg (by omega),show clip 0 s s=s by unfold clip;omega,
      show clip C.a k s=k by unfold clip;omega,
      show clip (D.b-k) k s=k by unfold clip;omega] at c
    omega
  have i := span (f:=fun n => U ps s n s-(if C.d≤n then k else 0)+(if D.c≤n then k else 0)) a (by
    intro n u v
    dsimp only
    have g := f (n+1) (by omega) (by omega)
    rw [endShift H,if_neg (by omega)] at g
    grind)
  dsimp only at i
  have j := f (-s) (by omega) (by omega)
  rw [(extremes H (x:=s) (by omega)).2] at j
  grind

theorem cutCounts (d : C.d<D.c) :
    high ps s C.d s=s+k ∧ low ps s D.c s=s+k ∧
    topRank ps s C=beforeC ps s C ∧ baseRank ps s k D=beforeD ps s k D := by
  have := bounds H;have := H.cap.pos
  obtain ⟨f,g⟩ := thresholds H (by omega)
  have j := f.eq _ f.left (by omega)
  have h := g.eq _ g.left (by omega)
  have v := rowCount H (y:=C.d) (by omega) (by omega)
  have w := rowCount H (y:=D.c-1) (by omega) (by omega)
  rw [←endShift H,show D.c-1+1=D.c by omega] at w
  refine ⟨?_,?_,?_,?_⟩
  · unfold high;grind
  · unfold low;grind
  · unfold topRank beforeC;unfold clip at j;omega
  · unfold baseRank beforeD;unfold clip at h;omega

theorem removalBands (d : D.c<C.d) (a : topRank ps s C=t) (b : baseRank ps s k D=t) :
    Bands p s k ps C D t (s-k-t) := by
  have := H.g.side;have := H.cap.pos;have := bounds H
  obtain ⟨o,v,_⟩ := regular H
  have := (nearTop H (a:=C.d) (by omega) (by omega) (by omega) (by omega) o).1
  have := (nearBase H (a:=D.c) (by omega) (by omega) (by omega) (by omega) v).1
  have := (thresholds H (by omega)).1.bounds
  unfold topRank at a;unfold baseRank at b
  exact ⟨H,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem insertBands (d : C.d<D.c) (a : topRank ps s C=i) (b : baseRank ps s k D=j)
    (h : (i=t ∧ j=t+E) ∨ (i=t+E ∧ j=t)) (e : 0≤E) :
    Bands p s k ps C D t (s-E-t) := by
  obtain ⟨v,w,_⟩ := cutCounts H d
  obtain ⟨f,g⟩ := thresholds H (by omega)
  have := f.bounds;have := g.bounds
  unfold topRank at a;unfold baseRank at b
  exact ⟨H,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
end Cut20
