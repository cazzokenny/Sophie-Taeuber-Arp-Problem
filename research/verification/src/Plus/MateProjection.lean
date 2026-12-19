import Plus.MateLocation
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
open Join20
namespace Mate20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}

variable {l : List Box} {P : Nat} {A B E₀ : Rat} {F₁ G₁ : Int → Rat}


theorem unmapPair {α β : Type} {l : List α} {f : α → β} {a b : β}
    (h : [a,b].Sublist (l.map f)) :
    ∃ x y,[x,y].Sublist l ∧ f x=a ∧ f y=b := by
  obtain ⟨r,d,i⟩ := List.sublist_map_iff.mp h
  obtain ⟨x,l1,w,m,n⟩ := List.map_eq_cons_iff.mp i.symm
  obtain ⟨y,l2,v,j,k⟩ := List.map_eq_cons_iff.mp n
  have z : l2=[] := by simpa using k
  rw [w,v,z] at d
  exact ⟨x,y,d,m,j⟩

def sameSize (x y : Rect.Box) := x.w=y.w ∧ x.h=y.h

theorem horizontalMate {l : List Rect.Box} {e : Rect.Box}
    (g : Rect.Square N l) (m : e∈l) (h : e.w=Rect.terminal (N-1)) :
    ∃ a b,[a,b].Sublist l ∧ sameSize a e ∧ sameSize b e := by
  have v := Rect.extremal g m (by rw [h];exact Rect.terminalAtTwo _)
  obtain ⟨d,i,j,k,r⟩ := v
  have y : sameSize d e := ⟨by unfold Rect.Box.w;rw [j,k],r.symm⟩
  rcases i with i|i
  · exact ⟨_,_,i,⟨rfl,rfl⟩,y⟩
  exact ⟨_,_,i,y,⟨rfl,rfl⟩⟩

theorem forcePair {l : List Rect.Box} {e : Rect.Box}
    (g : Rect.Square N l) (m : e∈l)
    (h : e.w=Rect.terminal (N-1) ∨ e.h=Rect.terminal (N-1)) :
    ∃ a b,[a,b].Sublist l ∧ sameSize a e ∧ sameSize b e := by
  rcases h with h|h
  · exact horizontalMate g m h
  obtain ⟨a,b,y,x,z⟩ := horizontalMate g.flip (List.mem_map_of_mem (f:=Rect.Box.flip) m) h
  obtain ⟨r,j,l,u,v⟩ := unmapPair y
  rw [←u] at x;rw [←v] at z
  exact ⟨r,j,l,⟨x.2,x.1⟩,⟨z.2,z.1⟩⟩

theorem outsideTest {e d : Rect.Box}
    (lo : 3≤N) (ratio : p=3*N+2)
    (a : O p e.w⁻¹) (b : O p d.h)
    (f : samePair (W p N*e.w) e.h (W p N*d.w) d.h)
    (pos : 0<e.w) : e.w=d.w := by
  rcases f with ⟨i,_⟩|⟨i,_⟩
  · have j := stretchPositive lo ratio
    exact Two20.mulCancel (show W p N≠0 by grind) (by grind)
  rw [←i] at b
  exact (stretchTest lo ratio pos a b).elim

/-- In the reverse construction of Theorem C equal unordered arm
sides would already require equal horizontal widths. -/
theorem armMatches {l l' : List Rect.Box} {e d : Rect.Box}
    (hp : IsPrime p) (ratio : p=3*N+2) (u : Rect.Square N l) (v : Rect.Square N l')
    (a : e∈l) (b : d∈l')
    (f : samePair (W p N*e.w) e.h (W p N*d.w) d.h) : e.w=d.w := by
  have := u.lower;have j := u.correct _ a;unfold Rect.Box.ok at j
  exact outsideTest this ratio (u.punit a hp (by omega)).2 (v.punit b hp (by omega)).1 f
    (by unfold Rect.Box.w;grind)
end Mate20
