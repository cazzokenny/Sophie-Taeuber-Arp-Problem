import Plus.StepQuadOrigin
import Plus.StepQuintNames
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 3000000
variable {s : Int} {a b c d e p q : Box}

def Direct (p q : Box) := R 0 p q ∨ R 1 p q ∨ R 2 p q
structure Ends (s : Int) (a b c d e : Box) : Prop where
  table : Table s a b c d e
  lo : a.a=0 ∧ a.c=0 ∧ a.e=0
  hi : e.b=span s ∧ e.d=s ∧ e.f=span s+s

theorem low (i : a.a=0 ∧ a.c=0 ∧ a.e=0)
    (v : Tile s b) (x : Pair a b) : Direct a b := by
  have j := v.inside;have k := v.ok
  simp only [Pair,Direct,R,Box.ok] at *;omega

theorem high (w : 17*span s=15*s) (i : e.b=span s ∧ e.d=s ∧ e.f=span s+s)
    (v : Tile s a) (x : Pair a e) : Direct a e := by
  have j := v.inside;have k := v.ok
  simp only [Pair,Direct,R,Box.ok] at *;omega

theorem corners {w : Int} {ps : List Box} (z : 0<s) (u : 17*w=15*s)
    (g : Part s 17 (tile w s 0) ps) (n : ps.length=5) :
    ∃ a b c d e, Ends s a b c d e := by
  have h : 0<w := by omega
  have l : w=span s := by unfold span;omega
  obtain ⟨a,i,A⟩ := (Quad05.webOf g).cover ⟨0,0,0,by decide,by decide⟩
    (by simp only [tile,Box.has];omega)
  obtain ⟨e,j,E⟩ := (Quad05.webOf g).cover ⟨w-1,s-1,w+s-1,by omega,by omega⟩
    (by simp only [tile,Box.has];omega)
  have a0 := coordinates (g.ok a i) (subset g i)
  have e0 := coordinates (g.ok e j) (subset g j)
  simp only [tile,Box.has] at a0 e0 A E
  have ne : e≠a := by
    intro r
    have f := Quad05.proper g z (by omega) i
    subst e;apply f;cases a;simp only [tile,Box.mk.injEq] at *;omega
  have v := List.perm_cons_erase i
  have r := List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr j)
  have m := v.trans (List.Perm.cons _ r)
  generalize (ps.erase a).erase e=t at m
  have len := m.length_eq
  match t with
  | [b,c,d] =>
    have f : ps.Perm [a,b,c,d,e] :=
      m.trans (.cons a (List.perm_middle (l₁:=[b,c,d]) (l₂:=[]) (a:=e)).symm)
    subst w
    exact ⟨a,b,c,d,e,⟨z,u,relabel g f⟩,by omega,by omega⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [n] at len

theorem splitA (h : Direct a b)
    (i : R 0 a b → False) (j : R 1 a b → False) (k : R 2 a b → False) : False :=
  h.elim i (fun e => e.elim j k)
theorem splitB (h : Pair a b)
    (i : R 0 a b → False) (j : R 1 a b → False) (k : R 2 a b → False)
    (l : R 3 a b → False) (m : R 4 a b → False) (n : R 5 a b → False) : False := by
  rcases h with t|t|t|t|t|t
  · exact i t
  · exact j t
  · exact k t
  · exact l t
  · exact m t
  exact n t

end Quint05
