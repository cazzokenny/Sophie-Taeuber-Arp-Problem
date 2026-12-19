import Relabel
open Polygon72 Search74 Rename79
namespace Quads83
set_option maxHeartbeats 2400000

theorem eqLen {α : Type} {A B : List α} (nd : A.Nodup) (s : A⊆B)
    (e : A.length=B.length) : A.Perm B := by
  induction A generalizing B with
  | nil =>
    have := List.eq_nil_of_length_eq_zero e.symm
    rw [this]
  | cons x xs ih =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (s List.mem_cons_self)
    rw [List.nodup_cons] at nd
    have y : xs⊆l++r := by
      intro a m
      have v := s (List.mem_cons_of_mem x m)
      simp only [List.mem_append,List.mem_cons] at v ⊢
      have j : a≠x := by rintro rfl;exact nd.1 m
      grind
    have t := ih nd.2 y (by simp at e ⊢;omega)
    exact (List.Perm.cons x t).trans List.perm_middle.symm

abbrev Three := Nat × Nat × Nat
def quad (v : Three) : Word := [8,v.1,v.2.1,v.2.2]
def links (v : Three) : List Arc := [(v.1,v.2.1),(v.2.1,v.2.2)]
def center : Word → Three
  | [8,a,b,c] => (a,b,c)
  | [a,8,b,c] => (b,c,a)
  | [a,b,8,c] => (c,a,b)
  | [a,b,c,8] => (a,b,c)
  | _ => (0,0,0)
def shaped (w : Word) := w.Nodup ∧ w.length=4 ∧ 8∈w

theorem rotate {a b c d : Nat} :
    (edges [b,c,d,a]).Perm (edges [a,b,c,d]) :=
  List.perm_append_singleton (a:=(a,b)) (l:=[(b,c),(c,d),(d,a)])

theorem centered {w : Word} (m : shaped w) :
    (edges w).Perm (edges (quad (center w))) := by
  obtain ⟨nd,sz,t⟩ := m
  match w with
  | [a,b,c,d] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at nd
    rcases t with rfl|rfl|rfl|rfl
    · rfl
    · rw [show center [a,8,c,d]=(c,d,a) by unfold center;split <;> grind]
      exact rotate.symm
    · rw [show center [a,b,8,d]=(d,a,b) by unfold center;split <;> grind]
      exact rotate.symm.trans rotate.symm
    · rw [show center [a,b,c,8]=(a,b,c) by unfold center;split <;> grind]
      exact rotate
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at sz

def next (i : Nat) := (i+1)%8
def arc (i : Nat) := (i,next i)
def circuit := (List.range 8).map arc
def consecutive (a : Nat) : Three := (a,next a,next (next a))

theorem inLinks {w : Word} (h : shaped w) {i : Nat} (b : i<8)
    (u : around w i (next i)) : arc i∈links (center w) := by
  have l := (centered h).mem_iff.mp ((edgeIff _).mpr u)
  have j : next i<8 := Nat.mod_lt _ (by decide)
  simp only [quad,edges,legs,List.mem_cons,List.not_mem_nil] at l
  simp only [arc,links,List.mem_cons,List.not_mem_nil]
  grind

theorem cycleAll {A : MapWords} (n : A.length=4) (q : ∀w∈A,shaped w)
    (cover : ∀i,i<8 → ∃w∈A,around w i (next i)) :
    circuit.Perm ((A.map center).flatMap links) := by
  apply eqLen (by decide)
  · intro e h
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨w,k,t⟩ := cover i (List.mem_range.mp m)
    exact List.mem_flatMap.mpr ⟨center w,List.mem_map_of_mem k,
      inLinks (q w k) (List.mem_range.mp m) t⟩
  have z (L : List Three) : (L.flatMap links).length=2*L.length := by
    induction L with
    | nil => rfl
    | cons a l ih => simp [links] at ih ⊢;omega
  rw [z,List.length_map,n]
  rfl

theorem consecutiveEverywhere {U : List Three} (m : circuit.Perm (U.flatMap links)) :
    U=(U.map Prod.fst).map consecutive := by
  conv => lhs;rw [←List.map_id U]
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨a,b,c⟩ l
  have x := m.symm.subset (List.mem_flatMap.mpr
    (show ∃z∈U,(a,b)∈links z from ⟨_,l,List.mem_cons_self⟩))
  have y := m.symm.subset (List.mem_flatMap.mpr
    (show ∃z∈U,(b,c)∈links z from ⟨_,l,by simp [links]⟩))
  obtain ⟨i,_,e⟩ := List.mem_map.mp x
  obtain ⟨j,_,d⟩ := List.mem_map.mp y
  simp [arc] at e d
  simp only [id_eq,Function.comp_apply,consecutive]
  grind

end Quads83
