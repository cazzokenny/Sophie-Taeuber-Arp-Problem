import Plus.NarActual
import Plus.NarEight
namespace Lattice15
open Poly Patch15 Narrow
set_option maxHeartbeats 2000000
variable {d : Row} {A w r : Int} {ts : List Key}

theorem actual139 (h : d∈rows) : ∃N, Actual d N := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,exactBox start0 cuts0 (allDifferent different0)⟩
  · exact ⟨_,exactBox start1 cuts1 (allDifferent different1)⟩
  · exact ⟨_,exactBox start2 cuts2 (allDifferent different2)⟩
  · exact ⟨_,exactBox start3 cuts3 (allDifferent different3)⟩
  · exact ⟨_,exactBox start4 cuts4 (allDifferent different4)⟩
  · exact ⟨_,exactBox start5 cuts5 (allDifferent different5)⟩
  · exact ⟨_,exactBox start6 cuts6 (allDifferent different6)⟩
  · exact ⟨_,exactBox start7 cuts7 (allDifferent different7)⟩

theorem realSector (g : Sector A w r ts) :
    Real A (trap 0 0 w r) ts := by
  cases g with
  | @leg b t x v e l =>
    have h := l.size
    subst w
    obtain ⟨p,u,a,y⟩ := realBox l 0 0
    obtain ⟨i,j,k⟩ := trapezoid 0 b.y h.1 v
    refine ⟨_,close v h.1 h.2.1 u,?_,?_⟩
    · intro q m
      rcases List.mem_append.mp m with t|t
      · exact a q t
      rw [List.mem_singleton.mp t]
      exact ⟨i,j.trans e,fun _ n => by rw [k] at n;contradiction⟩
    rw [List.map_append,List.map_singleton,k]
    exact (y.append_right _).trans List.perm_append_comm

/-- Zero counted cuts in the shape trace, and an actual solution with
    exactly one extra copy at the indicated factorial scale. -/
theorem almost (h : d∈rows) :
    OnGrid d (Strip.scale d) ∧ ∃ w b A ps ts u,
      Inputs d (Strip.scale d) w b A ∧
      Arm14.Cut (trap 0 0 w b) ps ∧ Covers (trap 0 0 w b) ps ∧
      (∀p∈ps, Sound A p) ∧ Strip.Free A (.trap w b) (ts++[Key.box u]) ∧
      (ps.map label).Perm (ts++[Key.box u]) ∧
      (ts.length:Int)+1=d.k ∧ ts.Nodup ∧ Key.box u∈ts := by
  obtain ⟨g,w,b,A,e,ks,v,q,n,r,f,t⟩ := Strip.sharp h
  obtain ⟨ps,l,k,p⟩ := realSector t
  exact ⟨g,w,b,A,ps,ks,v,e,l,l.complete,k,f,p,q,n,r⟩
end Lattice15
