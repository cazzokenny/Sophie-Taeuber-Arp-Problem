import Plus.NarPatch
namespace Strip
open Patch15 Narrow
set_option maxHeartbeats 1900000

/-- Zero counted cuts, after exclusion of a triangular child.
    The list uses a fixed depth-first order with the surviving trapezoid first.
    A diagonal cut retains the common height of the two trapezoids. -/
inductive Free (A : Int) : Cell → List Key → Prop where
  | rect {x y} (l : 0<x) (r : 0<y) (e : x*y=A) : Free A (.box x y) [.box (x+y)]
  | endT {w r} (l : 0<w) (h : w<r) (e : w*(2*r-w)=2*A) : Free A (.trap w r) [.trap w]
  | col {x y z l t} (a : 0<y) (b : Free A (.box x y) l) (c : Free A (.box z y) t) :
      Free A (.box (x+z) y) (l++t)
  | row {x y z l t} (a : 0<x) (b : Free A (.box x y) l) (c : Free A (.box x z) t) :
      Free A (.box x (y+z)) (l++t)
  | diag {x y w r s l t} (h : w=x ∨ w=y)
      (a : Free A (.trap w r) l) (b : Free A (.trap w s) t) : Free A (.box x y) (l++t)
  | leg {w d r l t} (a : 0<w) (c : 0<d)
      (f : Free A (.box w d) l) (g : Free A (.trap w r) t) :
      Free A (.trap w (r+d)) (t++l)

def Law (A : Int) (ts : List Key) : Cell → Prop
  | .box x y => ts.Nodup → x*y=A ∧ ts=[.box (x+y)]
  | .trap w _ => Key.trap w∈ts ∧ (ts.Nodup →
      ts=[.trap w] ∨ ∃d, w*d=A ∧ ts=[.trap w,.box (w+d)])
  | .other _ => True

theorem restriction {A : Int} {ts : List Key} {c : Cell} (g : Free A c ts) : Law A ts c := by
  induction g with
  | rect _ _ e => exact fun _ => ⟨e,rfl⟩
  | endT => exact ⟨List.mem_cons_self,fun _ => .inl rfl⟩
  | col a _ _ i j =>
    intro h
    obtain ⟨b,v⟩ := i (List.nodup_append.mp h).1
    obtain ⟨c,z⟩ := j (List.nodup_append.mp h).2.1
    rw [Int.mul_comm] at b c
    rw [v,z,eqDim a (b.trans c.symm)] at h
    simp at h
  | row a _ _ i j =>
    intro h
    obtain ⟨b,v⟩ := i (List.nodup_append.mp h).1
    obtain ⟨c,z⟩ := j (List.nodup_append.mp h).2.1
    rw [v,z,eqDim a (b.trans c.symm)] at h
    simp at h
  | diag _ _ _ i j =>
    intro h
    exact False.elim ((List.nodup_append.mp h).2.2 _ i.1 _ j.1 rfl)
  | leg a _ _ _ i j =>
    refine ⟨List.mem_append_left _ j.1,?_⟩
    intro h
    obtain ⟨b,v⟩ := i (List.nodup_append.mp h).2.1
    rcases j.2 (List.nodup_append.mp h).1 with z|⟨d,t,e⟩
    · exact .inr ⟨_,b,by rw [v,z];rfl⟩
    rw [v,e,eqDim a (b.trans t.symm)] at h
    simp at h

theorem atMostTwo {A w r : Int} {ts : List Key} (u : Free A (.trap w r) ts) (g : ts.Nodup) :
    ts.length≤2 := by
  rcases (restriction u).2 g with v|⟨d,_,v⟩ <;> rw [v] <;> simp
end Strip
