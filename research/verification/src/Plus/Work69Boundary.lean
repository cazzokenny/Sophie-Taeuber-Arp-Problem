import Plus.Work69Predecessor
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

variable {F : Box → Prop}

/-- A property that agrees across every spoke. -/
def Coherent (s : Int) (ps : List Box) (F : Box → Prop) :=
  ∀p∈ps,∀q∈ps,Next s p q → (F p ↔ F q)

theorem Coherent.agree (u : Coherent s ps F) (m : p∈ps) (n : q∈ps)
    (a : ¬Deep (hex s) v) (t : Flanks p q v d) : F p ↔ F q := by
  by_cases k : p=q
  · rw [k]
  exact u _ m _ n ⟨k,v,d,a,t⟩

theorem Coherent.rotate (u : Coherent s ps F) :
    Coherent s (ps.map turn) (fun p => F (unturn p)) := by
  intro x mx y ny h
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp mx
  obtain ⟨q,n,rfl⟩ := List.mem_map.mp ny
  obtain ⟨_,v,d,a,b⟩ := h
  simp only [cancel]
  have z := (rotated p (undo v) (prev d)).1
  have t := (rotated q (undo v) (prev d)).2
  rw [unspin,np] at z t
  refine u.agree m n (v:=undo v) (d:=prev d) ?_ ⟨z.mpr b.1,t.mpr b.2⟩
  intro g;apply a;simpa only [unspin] using dspin g

def Trace (s : Int) (ps : List Box) (x y : V) :=
  ∀F,Coherent s ps F → ∀p∈ps,∀q∈ps,touch p x → touch q y → (F p ↔ F q)

theorem Trace.unwind (t : Trace s (ps.map turn) (spin v) (spin w)) : Trace s ps v w := by
  intro F u p m q n l r
  have left : touch (turn p) (spin v) := by simp only [touch,turn,spin,V.z] at l ⊢;omega
  have right : touch (turn q) (spin w) := by simp only [touch,turn,spin,V.z] at r ⊢;omega
  simpa only [cancel] using t _ u.rotate _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem n) left right

theorem Trace.join (u : Trace s ps v w) (t : Trace s ps w x) (h : q∈ps)
    (m : touch q w) : Trace s ps v x :=
  fun F f _ i _ j l r => (u F f _ i _ h l m).trans (t F f _ h _ j m r)

theorem base (g : Division (hex s) ps) {a : Int} (l : 0≤a) (r : a≤s) (k : 0<s) :
    Trace s ps ⟨a,-s⟩ ⟨a,-s⟩ := by
  intro F f p m q n x y
  let v : V := ⟨a,-s⟩
  have b : ¬Deep (hex s) v := by simp [Deep,v,hex]
  obtain ⟨u,t,h⟩ := g.get (t:=A v N) (by simp only [A,Box.has,v,hex];omega)
  have every (p : Box) (m : p∈ps) (z : touch p v) : F p ↔ F u := by
    have i := g.ok _ m
    have e := g.sub m
    have a : p.has (A v E) ∨ p.has (A v N) ∨ p.has (A v L) := by
      simp only [v,Under,hex,touch,Box.ok,V.z,Box.has,A] at i e z ⊢;omega
    rcases a with a|a|a
    · exact (f.agree t m b (d:=N) ⟨h,a⟩).symm
    · rw [g.one m t a h]
    exact f.agree m t b (d:=L) ⟨a,h⟩
  exact (every _ m x).trans (every _ n y).symm

end Dual69
