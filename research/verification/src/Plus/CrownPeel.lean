import Plus.CrownEvent
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}

/-- True means that the next strip shortens the first coordinate.
    Stopping before another strip is possible in either state. -/
inductive Walk (A : Int) : Int → Int → Bool → Prop where
  | stop {m x f} (l : 2≤m) (t : Hit A x) : Walk A m x f
  | col {m x u} (l : 2≤m) (e : u*(m+1)=x*m)
      (g : Walk A m u false) : Walk A (m+1) x true
  | row {m x} (l : 2≤m) (g : Walk A m x true) : Walk A (m+1) x false

def Begins (A x y m : Int) (ts : List Key) (b : Bool) :=
  Walk A m x b ∧ (Hit A x ∨ ∃u, u*(if b then y else x)=A ∧
    Key.box (u+(if b then y else x))∈ts)
def Run (A x y m : Int) (ts : List Key) :=
  2≤m ∧ ∃b, Begins A x y m ts b

theorem endWalk (h : Hit A x) (l : 2≤m) : Run A x y m ts :=
  ⟨l,true,.stop l h,.inl h⟩

theorem alternate {b : Bool} (q : Run A x y m ps) (a : 0<x) (g : 0<y)
    (e : z*(if b then y else x)=A)
    (d : (ps++[Key.box (z+(if b then y else x))]).Nodup) :
    Walk A m x (!b) := by
  obtain ⟨l,f,u,v⟩ := q
  rcases v with t|⟨j,s,h⟩
  · exact .stop l t
  by_cases k : f=b
  · subst f
    have p : j=z := Int.eq_of_mul_eq_mul_right (by split <;> omega) (s.trans e.symm)
    subst j
    exact False.elim ((List.nodup_append.mp d).2.2 _ h _ (List.mem_singleton_self _) rfl)
  have p : f=(!b) := by cases f <;> cases b <;> simp_all
  exact p ▸ u

theorem prependX (l : 0<x) (h : 0<y) (e : x*y=i*A)
    (n : (qs.length:Int)=j) (q : Free A (.box z y) qs) (d : (ps++qs).Nodup)
    (u : Run A x y i ps) : Run A (x+z) y (i+j) (ps++qs) := by
  obtain ⟨t,rfl⟩ := restriction q (List.nodup_append.mp d).2.1
  have v := alternate (b:=true) u l h t d
  have k := u.1
  have p : j=1 := by simpa using n.symm
  subst j
  have x1 : x*(i+1)=(x+z)*i := Int.eq_of_mul_eq_mul_right (show y≠0 by omega) (by grind)
  exact ⟨by omega,true,.col k x1 v,.inr ⟨z,t,List.mem_append_right _ (List.mem_singleton_self _)⟩⟩

theorem prependY (l : 0<x) (h : 0<y)
    (n : (qs.length:Int)=j) (q : Free A (.box x z) qs) (d : (ps++qs).Nodup)
    (u : Run A x y i ps) : Run A x (y+z) (i+j) (ps++qs) := by
  obtain ⟨t,rfl⟩ := restriction q (List.nodup_append.mp d).2.1
  rw [Int.add_comm x z] at d ⊢
  rw [Int.mul_comm x z] at t
  have v := alternate (b:=false) u l h t d
  have k := u.1
  have p : j=1 := by simpa using n.symm
  subst j
  exact ⟨by omega,false,.row k v,.inr ⟨z,t,List.mem_append_right _ (List.mem_singleton_self _)⟩⟩
end Count15
