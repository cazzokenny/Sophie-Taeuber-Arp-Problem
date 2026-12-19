import Plus.Gate66Batch
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Crown69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Ring65 Gate66

def choices : List Five :=
  [⟨5,1,1,1,1⟩,⟨1,5,1,1,1⟩,⟨1,1,5,1,1⟩,⟨1,1,1,5,1⟩,⟨1,1,1,1,5⟩]

theorem uniqueFive {w : Five} (h : w.legal 9)
    (m : 5≤w.center ∨ 5≤w.bottom ∨ 5≤w.right ∨ 5≤w.top ∨ 5≤w.left) :
    w∈choices := by
  cases w
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false,Five.mk.injEq,Five.legal] at *
  rcases m with t|t|t|t|t
  · left;omega
  · right;left;omega
  · right;right;left;omega
  · right;right;right;left;omega
  right;right;right;right;omega

theorem maxFive {w : Five} (h : w∈choices) : w.legal 9 ∧
    w.center≤5 ∧ w.bottom≤5 ∧ w.right≤5 ∧ w.top≤5 ∧ w.left≤5 := by
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> unfold Five.legal <;> decide

def ClearRow (t : Shape) (z : Flags) := ∀w∈choices,¬gets 9 t z w

theorem sieve {t : Shape} {z : Flags} {g : Five → Bool}
    (h : ∀{w},gets 9 t z w → g w=true)
    (e : choices.filter g=[]) : ClearRow t z := by
  intro w m u
  have x := List.mem_filter.mpr ⟨m,h u⟩
  rw [e] at x
  exact List.not_mem_nil x

theorem certRow {t : Shape} {z : Flags} {g : Five → Bool}
    {n : Nat} {f : Five → Packet} {l : List Cert}
    (q : ∀w,Projected 9 w t z n (f w)) (h : ∀{w},gets 9 t z w → g w=true)
    (v : batch n f [] (choices.filter g) l=true) : ClearRow t z := by
  intro w m e
  exact List.not_mem_nil (batchSound q v (List.mem_filter.mpr ⟨m,h e⟩) e)

def Done (l : List (Shape × Flags)) := ∀v∈l,ClearRow v.1 v.2

end Crown69
