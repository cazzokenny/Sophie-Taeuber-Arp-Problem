import Plus.Work69Opposites
import Plus.Work69Leaf
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

theorem smallList (u : Range k) (g : Dissection s k ps) (a : Atlas (hex s) ps cs) :
    cs.length=1 ∨ cs.length=2 := by
  have z := componentLimit a (fun _ m => (regular u g a m).1)
  have x := regionCount a
  have t := g.count
  have p := u.1
  have q := u.2
  have bound : cs.length≤2 := by omega
  cases cs with
  | nil => simp at x;omega
  | cons => simp only [List.length_cons] at bound ⊢;omega

theorem paired (u : Range k) (g : Dissection s k ps)
    (a : Atlas (hex s) ps cs) (m : c∈cs) (t : c.cost<k-1) :
    ∃b,cs.Perm [c,b] ∧ Atlas (hex s) ps [c,b] := by
  classical
  have h := List.perm_cons_erase m
  have eq := h.length_eq
  have r := regionCount a
  rw [sumPerm h] at r
  have n := g.count
  rcases smallList u g a with l|l
  · have : (cs.erase c).length=0 := by simp at eq;omega
    rw [List.eq_nil_of_length_eq_zero this] at r
    simp at r;omega
  obtain ⟨b,y⟩ := List.length_eq_one_iff.mp (show (cs.erase c).length=1 by simp at eq;omega)
  rw [y] at h
  exact ⟨b,h,reorder a h⟩

theorem costFour (u : Range k) (g : Dissection s k ps)
    (a : Atlas (hex s) ps cs) (m : c∈cs) : 4≤c.cost := by
  have h := regular u g a m
  have p := a.placed _ m
  apply Classical.byContradiction
  intro no
  have d := smallGraph p (fun _ => a.angular m) h (by omega)
  have l := minCost a m h.1
  have k1 := u.1
  obtain ⟨b,_,pair⟩ := paired u g a m (by omega)
  obtain ⟨_,_,qs,r,j,w,e⟩ := perComponent a m h.1.1
  have len := costEq c
  have only := Weave.singletonAtlas a m r w
  rcases d with ⟨_,t⟩|⟨f,_⟩
  · obtain ⟨v,x,i,y,z,f,d,o⟩ := doubleWalls only List.mem_cons_self h.1 t
    exact oppositePair i g r (by omega) (oneSplit pair r j w) y z f d o
  omega

theorem count (u : Range k) (g : Dissection s k ps) (a : Atlas (hex s) ps cs) :
    cs.length=1 ∨ (k=9 ∧ cs.length=2 ∧ ∀c∈cs,c.cost=4) := by
  have f := fun c m => costFour u g a (c:=c) m
  have y := Narrow04.allAtLeast f
  have t := regionCount a
  have k0 := u.2
  have n := g.count
  rcases smallList u g a with l|l
  · exact .inl l
  exact .inr ⟨by omega,l,fun _ m => Narrow04.exactBudget f (by omega) m⟩

#print axioms costFour
#print axioms count

end Floor69
