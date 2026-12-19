import Plus.NetList
import Plus.TridentGrid
import Plus.DoublePrime
import Plus.TrapShape
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

def Paid (s : Int) (k : Nat) (ps : List Box) :=
  ∀q∈ps,∃i,0<i ∧ Junction.weight s k i q
def Price (s : Int) (k : Nat) (q : Box) := ∃i,0<i ∧ i<k ∧ Junction.weight s k i q
structure Meter (s : Int) (k : Nat) (F : Gates) : Prop where
  pos : 0<s
  loc : Local F
  cap : ∀v d,F v d → both (hex s) v d
  read : ∀q : Box,q.ok → q≠hex s → Under q (hex s) → Shut F q → Price s k q

theorem tabulate (g : Paid s k ps) (f : Box → Bool) :
    ∃ i j : Nat, (k:Int)*Poly.Edge.agg Box.area ps=6*((i:Int)+j)*s^2 ∧
      (k:Int)*Poly.Edge.agg Box.area (ps.filter f)=6*i*s^2 ∧
      (i=0 → ps.filter f=[]) ∧ (j=0 → ps.filter f=ps) := by
  induction ps with
  | nil => exact ⟨0,0,by simp [Poly.Edge.agg]⟩
  | cons q l ih =>
    unfold Paid at g;rw [List.forall_mem_cons] at g
    obtain ⟨w,lw,h⟩ := g.1
    obtain ⟨i,j,u,v,m,n⟩ := ih g.2
    unfold Junction.weight at h
    rw [List.filter_cons]
    split
    · refine ⟨w+i,j,?_,?_,by omega,by intro e;rw [n e]⟩ <;>
        simp only [Poly.Edge.agg,Int.natCast_add] <;> grind
    exact ⟨i,w+j,by simp only [Poly.Edge.agg,Int.natCast_add];grind,v,m,by omega⟩

theorem measuring (g : Division (hex s) ps) (z : 0<s) (l : Paid s k ps) :
    Meter s k (gate ps) := by
  classical
  refine ⟨z,g.localGate,fun _ _ => g.cap,?_⟩
  intro r a n b c
  let H := fun q : Box => decide (∃ t,q.has t ∧ r.has t)
  have M (t : Cell) (xs : List Box) (u : ∀q∈xs,q∈ps) :
      mass t (xs.filter H)=if r.has t then mass t xs else 0 := by
    induction xs with
    | nil => simp [mass]
    | cons q xs ih =>
      have v := ih (by intro p y;exact u p (by simp [y]))
      have m := u q List.mem_cons_self
      have j : q.has t → r.has t → H q=true := fun y w => decide_eq_true ⟨t,y,w⟩
      have i : q.has t → H q=true → r.has t := by
        intro w h
        obtain ⟨x,x1,x2⟩ := of_decide_eq_true h
        exact below (contain g.localGate (g.ok _ m) (fun _ _ y => ⟨_,m,y⟩) c x1 x2) w
      rw [List.filter_cons];split <;> simp only [mass,v,Box.ind] <;> grind
  have cov : Covers r (ps.filter H) := by
    intro t;rw [M t ps (fun _ h => h),g.cover];have : r.has t → (hex s).has t := below b
    unfold Box.ind;grind
  obtain ⟨i,j,u,v,m,o⟩ := tabulate l H
  rw [Few.areaSum g.valid g.ok g.cover,show (hex s).area=6*s^2 by simp only [hex,Box.area];grind] at u
  have eq : k=i+j := by
    have y : ((k:Int)-(i+j:Nat))*s^2=0 := by simp only [Int.natCast_add];grind
    have t := Int.mul_pos z z;rw [show s^2=s*s by grind] at y
    rcases Int.mul_eq_zero.mp y with h|h <;> omega
  refine ⟨i,?_,?_,?_⟩
  · have h := cov (pin r)
    by_cases d : i=0
    · rw [m d,mass,Box.ind,if_pos (pinned a)] at h;omega
    omega
  · by_cases d : j=0
    · rw [o d] at cov
      apply False.elim;apply n;apply Junction.ext a g.valid
      intro t;have h := cov t;rw [g.cover] at h;unfold Box.ind at h;grind
    omega
  rw [Few.areaSum a (fun q m => g.ok q (List.mem_filter.mp m).1) cov] at v;exact v

end Net45
