import Plus.NetAdj
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {c : Graph} {x y z : V} {l : List V}
theorem pick (P : V → Prop) (h : 0<tot l (fun v => tag (P v))) :
    ∃x r,l.Perm (x::r) ∧ P x ∧ tot l (fun v => tag (P v))=1+tot r (fun v => tag (P v)) := by
  have e : ∃x∈l,P x := by
    apply Classical.byContradiction;intro k
    rw [changeTot (k:=fun _ => 0) (fun x m => no (fun j => k ⟨x,m,j⟩)),zeroTot] at h
    omega
  obtain ⟨x,m,a⟩ := e
  have u := List.perm_cons_erase m
  exact ⟨x,_,u,a,by rw [sumPerm u,consTot,yes a]⟩

theorem take1 {n : Nat} (k : l.length=n+1) : ∃x r,l=x::r ∧ r.length=n := by
  cases l with
  | nil => simp at k
  | cons x l => exact ⟨x,l,rfl,by simpa using k⟩

theorem peak (g : Placed p c) (k : Int) (u : k*(c.nodes.length:Int)<c.e+c.e) :
    ∃x l,c.nodes.Perm (x::l) ∧ k<tot l (fun y => tag (c.adj x y)) := by
  have t : ∃x∈c.nodes,k<c.num x := by
    apply Classical.byContradiction;intro h
    have z : tot c.nodes c.num≤tot c.nodes (fun _ => k) :=
      minTot fun x m => Int.le_of_not_gt (fun l => h ⟨x,m,l⟩)
    have e (a : List V) : tot a (fun _ => k)=k*(a.length:Int) := by
      induction a <;> simp [Int.mul_add] <;> omega
    rw [twiceInside g,e] at z;omega
  obtain ⟨x,m,b⟩ := t
  have w := List.perm_cons_erase m
  rw [Graph.num,sumPerm w,consTot,selfTag g] at b
  exact ⟨x,_,w,by omega⟩

theorem peak2 (g : Placed p c) (u : (c.nodes.length:Int)<c.e+c.e) :
    ∃a x y l,c.nodes.Perm (a::x::y::l) ∧ c.adj a x ∧ c.adj a y ∧
       c.num a=2+tot l (fun v => tag (c.adj a v)) := by
  obtain ⟨a,k,z,t⟩ := peak g 1 (by omega)
  obtain ⟨x,r,f,h,j⟩ := pick (c.adj a) (by exact Int.lt_trans (by decide : (0:Int)<1) t)
  obtain ⟨y,l,o,i,n⟩ := pick (l:=r) (c.adj a) (by omega)
  refine ⟨a,x,y,l,z.trans (.cons a (f.trans (.cons x o))),h,i,?_⟩
  rw [Graph.num,sumPerm z,consTot,selfTag g];omega

theorem permNonempty (g : Placed p c) : 1≤c.nodes.length :=
  List.length_pos_iff.mpr g.nonempty

theorem degSlack (g : Placed p c) {a : V} (m : a∈c.nodes) :
    c.deg a+3*(c.nodes.length:Int)≤c.e+c.e+c.r+3 := by
  have h := List.perm_cons_erase m
  have u : tot c.nodes (fun x => 3+(if a=x then c.deg a-3 else 0)) ≤ tot c.nodes c.deg := by
    apply minTot;intro x i;have := leastDegree g i;split <;> grind
  have d (l : List V) : tot l (fun _ => 3)=3*(l.length:Int) := by induction l <;> simp <;> omega
  have q : tot (c.nodes.erase a) (fun x => if a=x then c.deg a-3 else 0)=0 := by
    have k := (List.nodup_cons.mp (h.nodup_iff.mp g.nv)).1
    rw [changeTot (k:=fun _ => 0) (by intro x t;split <;> grind),zeroTot]
  rw [addTot,d,sumPerm h (fun x => if a=x then c.deg a-3 else 0),consTot,q,handshake g] at u
  simp at u;omega

end Net45
