import Plus.SmallSeparation
open Poly Junction Poly.Edge
namespace Few
set_option maxHeartbeats 1500000

theorem moment {r : Box} {ps : List Box} (hr : r.ok) (ok : ∀ p∈ps,p.ok)
    (cov : Covers r ps) (a : Nat) : agg (M a) ps=M a r := by
  have cv : Covers (axes a r) (ps.map (axes a)) := by
    intro t
    have mt (l : List Box) : mass t (l.map (axes a))=mass (change a t) l := by
      induction l with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons,mass,transform,ih]
    rw [mt,transform,cov]
  have tr (l : List Box) : agg (M a) l=agg (J id) (l.map (axes a)) := by
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons,agg,ih,M]
  rw [tr]
  apply valuation (preserve a _ hr) _ cv
  intro p hp
  obtain ⟨q,v,rfl⟩ := List.mem_map.mp hp
  exact preserve _ q (ok q v)

theorem momentArea (p : Box) : M 0 p+M 1 p+M 2 p=p.area := by
  simp [M,J,axes,mirror,swapZ,Box.area]
  grind

theorem areaSum {r : Box} {ps : List Box} (hr : r.ok) (ok : ∀ p∈ps,p.ok)
    (cov : Covers r ps) : agg Box.area ps=r.area := by
  have tr (l : List Box) : agg Box.area l=agg (M 0) l+agg (M 1) l+agg (M 2) l := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [agg,ih]
      have := momentArea p;omega
  rw [tr,moment hr ok cov,moment hr ok cov,moment hr ok cov,momentArea]

structure Part (s : Int) (k : Nat) (r : Box) (ps : List Box) : Prop where
  valid : r.ok
  ok : ∀ p∈ps,p.ok
  areas : ∀ p∈ps,weight s k 1 p
  cover : Covers r ps
  unique : ps.Pairwise (fun p q => ¬Cong p q)

variable {s : Int} {k : Nat} {r : Box} {ps : List Box}
theorem Part.weightOf (a : Part s k r ps) : weight s k ps.length r := by
  have h (l : List Box) (f : ∀ p∈l,weight s k 1 p) :
      (k:Int)*agg Box.area l=6*l.length*s^2 := by
    induction l with
    | nil => simp [agg]
    | cons p l ih =>
      rw [List.forall_mem_cons] at f
      have := ih f.2
      have g := f.1;unfold weight at g
      simp only [List.length_cons,Int.natCast_add,Int.natCast_one,agg]
      grind
  unfold weight
  rw [←areaSum a.valid a.ok a.cover]
  exact h ps a.areas

theorem Part.eq (a : Part s k r ps) : equal s k r :=
  ⟨a.valid,_,a.weightOf⟩

theorem Part.single (a : Part s k r ps) (l : ps.length=1) : ps=[r] := by
  match ps with
  | [p] =>
    have y := a.ok p (by simp)
    have f : p=r := by
      apply Junction.ext y a.valid;intro t
      have v := a.cover t;simp only [mass,Box.ind] at v;grind
    rw [f]
  | [] => simp at l
  | _::_::_ => simp at l
#print axioms areaSum
end Few
