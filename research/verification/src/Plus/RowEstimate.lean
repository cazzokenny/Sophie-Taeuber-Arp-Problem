import Plus.RowHeight
open Poly Shapes10
namespace Rows35
set_option maxHeartbeats 1600000
variable {p L M D e m K n : Nat} {x : Piece} {xs : List Piece} {rows : List (List Piece)}

def Ready (p e D M : Nat) (xs : List Piece) :=
  ∀ x∈xs, Fits p (p^e*M) x ∧ Depth p e D x

theorem squareCount (hp : IsPrime p) (big : 11≤p) (f : Ready p e D M xs) (g : Distinct xs)
    (top : Q p M D<2*p*(n+1)^2) : xs.length≤n*V (H p M D) := by
  refine countLabels (e:=e) hp big g ?_
  intro y k
  obtain ⟨a,d⟩ := f y k
  obtain ⟨u,b,h⟩ := halfExists hp big a d
  refine ⟨a,u,b,h,?_⟩
  by_cases w : n+1≤u
  · have := Nat.mul_le_mul_left (2*p) (Nat.pow_le_pow_left w 2)
    have := lowCut hp a h
    omega
  omega

theorem countSmall (hp : IsPrime p) (big : 11≤p) (f : Ready p e D M xs) (g : Distinct xs) :
    (xs.filter (fun t => !(bigCut e D p m t))).length≤(m-1)*V (H p M D) := by
  refine countLabels (e:=e) hp big (List.pairwise_filter.mpr (List.Pairwise.imp (fun h _ _ => h) g)) ?_
  intro y k
  obtain ⟨z,b⟩ := List.mem_filter.mp k
  obtain ⟨a,d⟩ := f y z
  obtain ⟨u,l,h⟩ := halfExists hp big a d
  refine ⟨a,u,l,h,?_⟩
  simp only [bigCut,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_le] at b
  rw [h] at b
  have := Nat.lt_of_mul_lt_mul_left b
  omega

theorem countLarge (hp : IsPrime p) (hm : 0<m)
    (f : ∀ t∈rows.flatten, Fits p (p^e*M) t) (g : ∀ r∈rows, Run r) :
    (rows.flatten.filter (bigCut e D p m)).length≤rows.length*perRow p M D m := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    rw [List.forall_mem_cons] at g
    rw [List.flatten_cons,List.forall_mem_append] at f
    rw [List.flatten_cons,List.filter_append,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih f.2 g.2) (rowCount hp hm f.1 g.1)

theorem splitCount {α : Type} (l : List α) (h : α → Bool) :
    l.length=(l.filter (fun t => !(h t))).length+(l.filter h).length := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    cases k : h t <;> simp only [List.filter_cons,k,Bool.not_true,Bool.not_false] <;> simp <;> omega

theorem byThreshold (hp : IsPrime p) (big : 11≤p) (hm : 0<m) (f : Ready p e D M xs)
    (d : Distinct xs) (sub : ∀ x∈xs, x∈rows.flatten)
    (fit : ∀ t∈rows.flatten, Fits p (p^e*M) t) (g : ∀ r∈rows, Run r)
    (k : rows.length≤K) :
    xs.length≤(m-1)*V (H p M D)+K*perRow p M D m := by
  have nodup : xs.Nodup := List.nodup_iff_pairwise_ne.mpr
    (List.Pairwise.imp (fun {a b} h eq => h (by rw [eq];exact .refl _)) d)
  rw [splitCount xs (bigCut e D p m)]
  refine Nat.add_le_add (countSmall hp big f d) ?_
  have z := Nat.le_trans (countLarge (D:=D) hp hm fit g)
    (Nat.mul_le_mul_right _ k)
  refine Nat.le_trans (Band.sublistBound (nodup.filter _) ?_) z
  intro a w
  obtain ⟨u,v⟩ := List.mem_filter.mp w
  exact List.mem_filter.mpr ⟨sub _ u,v⟩

theorem floorExists (pp : 0<p) (q : Nat) : ∃ n : Nat, 2*p*n^2≤q ∧ q<2*p*(n+1)^2 := by
  have r : q<2*p*(q+1)^2 := by
    have t := Nat.mul_le_mul (by omega : 1≤2*p)
      (Nat.mul_le_mul_left (q+1) (by omega : 1≤q+1))
    rw [Nat.one_mul,Nat.mul_one,←Nat.pow_two] at t;omega
  obtain ⟨n,h,w⟩ := Zig.minimum (P:=fun i => q<2*p*(i+1)^2) ⟨_,r⟩
  refine ⟨n,?_,h⟩
  cases n with
  | zero => simp
  | succ n => exact Nat.le_of_not_lt (w n (Nat.lt_succ_self _))
end Rows35
