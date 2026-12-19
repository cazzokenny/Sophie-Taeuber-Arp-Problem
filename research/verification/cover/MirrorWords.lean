import ReverseOrder
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85
namespace Mirror95
set_option maxHeartbeats 3000000
variable {s : Int} {k r i j : Nat} {ps ys : List Box} {c b : Graph} {f h : V → Box}
variable {p q : Box} {v w : V} {vs : List V} {M : V → Word} {d : D}
local notation "flipB" => Trident.backwards


theorem pairsLast (l : Word) (x y : Nat) :
    pairs (l++[x,y])=pairs (l++[x])++[(x,y)] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.cons_append,pairs] at *
      exact congrArg ((a,b)::·) ih

theorem pairsRev (u : Word) : (i,j)∈pairs u.reverse ↔ (j,i)∈pairs u := by
  induction u with
  | nil => simp [pairs]
  | cons a l ih =>
    cases l with
    | nil => simp [pairs]
    | cons b l =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append,pairsLast]
      rw [List.reverse_cons] at ih
      simp only [pairs,List.mem_append,List.mem_cons,Prod.mk.injEq,ih]
      grind

theorem adjacent (u : Word) : around u.reverse i j ↔ around u j i := by
  rw [around,around,pairsRev,List.head?_reverse,List.getLast?_reverse]
  exact or_congr Iff.rfl and_comm

theorem member (u : Word) : revId r i∈row r u ↔ i∈u := by
  simp only [row,List.mem_map,List.mem_reverse,(idInj r).eq_iff,exists_eq_right]

theorem arc (u : Word) :
    around (row r u) (revId r i) (revId r j) ↔ around u j i := by
  rw [←adjacent u,←edgeIff,←edgeIff,row,←Canon92.edgesMap]
  simp only [List.mem_map,Prod.mk.injEq,(idInj r).eq_iff]
  constructor
  · rintro ⟨⟨a,b⟩,l,t,w⟩
    change a=i at t;change b=j at w
    subst a;subst b;exact l
  exact fun l => ⟨_,l,rfl,rfl⟩

def reflected (r : Nat) (M : V → Word) (w : V) := row r (M (rv w))
theorem atSite (r : Nat) (M : V → Word) (v : V) :
    reflected r M (rv v)=row r (M v) := by rw [reflected,vv]

theorem rowMap (r : Nat) (M : V → Word) (vs : List V) :
    (vs.map rv).map (reflected r M)=(vs.map M).map (row r) := by
  simp only [List.map_map,Function.comp_def,atSite]

#print axioms arc
end Mirror95
