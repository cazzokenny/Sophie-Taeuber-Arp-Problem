import TableBounds
import Reconstruction

open HalfNet Search74 System75
namespace Linear78
set_option maxHeartbeats 1800000

variable {s : Int} {r k j : Nat} {P : Positions} {d : Int}

def loc (P : Positions) (j : Nat) : V :=
  match P[j]? with
  | some x => x.2
  | none => ⟨0,0⟩

def coords (P : Positions) (n : Nat) :=
  if n%2=0 then (loc P (n/2)).x else (loc P (n/2)).y

theorem locEq (h : j<P.length) : loc P j=P[j].2 := by
  simp only [loc,List.getElem?_eq_getElem h]

theorem interior (z : 0<s) (t : test s r P=true) : Inside s (coords P) := by
  intro i
  have l : Rebuild77.small s (loc P (i/2)) := by
    unfold loc
    cases h : P[i/2]? with
    | none => simp [Rebuild77.small,V.z];omega
    | some x => exact Rebuild77.bounded t x (List.mem_of_getElem? h)
  unfold Rebuild77.small at l
  unfold coords;split <;> omega

@[simp] theorem xCoord (P : Positions) (j : Nat) :
    coords P (2*j)=(loc P j).x := by
  simp [coords,show 2*j%2=0 by omega,show 2*j/2=j by omega]

@[simp] theorem yCoord (P : Positions) (j : Nat) :
    coords P (2*j+1)=(loc P j).y := by
  simp [coords,show (2*j+1)%2=1 by omega,show (2*j+1)/2=j by omega]

theorem valNormal (s : Int) (P : Positions) (j : Nat) (d : Int) :
    eval s (coords P) (normal j d)=Ndir (loc P j) d := by
  simp only [normal,Ndir,V.z]
  by_cases a : d=0
  · simp [a]
  by_cases b : d=1
  · simp [b]
  by_cases c : d=2
  · simp [c];omega
  by_cases h : d=3
  · simp [h]
  by_cases z : d=4
  · simp [z]
  simp [a,b,c,h,z]

def locate (P : Positions) (e : Site) : Sample := (e.1,loc P e.2)

theorem flattenCongr {α β : Type} {f g : α → List β} (l : List α)
    (h : ∀x∈l,f x=g x) : l.flatMap f=l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.flatMap_cons,List.flatMap_cons,h.1,ih h.2]

theorem locateAll (P : Positions) :
    (sites (P.map Prod.fst)).map (locate P)=samples P := by
  unfold sites samples
  rw [List.zipIdx_map,List.flatMap_map,List.map_flatMap]
  conv => rhs;arg 2;rw [← List.zipIdx_map_fst 0 P]
  rw [List.flatMap_map]
  apply flattenCongr
  rintro ⟨x,i⟩ m
  obtain ⟨_,h,e⟩ := List.mem_zipIdx m
  simp only [Nat.zero_add,Nat.sub_zero] at h e
  simp only [Prod.map,id_eq,List.map_map,Function.comp_def,locate,locEq h,e]

theorem siteAt {i : Nat} {x : Site} (a : (sites (P.map Prod.fst))[i]?=some x) :
    locate P x ∈ samples P := by
  rw [←locateAll]
  exact List.mem_map_of_mem (List.mem_of_getElem? a)

theorem valUpper (s : Int) (P : Positions) (i : Nat) (d : Int) :
    eval s (coords P) (upper (sites (P.map Prod.fst)) i d)=bound s P i d := by
  unfold upper bound
  rw [←locateAll,List.find?_map]
  have z : records i d ∘ locate P=mark i d := rfl
  rw [z]
  cases (sites (P.map Prod.fst)).find? (mark i d) <;> simp [locate,valNormal]

theorem valOffset (s : Int) (P : Positions) (r i : Nat) :
    eval s (coords P) (offset r (sites (P.map Prod.fst)) i)=disp r P i := by
  unfold offset disp
  rw [←locateAll,List.find?_map]
  have z : source r i ∘ locate P=(fun x : Site => x.1.a==i && rimSide r x.1) := rfl
  rw [z]
  cases (sites (P.map Prod.fst)).find? (fun x => x.1.a==i && rimSide r x.1) <;>
    simp [locate,valNormal]

theorem valArc (s : Int) (P : Positions) (r i : Nat) :
    eval s (coords P) (arc r (P.map Prod.fst) (sites (P.map Prod.fst)) i)=lambda s r P i := by
  simp only [arc,valPlus,valSub,valOffset,valFixed,lambda]

theorem arcValid (t : test s r P=true) {i : Nat} (u : i<r) :
    0≤eval s (coords P) (arc r (P.map Prod.fst) (sites (P.map Prod.fst)) i) := by
  rw [valArc]
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at t
  exact t.2 _ (List.mem_range.mpr u)

theorem capValid (t : test s r P=true) (u : j<(P.map Prod.fst).length) (a : d∈axes) :
    1≤eval s (coords P) (sub (fixed 1) (normal j d)) := by
  rw [List.length_map] at u
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at t
  have := t.1.1 _ (List.getElem_mem u) _ a
  simp only [valSub,valFixed,valNormal,locEq u];omega

theorem segmentValid (t : test s r P=true) {a b : Nat} {x y : Site}
    (e : (sites (P.map Prod.fst))[a]?=some x) (g : (sites (P.map Prod.fst))[b]?=some y)
    (v : reversePair x.1 y.1=true) :
    1≤eval s (coords P) (seg x y) ∧ ∀f,eval s (coords P) (diff x y f)=0 := by
  simp only [test,Bool.and_eq_true,List.all_eq_true] at t
  have h := t.1.2 _ (siteAt e) _ (siteAt g)
  simp only [System75.along,locate,v,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h
  simp only [seg,valSub,valNormal]
  refine ⟨h.2.2,fun f => ?_⟩
  cases f <;> simp [diff,valNormal,h.2.1]

#print axioms locateAll
#print axioms segmentValid
end Linear78
