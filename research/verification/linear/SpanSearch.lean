import RimReduction
import QuadWords
open Polygon72 Search74 Rename79 Batch79
namespace Blocks84
set_option maxHeartbeats 3500000
variable {r k i j n : Nat} {w : Word} {A B : MapWords} {R : List Arc}

def step (r i : Nat) : Arc := (i,(i+1)%r)
def circuit (r : Nat) := (List.range r).map (step r)
def starts (r i : Nat) : MapWords :=
  let b := (i+1)%r
  let c := (b+1)%r
  [[i,b],[i,b,c],[i,b,c,(c+1)%r]]

def menu (r : Nat) := (List.range r).flatMap (starts r)
def remove (R Q : List Arc) := R.filter fun a => !Q.contains a
def takeBlock (R : List Arc) (x : Arc) (w : Word) :=
  (pairs w).contains x && (pairs w).all (fun d => R.contains d)

def generate (r : Nat) : Nat → List Arc → List MapWords
  | 0,R => if R.isEmpty then [[]] else []
  | _+1,[] => []
  | n+1,x::R =>
    (menu r).flatMap fun w =>
      if takeBlock (x::R) x w then
        (generate r n (remove (x::R) (pairs w))).map (w::·)
      else []

def opening (r : Nat) (u : Word) := r::u
def panels (r : Nat) := (generate r 4 (circuit r)).map (List.map (opening r))

theorem nextPair (h : (i,j)∈circuit r) : i<r ∧ j=(i+1)%r := by
  obtain ⟨x,m,e⟩ := List.mem_map.mp h
  simp only [step,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨List.mem_range.mp m,rfl⟩

theorem menuOf (l : 2≤w.length ∧ w.length≤4) (s : pairs w⊆circuit r) :
    w∈menu r := by
  apply List.mem_flatMap.mpr
  match w with
  | [a,b] =>
    obtain ⟨j,rfl⟩ := nextPair (s (show (a,b)∈pairs [a,b] by simp [pairs]))
    exact ⟨_,List.mem_range.mpr j,List.mem_cons_self⟩
  | [a,b,c] =>
    obtain ⟨j,u⟩ := nextPair (s (show (a,b)∈pairs [a,b,c] by simp [pairs]))
    obtain ⟨_,v⟩ := nextPair (s (show (b,c)∈pairs [a,b,c] by simp [pairs]))
    subst c;subst b
    exact ⟨_,List.mem_range.mpr j,List.mem_cons_of_mem _ List.mem_cons_self⟩
  | [a,b,c,d] =>
    obtain ⟨j,u⟩ := nextPair (s (show (a,b)∈pairs [a,b,c,d] by simp [pairs]))
    obtain ⟨_,v⟩ := nextPair (s (show (b,c)∈pairs [a,b,c,d] by simp [pairs]))
    obtain ⟨_,z⟩ := nextPair (s (show (c,d)∈pairs [a,b,c,d] by simp [pairs]))
    subst d;subst c;subst b
    exact ⟨_,List.mem_range.mpr j,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | [] | [_] | _::_::_::_::_::_ => simp at l

theorem matchesRest {Q T : List Arc} (p : R.Perm (Q++T)) (d : R.Nodup) :
    (remove R Q).Perm T := by
  have y := p.nodup d
  have h := p.filter fun a => !Q.contains a
  rw [List.filter_append] at h
  have a : Q.filter (fun x => !Q.contains x)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x
    simp
  have b : T.filter (fun x => !Q.contains x)=T := by
    apply List.filter_eq_self.mpr
    intro x i
    simp
    exact fun j => (List.nodup_append.mp y).2.2 x j x i rfl
  rw [a,b,List.nil_append] at h
  exact h

theorem fromData (p : R.Perm (A.flatMap pairs)) (d : R.Nodup)
    (q : A⊆menu r) (z : A.length=n) : ∃B∈generate r n R,A.Perm B := by
  induction n generalizing R A with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero z
    have t := p.eq_nil
    subst R
    exact ⟨[],List.mem_cons_self,.refl _⟩
  | succ n ih =>
    cases R with
    | nil =>
      obtain ⟨x,i⟩ := List.exists_mem_of_ne_nil A (by intro e;simp [e] at z)
      obtain ⟨j,_,u⟩ := List.mem_flatMap.mp (q i)
      have h : step r j∈pairs x := by
        simp only [starts,List.mem_cons,List.not_mem_nil] at u
        rcases u with rfl|rfl|rfl|u <;> simp_all only [pairs,List.mem_cons,step,true_or]
      have g := p.symm.subset (List.mem_flatMap.mpr ⟨_,i,h⟩)
      contradiction
    | cons x R =>
      obtain ⟨w,m,h⟩ := List.mem_flatMap.mp (p.subset List.mem_cons_self)
      have e := List.perm_cons_erase m
      have y := p.trans (e.flatMap_right pairs)
      rw [List.flatMap_cons] at y
      have c := matchesRest y d
      have b : takeBlock (x::R) x w=true := by
        simp only [takeBlock,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true]
        exact ⟨h,fun _ i => y.symm.subset (List.mem_append.mpr (.inl i))⟩
      obtain ⟨l,j,t⟩ := ih c (c.symm.nodup (List.nodup_append.mp (y.nodup d)).2.1)
        (List.Subset.trans List.erase_subset q) (by have := e.length_eq;simp at this;omega)
      refine ⟨w::l,?_,e.trans (List.Perm.cons _ t)⟩
      rw [generate,List.mem_flatMap]
      exact ⟨_,q m,by rw [if_pos b];exact List.mem_map_of_mem j⟩

#print axioms fromData
end Blocks84
