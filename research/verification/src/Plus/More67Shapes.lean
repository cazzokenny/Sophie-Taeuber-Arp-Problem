import Plus.More67Path
import Plus.NarComplete

namespace More67
open Narrow Strip Count15 Patch15 Lattice15
set_option maxHeartbeats 1300000

/-- One key for each class present, with the order of last occurrence. -/
def reps : List Key → List Key
  | [] => []
  | a::l => if a∈l then reps l else a::reps l

variable {l s : List Key}

theorem repSpec (l : List Key) :
    (reps l).Sublist l ∧ (reps l).Nodup ∧ ∀a,a∈reps l ↔ a∈l := by
  induction l with
  | nil => simp [reps]
  | cons x l ih =>
    obtain ⟨sl,nd,h⟩ := ih
    rw [reps]
    split
    · rename_i e
      refine ⟨sl.cons _,nd,fun a => ?_⟩
      rw [h,List.mem_cons]
      exact ⟨.inr,by rintro (rfl|g) <;> assumption⟩
    rename_i e
    refine ⟨sl.cons₂ _,List.nodup_cons.mpr ⟨fun z => e ((h _).mp z),nd⟩,fun a => ?_⟩
    rw [List.mem_cons,List.mem_cons,h]

def shapes (l : List Key) : Int := (reps l).length

theorem loss (h : ¬l.Nodup) : shapes l≤(l.length:Int)-1 := by
  have g := (repSpec l).1.length_le
  have k : (reps l).length≠l.length := by
    intro e
    exact h (by rw [←(repSpec l).1.eq_of_length e];exact (repSpec l).2.1)
  unfold shapes;omega

theorem distinctLe (d : s.Nodup) (sub : s⊆l) : s.length≤l.length := by
  induction s generalizing l with
  | nil => simp
  | cons x s ih =>
    have p := List.perm_cons_erase (sub (List.mem_cons_self (a:=x) (l:=s)))
    obtain ⟨f,n⟩ := List.nodup_cons.mp d
    have m : s⊆l.erase x := by
      intro y g
      rcases List.mem_cons.mp (p.mem_iff.mp (sub (List.mem_cons_of_mem _ g))) with rfl|j
      · contradiction
      exact j
    rw [p.length_eq,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (ih n m)

theorem shapeCount (d : s.Nodup) (h : ∀x,x∈l ↔ x∈s) : shapes l=s.length := by
  have a := (repSpec l).2
  have m (x : Key) : x∈reps l ↔ x∈s := (a.2 x).trans (h x)
  have f := distinctLe (l:=s) a.1 (fun {x} => (m x).mp)
  have g := distinctLe (l:=reps l) d (fun {x} => (m x).mpr)
  unfold shapes;omega

/-- A legal scale and an at-most-one trace, including the realised class count. -/
def Attains (d : Row) (count : Int) : Prop :=
  ∃N w r A ts,OnGrid d N ∧ Inputs d N w r A ∧ AtMostOne A w r d.k ts ∧ shapes ts=count

theorem witness {d : Row} (h : d∈rows) :
    Attains d (d.k-1) ∧
    (OnGrid d (Strip.scale d) ∧ ∃w r A ps ts, Inputs d (Strip.scale d) w r A ∧
      Arm14.Cut (Lattice15.trap 0 0 w r) ps ∧ Poly.Covers (Lattice15.trap 0 0 w r) ps ∧
      (∀p∈ps,Sound A p) ∧ Free A (.trap w r) ts ∧ (ps.map label).Perm ts ∧
      (ps.length:Int)=d.k ∧ shapes (ps.map label)=d.k-1) := by
  obtain ⟨g,w,r,A,ps,ts,u,i,c,m,s,f,p,n,z,t⟩ := almost h
  have mem (x : Key) : x∈ts++[Key.box u] ↔ x∈ts := by
    simp only [List.mem_append,List.mem_singleton]
    exact ⟨by rintro (a|rfl) <;> assumption,.inl⟩
  have len : ((ts++[Key.box u]).length:Int)=d.k := by simpa using n
  refine ⟨⟨Strip.scale d,w,r,A,_,g,i,⟨len,.inl f⟩,?_⟩,
    g,w,r,A,ps,_,i,c,m,s,f,p,?_,?_⟩
  · rw [shapeCount z mem];omega
  · rw [←List.length_map (f:=label),p.length_eq];exact len
  rw [shapeCount z (fun x => p.mem_iff.trans (mem x))];omega
end More67
