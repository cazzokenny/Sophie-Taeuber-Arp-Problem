import SharedLength

open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Dual69 Turn73

namespace Balance93
set_option maxHeartbeats 2800000
variable {s : Int} {ps : List Box} {p q : Box} {v w : V} {d : D}

abbrev Field := Box → D → Int
variable {F : Field}

structure Inward (s : Int) (ps : List Box) (F : Field) : Prop where
  outer : ∀p∈ps,∀d,H p d=s → F p d≤0
  share : ∀p∈ps,∀q∈ps,p≠q → ∀v d,Flanks p q v d → F p d+F q (rev d)≤0

def localSum (F : Field) (p : Box) := tot dirs (fun d => length p d*F p d)
noncomputable def flow (F : Field) (p q : Box) := tot dirs (fun d => weight p q d*F p d)

theorem factor {α : Type} (l : List α) (h : α → Int) (a : Int) :
    tot l (fun x => h x*a)=tot l h*a := by
  induction l with
  | nil => simp
  | cons x t ih => rw [consTot,consTot,ih,Int.add_mul]

theorem majorize (g : Division (hex s) ps) (e : Inward s ps F) (m : p∈ps) :
    localSum F p≤tot ps (flow F p) := by
  unfold flow localSum
  rw [swapTot]
  apply minTot
  intro d _
  rw [factor]
  have h := leSupport (g.sub m) d
  by_cases t : H p d=s
  · have a := e.outer p m d t
    have u := Int.mul_le_mul_of_nonneg_right (limit g m d) (show 0≤-F p d by omega)
    rw [Int.mul_neg,Int.mul_neg] at u
    omega
  exact Int.le_of_eq (by rw [internal g m (show H p d<s by omega)])

theorem reverseSum (f : D → Int) : tot dirs f=tot dirs (fun d => f (rev d)) := by
  simp only [dirs,consTot,nilTot,rev];omega

theorem totalLE {α : Type} {l : List α} {f : α → Int} (b : ∀a∈l,f a≤0) : tot l f≤0 :=
  Int.le_trans (minTot (k:=fun _ => 0) b) (Int.le_of_eq (zeroTot _))

theorem paired (g : Division (hex s) ps) (e : Inward s ps F) (m : p∈ps) (n : q∈ps) :
    flow F p q+flow F q p≤0 := by
  unfold flow
  rw [reverseSum (fun d => weight q p d*F q d),←addTot]
  apply totalLE
  intro d _
  rw [←shared g m n,←Int.mul_add]
  by_cases z : weight p q d=0
  · rw [z];simp
  obtain ⟨v,a,b⟩ := charged g m z
  have t := e.share _ m _ n (fun r => a.2 (r.symm ▸ b)) v d ⟨a.1,b⟩
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left t (positive p q d)) (by simp)

/-- The outer inequalities are needed only on actual frame supports.
Internal contributions cancel in pairs or have nonpositive sum. -/
theorem balance (g : Division (hex s) ps) (e : Inward s ps F) :
    tot ps (localSum F)≤0 := by
  have b : tot ps (fun p => tot ps (fun q => flow F p q+flow F q p))≤0 :=
    totalLE (fun _ m => totalLE fun _ n => paired g e m n)
  simp only [addTot] at b
  rw [swapTot ps ps (fun p q => flow F q p)] at b
  change tot ps (fun p => tot ps (flow F p)) + tot ps (fun p => tot ps (flow F p)) ≤ 0 at b
  have u : tot ps (localSum F)≤tot ps (fun p => tot ps (flow F p)) :=
    minTot (fun _ m => majorize g e m)
  omega

theorem eachZero {α : Type} {l : List α} {f : α → Int}
    (n : ∀x∈l,0≤f x) (h : tot l f≤0) : ∀x∈l,f x=0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [consTot] at h
    simp only [List.forall_mem_cons] at n ⊢
    have t := minTot (f:=fun _ => 0) n.2
    rw [zeroTot] at t
    exact ⟨by omega,ih n.2 (by omega)⟩

#print axioms balance
end Balance93
