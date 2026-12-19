import Plus.ContactDelta
open Poly
namespace ContactOrder
open Normal
set_option maxHeartbeats 1800000

def addUp {α : Type} (l : List α) (f : α → Int) := (l.map f).sum

variable {α β : Type}

theorem addUp_add (l : List α) (a b : α → Int) :
    addUp l (fun i => a i+b i)=addUp l a+addUp l b := by
  unfold addUp
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons,List.sum_cons,ih];omega

theorem addUp_mul (l : List α) (a : α → Int) (t : Int) :
    addUp l (fun i => a i*t)=addUp l a*t := by
  unfold addUp
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons,List.sum_cons,ih,Int.add_mul]

theorem swapSum (l : List α) (m : List β) (a : α → β → Int) :
    addUp l (fun i => addUp m (a i))=addUp m (fun j => addUp l (fun i => a i j)) := by
  induction l with
  | nil =>
    simp only [addUp,List.map_nil,List.sum_nil]
    induction m with
    | nil => rfl
    | cons q m ih => rw [List.map_cons,List.sum_cons,Int.zero_add]; exact ih
  | cons p l ih =>
    change addUp m (a p)+addUp l (fun i => addUp m (a i)) =
      addUp m (fun j => a p j+addUp l (fun i => a i j))
    rw [ih,addUp_add]

theorem oneSpot (l : List Nat) (f : Nat → Int) (j : Nat) (nd : l.Nodup) :
    addUp l (fun i => if i=j then f i else 0) = if j∈l then f j else 0 := by
  unfold addUp
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,ih nd,List.mem_cons]
    by_cases g : p=j
    · subst p;simp [np]
    simp [g,Ne.symm g]

theorem nonnegative (l : List α) (f : α → Int) (h : ∀ i∈l,0≤f i) :
    0≤addUp l f ∧ (addUp l f≤0 → ∀ i∈l,f i=0) := by
  unfold addUp
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    have u := ih h.2
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons]
    exact ⟨by omega,fun w => ⟨by omega,u.2 (by omega)⟩⟩

/-- Index i presents the outward normal d. A missing mate denotes the frame. -/
structure Seam where
  i : Nat
  d : Normal
  mate : Option Nat
  w : Int
deriving Repr

abbrev Field6 := Nat → Normal → Int
def hit (j : Nat) (e : Normal) (w : Int) (i : Nat) (d : Normal) :=
  if i=j ∧ d=e then w else 0
def Seam.share (a : Seam) (i : Nat) (d : Normal) : Int :=
  hit a.i a.d a.w i d + match a.mate with
    | none => 0
    | some j => hit j (opp a.d) a.w i d

def Seam.diff (a : Seam) (F : Field6) :=
  F a.i a.d + match a.mate with
  | none => 0
  | some j => F j (opp a.d)

def Seam.safe (a : Seam) (n : Nat) :=
  a.i<n ∧ 0<a.w ∧ match a.mate with
  | none => True
  | some j => j<n
instance (a : Seam) (n : Nat) : Decidable (a.safe n) := by
  unfold Seam.safe; cases a.mate <;> infer_instance

theorem hitDot (j : Nat) (e : Normal) (w : Int) (i : Nat) (f : Normal → Int) :
    dot6 (hit j e w i) f = if i=j then w*f e else 0 := by
  by_cases t : i=j <;> cases e <;> simp [dot6,hit,t]

theorem totalHit (n j : Nat) (e : Normal) (w : Int) (F : Field6) (m : j<n) :
    addUp (List.range n) (fun i => dot6 (hit j e w i) (F i))=w*F j e := by
  simp only [hitDot]
  exact (oneSpot (List.range n) (fun i => w*F i e) j List.nodup_range).trans
    (if_pos (List.mem_range.mpr m))

theorem chargeSum (a : Seam) (n : Nat) (F : Field6) (h : a.safe n) :
    addUp (List.range n) (fun i => dot6 (a.share i) (F i))=a.w*a.diff F := by
  have t := totalHit n a.i a.d a.w F h.1
  cases g : a.mate with
  | none => simpa only [dot6,Seam.diff,Seam.share,g,Int.add_zero] using t
  | some j =>
    have v := totalHit n j (opp a.d) a.w F (by simp only [Seam.safe,g] at h;exact h.2.2)
    have b (i : Nat) : dot6 (a.share i) (F i) =
        dot6 (hit a.i a.d a.w i) (F i)+dot6 (hit j (opp a.d) a.w i) (F i) := by
      simp only [dot6,Seam.share,g,Int.add_mul];omega
    simp only [b,addUp_add,t,v,Seam.diff,g,Int.mul_add]

def account (es : List Seam) (i : Nat) (d : Normal) := addUp es (fun e => e.share i d)

theorem interchange (es : List Seam) (F : Field6) (i : Nat) :
    dot6 (account es i) (F i)=addUp es (fun e => dot6 (e.share i) (F i)) := by
  simp only [dot6,account,addUp_add,addUp_mul]

/-- An identity valid for every test field, including the displacement field. -/
theorem balance (es : List Seam) (n : Nat) (F : Field6) (h : ∀ e∈es,e.safe n) :
    addUp (List.range n) (fun i => dot6 (account es i) (F i)) =
      addUp es (fun e => e.w*e.diff F) := by
  simp only [interchange]
  rw [swapSum (List.range n) es (fun i e => dot6 (e.share i) (F i))]
  exact congrArg List.sum (List.map_congr_left fun e m => chargeSum e n F (h e m))

theorem strictBalance (es : List Seam) (n : Nat) (F : Field6) (h : ∀ e∈es,e.safe n)
    (q : ∀ e∈es,e.diff F≤0)
    (r : ∀ i∈List.range n, 0≤dot6 (account es i) (F i)) :
    (∀ i∈List.range n, dot6 (account es i) (F i)=0) ∧ (∀ e∈es,e.diff F=0) := by
  have u := nonnegative _ _ r
  have t : ∀ e∈es,0≤ -(e.w*e.diff F) := by
    intro e m
    have z := Int.mul_nonneg (Int.le_of_lt (h e m).2.1) (Int.neg_nonneg_of_nonpos (q e m))
    rwa [Int.mul_neg] at z
  have v := nonnegative _ _ t
  have b := balance es n F h
  have z : addUp es (fun e => -(e.w*e.diff F)) = -addUp es (fun e => e.w*e.diff F) := by
    simpa only [Int.mul_neg_one] using addUp_mul es (fun e => e.w*e.diff F) (-1)
  refine ⟨u.2 (by omega),?_⟩
  intro e m
  have w := v.2 (by omega) e m
  exact (Int.mul_eq_zero.mp (show e.w*e.diff F=0 by omega)).resolve_left (Int.ne_of_gt (h e m).2.1)

end ContactOrder
