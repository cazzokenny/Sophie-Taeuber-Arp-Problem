import Plus.ContactDrawing
open Poly
namespace ContactOrder
set_option maxHeartbeats 2200000

abbrev Combination := List (Nat × Normal × Int)
def combine (a : Combination) (rs : List Box) :=
  addUp a (fun t => level (atBox rs t.1) t.2.1*t.2.2)

theorem atStretch (k : Int) (rs : List Box) (i : Nat) :
    atBox (rs.map (stretch k)) i = stretch k (atBox rs i) := by
  by_cases h : i<rs.length
  · rw [getBox (by simpa using h : i<(rs.map (stretch k)).length),List.getElem_map,getBox h]
  simp [atBox,List.getD_eq_getElem?_getD,List.getElem?_eq_none (show rs.length≤i by omega),
    stretch,hex]

theorem levelStretch (r : Box) (k : Int) (d : Normal) :
    level (stretch k r) d=level r d*k := by cases d <;> simp [level,stretch,Int.neg_mul]

theorem combineScale (a : Combination) (rs : List Box) (k : Int) :
    combine a (rs.map (stretch k))=combine a rs*k := by
  unfold combine
  rw [←addUp_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [atStretch,levelStretch];grind

theorem cancelScale {p q : Box} {D k : Int} (d : 0<D)
    (e : stretch D p = stretch (D*k) q) : p=stretch k q := by
  cases p;cases q
  simp only [stretch,Box.mk.injEq] at *
  repeat' apply And.intro
  all_goals apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt d);grind

structure Certificate where
  plan : Plan
  unit : Combination

def Certificate.valid (c : Certificate) (n : Nat) (D : Int) (rs : List Box) :=
  c.plan.valid n D rs && decide (combine c.unit rs=1)

variable {n : Nat} {D s : Int} {ps rs xs : List Box} {c : Certificate}

/-- The integral unit combination prevents a rational rescaling from
making the same contact order possible on a smaller lattice. -/
theorem recover (a : Drawing s n ps) (v : c.valid n D rs=true) (u : respects rs ps) :
    ∃ k : Int, 0<k ∧ s=D*k ∧ ps=rs.map (stretch k) := by
  obtain ⟨w,e⟩ := Bool.and_eq_true_iff.mp v
  have h := determine a w u
  have g := congrArg (combine c.unit) h
  rw [combineScale,combineScale,of_decide_eq_true e,Int.one_mul] at g
  simp only [Plan.valid,Bool.and_eq_true,decide_eq_true_eq] at w
  have d := w.1.1.1.1
  let k := combine c.unit ps
  have b : s=D*k := by rw [Int.mul_comm];exact g.symm
  have f : 0<k := by
    by_cases z : k≤0
    · have t := Int.mul_le_mul_of_nonneg_left z (Int.le_of_lt d)
      have := a.pos;omega
    omega
  refine ⟨k,f,b,?_⟩
  rw [b] at h
  apply List.ext_getElem (by rw [a.count,List.length_map,w.1.1.1.2])
  intro i hi hj
  rw [List.getElem_map]
  apply cancelScale d
  have t := congrArg (fun l => atBox l i) h
  simp only [atStretch,getBox hi,getBox (show i<rs.length by simpa using hj)] at t
  exact t

theorem turnsStretch (p : Box) (k : Int) (n : Nat) :
    turns (stretch k p) n=stretch k (turns p n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [turns,turns,ih];simp only [stretch,turn,Int.neg_mul]

theorem layoutStretch {l r : List Box} (g : SameLayout l r) (k : Int) :
    SameLayout (l.map (stretch k)) (r.map (stretch k)) := by
  obtain ⟨j,b,w⟩ := g
  refine ⟨j,b,?_⟩
  have h := w.map (stretch k)
  rw [List.map_map] at h ⊢
  have t : (fun p => oriented p j) ∘ stretch k = stretch k ∘ (fun p => oriented p j) := by
    funext p
    simp only [Function.comp_apply,oriented]
    split
    · exact turnsStretch _ _ _
    exact turnsStretch (mirror p) _ _
  rw [t];exact h

theorem uniqueInFrame (h : Dissection s n xs) (l : SameLayout xs ps) :
    ps.Pairwise (fun p q => ¬Cong p q) := by
  obtain ⟨j,_,u⟩ := l
  apply u.pairwise _ (fun w d => w d.symm)
  rw [List.pairwise_map]
  exact h.separate.imp (fun {p q} w d => w ((orientation p j).trans (d.trans (orientation q j).symm)))

theorem noCopies (h : Dissection s n xs) (l : SameLayout xs ps)
    (v : c.valid n D rs=true) (u : respects rs ps) :
    rs.Pairwise (fun p q => ¬Cong p q) := by
  obtain ⟨k,_,_,f⟩ := recover (placed h l) v u
  have g := uniqueInFrame h l
  rw [f,List.pairwise_map] at g
  exact g.imp (fun t r => t (Screen.enlarge k r))

def certified (c : Candidate) := ∃ w : Certificate, w.valid 9 c.side (cl c)=true

def checkRows : List Candidate → List Certificate → Bool
  | [],[] => true
  | r::rs,w::ws => w.valid 9 r.side (cl r) && checkRows rs ws
  | _,_ => false

theorem rowsSound {cs : List Candidate} {ws : List Certificate} (g : checkRows cs ws=true) :
    ∀ c∈cs,certified c := by
  induction cs generalizing ws with
  | nil => simp
  | cons r rs ih =>
    cases ws with
    | nil => simp [checkRows] at g
    | cons w ws =>
      rw [checkRows,Bool.and_eq_true] at g
      rw [List.forall_mem_cons]
      exact ⟨⟨w,g.1⟩,ih g.2⟩
end ContactOrder
