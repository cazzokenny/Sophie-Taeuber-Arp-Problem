import Plus.StepVizDifferential
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

def anchors : List Slot := [(0,false),(0,true)]
def looseX := vx.filter (· != 0)
def looseY := vy.filter (· != 0)
def interior := faces.filter (fun i => i != 0 && i != 1)
def readings : List (Form Slot Rat) :=
  (anchors.map fun p x => x p) ++ ((looseX.map fun a => D Rat (.inr a)) ++
  (looseY.map fun b => D Rat (.inl b)))

theorem nRead : readings.length=27 := by
  unfold readings;rw [List.length_append,List.length_append,List.length_map,List.length_map,
    List.length_map];decide +kernel
theorem nInterior : interior.length=23 := by decide +kernel

theorem linearRead : Rows readings := by
  intro f h
  rcases List.mem_append.mp h with t|t
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp t;exact fun _ _ _ => rfl
  rcases List.mem_append.mp t with u|u <;> obtain ⟨i,_,rfl⟩ := List.mem_map.mp u <;> exact Dlin _ _

theorem allX (i : Face) : total vx (fun a => (X a i:Rat))=0 := by
  have h : faces.all (fun j => ((vx.map fun a => X a j).sum==0))=true := by decide +kernel
  have t : (vx.map fun a => X a i).sum=0 := eq_of_beq (List.all_eq_true.mp h i (allFaces i))
  have l (L : List Vert) : total L (fun a => (X a i:Rat))=((L.map fun a => X a i).sum:Int) := by
    induction L with
    | nil => rfl
    | cons a L ih => simp only [total,List.map_cons,List.sum_cons] at *;grind
  rw [l,t];rfl

theorem allY (i : Face) : total vy (fun a => (Y a i:Rat))=0 := by
  have h : faces.all (fun j => ((vy.map fun a => Y a j).sum==0))=true := by decide +kernel
  have t : (vy.map fun a => Y a i).sum=0 := eq_of_beq (List.all_eq_true.mp h i (allFaces i))
  have l (L : List Hor) : total L (fun a => (Y a i:Rat))=((L.map fun a => Y a i).sum:Int) := by
    induction L with
    | nil => rfl
    | cons a L ih => simp only [total,List.map_cons,List.sum_cons] at *;grind
  rw [l,t];rfl

theorem dropRow {I : Type} [DecidableEq I] [Zero I] {L : List I}
    (w : L.Nodup) (all : ∀ i,i∈L) (U : I → Face → Int)
    (r : ∀ i,total L (fun a => (U a i:Rat))=0) (x : Face → Rat)
    (h : ∀ j,j∈L.filter (· != 0) → dot (U j) x=0) : ∀ j,dot (U j) x=0 := by
  intro j
  by_cases k : j=0
  · rw [k,←oneSum w (all 0) (fun i => dot (U i) x)]
    calc
      _ = total L (fun i => dot (U i) x) := by
        apply sumEq;intro i e
        by_cases g : i=0
        · simp [g]
        simp [g,h i (by simp [e,g])]
      _ = _ := by
        unfold dot
        rw [crossSum L faces (fun a i => (U a i:Rat)*x i)]
        apply sumZero;intro i _
        calc
          _ = x i*total L (fun a => (U a i:Rat)) := by
            rw [←mulSum];apply sumEq;intro a _;grind
          _ = _ := by rw [r];grind
  exact h j (by simp [k,all])

theorem pinned {x : Board Rat} (t : Null readings x) : Fixed x ∧ Killed (D Rat) x := by
  obtain ⟨a,b⟩ := Null.append.mp t
  obtain ⟨c,d⟩ := Null.append.mp b
  refine ⟨⟨a (fun y => y (0,false)) (by simp [anchors]),
    a (fun y => y (0,true)) (by simp [anchors])⟩,(killedIff _).mpr ⟨?_,?_⟩⟩
  · exact dropRow vyOnce Cert.vyAll Y allY _ (fun i e =>
      d (D Rat (.inl i)) (List.mem_map.mpr ⟨i,e,rfl⟩))
  exact dropRow vxOnce Cert.vxAll X allX _ (fun i e =>
    c (D Rat (.inr i)) (List.mem_map.mpr ⟨i,e,rfl⟩))
end Frame09
