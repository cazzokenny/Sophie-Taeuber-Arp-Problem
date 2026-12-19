import Plus.ContactNine
import Plus.ContactKits
open Poly
namespace ContactOrder
open Normal
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- A junction is the cyclic list of (tile, outgoing ray) pairs used
in the enumeration. Ray d has its source tile on the right and the
next tile on the left. The six ray directions start at (1,0). -/
abbrev Word := List (List (Nat × Nat))
abbrev Dart := Nat × Nat × Normal

def toNormal (d : Nat) : Normal :=
  match d%6 with
  | 0 => y | 1 => nx | 2 => nz | 3 => ny | 4 => x | _ => z

def darts (v : List (Nat × Nat)) : List Dart :=
  (v.zip (v.drop 1 ++ v.take 1)).flatMap fun ⟨⟨i,d⟩,j,_⟩ =>
    [(i,j,toNormal d),(j,i,opp (toNormal d))]

def realizes (w : Word) (ps : List Box) :=
  ∀ a∈w.flatMap darts,level (atBox ps a.1) a.2.2 + level (atBox ps a.2.1) (opp a.2.2) ≤ 0

def coversWord (w : Word) (rs : List Box) :=
  let l := w.flatMap darts
  (List.range rs.length).all fun i =>
    (List.range rs.length).all fun j =>
      normals.all fun d => decide (contact (atBox rs i) (atBox rs j) d → (i,j,d)∈l)

theorem wordSound {w : Word} {rs ps : List Box} (h : coversWord w rs=true)
    (u : realizes w ps) : respects rs ps := by
  intro i a j b d m
  have t := List.all_eq_true.mp h i (List.mem_range.mpr a)
  have v := List.all_eq_true.mp t j (List.mem_range.mpr b)
  exact u (i,j,d) (of_decide_eq_true (List.all_eq_true.mp v d (memNormals d)) m)

def trace : List Word → List Candidate → Bool
  | [],[] => true
  | w::ws,c::cs => coversWord w (cl c) && trace ws cs
  | _,_ => false

theorem traceSound {ws : List Word} {cs : List Candidate}
    (h : trace ws cs=true) {w : Word} (v : w∈ws) : ∃ c∈cs,coversWord w (cl c)=true := by
  induction ws generalizing cs with
  | nil => simp at v
  | cons a ws ih =>
    cases cs with
    | nil => simp [trace] at h
    | cons c cs =>
      rw [trace,Bool.and_eq_true] at h
      rcases List.mem_cons.mp v with rfl|m
      · exact ⟨c,by simp,h.1⟩
      obtain ⟨r,k,l⟩ := ih h.2 m
      exact ⟨r,List.mem_cons_of_mem _ k,l⟩

end ContactOrder
