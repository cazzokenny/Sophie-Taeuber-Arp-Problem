import FreeForms
open Linear78 Search74 System75 Rebuild77
namespace Chart99
set_option maxHeartbeats 1800000

structure MapData where
  refs : List (Nat × Int)
  links : List (Nat × Nat)
  matrix : List Vec
  deriving Repr

def eqn (S : List Site) (j : Nat × Nat) :=
 match pair S j.1 j.2 (fun x y => ⟨diff x y false,0⟩) with
 | some l => l.f
 | none => fixed 0

def inputs (d : MapData) := d.refs.map fun t => normal t.1 t.2
def matrix (d : MapData) : List Form :=
 d.matrix.map fun w => ⟨0,w.take d.refs.length⟩

def valid (X : Table) (d : MapData) :=
 let E := inputs d ++ d.links.map (eqn (sites X))
 decide (d.matrix.length=2*X.length) &&
 (d.matrix.zipIdx.all fun t => same (mix t.1 E) (coord t.2 1))

variable {s : Int} {r k : Nat} {P : Positions} {d : MapData}
theorem eqnValid (t : test s r P=true) (j : Nat × Nat) :
    eval s (coords P) (eqn (sites (P.map Prod.fst)) j)=0 := by
  unfold eqn;split
  · rename_i l h
    obtain ⟨x,y,e,f,u,rfl⟩ := pairResult h
    exact (segmentValid t e f u).2 _
  simp

theorem smallNormal (z : 0<s) (t : test s r P=true) (j : Nat) (a : Int) :
    -s<eval s (coords P) (normal j a) ∧ eval s (coords P) (normal j a)<s := by
  rw [valNormal]
  have h : small s (loc P j) := by
    unfold loc
    cases e : P[j]? with
    | none => simp [small,HalfNet.V.z];omega
    | some g => exact bounded t _ (List.mem_of_getElem? e)
  unfold small at h
  unfold Ndir;repeat' first | omega | split

def free (s : Int) (P : Positions) (d : MapData) := env s (coords P) (inputs d)

theorem freeInside (z : 0<s) (t : test s r P=true) (d : MapData) :
    Inside s (free s P d) := by
  intro i
  unfold free env
  cases e : (inputs d)[i]? with
  | none => dsimp;omega
  | some f =>
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? e)
    exact smallNormal z t _ _

theorem fill (t : test s r P=true) (v : valid (P.map Prod.fst) d=true) :
    env s (free s P d) (matrix d)=coords P := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.length_map,List.all_eq_true] at v
  funext i
  by_cases m : i<d.matrix.length
  · have u := v.2 (d.matrix[i],i)
      (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem m))
    have h := sameValue u s (coords P)
    rw [valCoord,Int.one_mul,projectValue] at h
    · unfold env matrix
      rw [List.getElem?_map,List.getElem?_eq_getElem m]
      dsimp only [Option.map,eval]
      simp only [inputs,List.length_map] at h
      simpa only [Int.zero_mul,Int.zero_add] using h
    intro f e
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
    exact eqnValid t _
  have n : d.matrix.length≤i := by omega
  have l : P.length≤i/2 := by omega
  simp [env,matrix,List.getElem?_eq_none n,coords,loc,List.getElem?_eq_none l]

theorem exactForm (t : test s r P=true) (v : valid (P.map Prod.fst) d=true) (p : Form) :
    eval s (free s P d) (pull (matrix d) p)=eval s (coords P) p := by
  rw [pulled,fill t v]

#print axioms exactForm
#print axioms freeInside
end Chart99
