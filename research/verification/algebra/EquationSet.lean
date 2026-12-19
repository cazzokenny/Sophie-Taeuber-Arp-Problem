import NoAreaRoot
namespace Sparse97
set_option maxHeartbeats 1800000
attribute [local simp] Rat.add_zero Rat.zero_add

def join : List Pol → Pol
 | [] => []
 | p::ps => add p (join ps)

def dot (c : List Int) (q : List Pol) : Pol :=
  join (c.zipWith (fun a p => scale a [] p) q)

def columns (I : List Nat) : List Pol :=
  I.map atom ++ [const 1]

def upper : List Pol → List Pol
 | [] => []
 | p::q => ((p::q).map fun v => times p v) ++ upper q

def affine (I : List Nat) (c : List Int) := dot c (columns I)
def quad (I : List Nat) (c : List Int) := dot c (upper (columns I))
def rows (I : List Nat) (A : List (List Int)) := A.map (quad I)

def triangle : List Rat → List Rat
 | [] => []
 | p::q => ((p::q).map fun v => p*v) ++ triangle q
def variables (I : List Nat) (x : Point) := I.map x ++ [1]
def scalar (c : List Int) (v : List Rat) := (c.zipWith (fun (a : Int) y => (a:Rat)*y) v).sum

variable (x : Point)

theorem joinVal (q : List Pol) : val x (join q)=(q.map (val x)).sum := by
  induction q with
  | nil => simp [join,val]
  | cons p ps ih => simp only [join,addValue,ih,List.map_cons,List.sum_cons]

theorem dotVal (c : List Int) (q : List Pol) :
    val x (dot c q)=scalar c (q.map (val x)) := by
  unfold dot scalar;rw [joinVal]
  induction c generalizing q with
  | nil => simp
  | cons a l ih =>
    cases q with
    | nil => simp
    | cons p ps =>
      simp only [List.zipWith_cons_cons,List.map_cons,List.sum_cons,scaleValue,mon,ih];grind

theorem columnsVal (I : List Nat) :
    (columns I).map (val x)=variables I x := by
  simp [columns,variables,List.map_map,Function.comp_def]

theorem upperVal (q : List Pol) :
    (upper q).map (val x)=triangle (q.map (val x)) := by
  induction q with
  | nil => rfl
  | cons p ps ih =>
    simp only [upper,List.map_cons,List.map_append,ih,triangle,List.map_map,
      Function.comp_def,timesValue]

theorem affineVal (I : List Nat) (c : List Int) :
    val x (affine I c)=scalar c (variables I x) := by rw [affine,dotVal,columnsVal]

theorem quadVal (I : List Nat) (c : List Int) :
    val x (quad I c)=scalar c (triangle (variables I x)) := by
  rw [quad,dotVal,upperVal,columnsVal]

theorem system {I : List Nat} {A : List (List Int)} {c : Certificate}
    (e : certify (rows I A) c=true)
    (u : c.positive=true → 0<val x c.H) :
    ¬∀a∈A,scalar a (triangle (variables I x))=0 := by
  intro z
  apply exclude e u
  simp only [zeroAt,rows,List.forall_mem_map,quadVal]
  exact z

#print axioms system
end Sparse97
