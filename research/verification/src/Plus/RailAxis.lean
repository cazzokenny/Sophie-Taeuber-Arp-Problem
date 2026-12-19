import Plus.PivotResidue
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}


def alongX (q : Box) := q.e=q.a+q.c ∧ q.f=q.b+q.d
def alongZ (q : Box) := q.e=q.a+q.d ∧ q.f=q.b+q.c
def still (q : Box) := q.e=q.b+q.c ∧ q.f=q.a+q.d
def moves (q : Box) := alongX q ∨ alongZ q
instance (q : Box) : Decidable (alongX q) := by unfold alongX;infer_instance
instance (q : Box) : Decidable (alongZ q) := by unfold alongZ;infer_instance
instance (q : Box) : Decidable (still q) := by unfold still;infer_instance
instance (q : Box) : Decidable (moves q) := by unfold moves;infer_instance

theorem sortBox (h : q.ok) : para q ↔ moves q ∨ still q := by
  simp only [Box.ok,para,moves,alongX,alongZ,still,X,Y,Z] at *;omega

theorem separate (h : q.ok) : (alongX q → ¬alongZ q) ∧ (still q → ¬moves q) := by
  simp only [Box.ok,moves,alongX,alongZ,still] at *;omega

def above (x z : Int) : Cell := ⟨x,z-x,z,by omega,by omega⟩
def below (x z : Int) : Cell := ⟨x,z-x-1,z,by omega,by omega⟩

def horiz (x z : Int) (q : Box) := if alongX q then q.ind (below x z) else 0
def vert (x z : Int) (q : Box) := if alongZ q then q.ind (above x z) else 0
def P (ps : List Box) (x z : Int) := agg (horiz x z) ps
def Q (ps : List Box) (x z : Int) := agg (vert x z) ps
def excess (x z : Int) (q : Box) :=
  if para q then 0 else q.ind (below x z)-q.ind (above x z)

theorem alongStep (h : q.ok) (x z : Int) :
    horiz x z q+vert (x+1) z q-horiz x (z+1) q-vert x z q+excess x z q =
      q.ind (below x z)-q.ind (above x z) := by
  have r := separate h
  unfold excess; simp only [sortBox h]
  by_cases a : alongX q
  · have b := r.1 a
    have e : q.ind (below x (z+1))=q.ind (above x z) := by
      simp only [Box.ok,alongX,Box.ind,Box.has,below,above] at h a ⊢;grind
    simp only [horiz,vert,if_pos a,if_neg b,e,moves];simp [a]
  by_cases b : alongZ q
  · have e : q.ind (above (x+1) z)=q.ind (below x z) := by
      simp only [Box.ok,alongZ,Box.ind,Box.has,below,above] at h b ⊢;grind
    simp only [horiz,vert,if_neg a,if_pos b,e,moves];simp [b]
  have d : ¬moves q := by simp [moves,a,b]
  simp only [horiz,vert,if_neg a,if_neg b]
  by_cases w : still q
  · have e : q.ind (below x z)=q.ind (above x z) := by
      simp only [Box.ok,still,Box.ind,Box.has,below,above] at h w ⊢;grind
    simp [e]
  simp [w,d]

theorem gridCurl (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) (x z : Int) :
    P ps x z+Q ps (x+1) z-P ps x (z+1)-Q ps x z=
      (hex s).ind (below x z)-(hex s).ind (above x z)-
      (C.ind (below x z)-C.ind (above x z))-(D.ind (below x z)-D.ind (above x z)) := by
  let d := fun q : Box => q.ind (below x z)-q.ind (above x z)
  have f (L : List Box) (a : ∀ q∈L,q.ok) :
      P L x z+Q L (x+1) z-P L x (z+1)-Q L x z+agg d (exceptions L)=
        mass (below x z) L-mass (above x z) L := by
    induction L with
    | nil => rfl
    | cons q L ih =>
      rw [List.forall_mem_cons] at a
      have t := ih a.2
      have u := alongStep a.1 x z
      have r : agg d (exceptions (q::L))=excess x z q+agg d (exceptions L) := by
        by_cases k : para q <;> simp [exceptions,excess,k,agg,d]
      rw [r];simp only [P,Q,agg,mass] at t ⊢;omega
  have h := f ps g.ok
  rw [g.cover,g.cover,e] at h
  simp only [agg,d] at h;omega

theorem dominated {f : Box → Int} {c : Cell} (ps : List Box)
    (h : ∀ q,0≤f q ∧ f q≤q.ind c) :
    0≤agg f ps ∧ agg f ps≤mass c ps ∧ ∀ q∈ps, q.ind c=1 →
      agg f ps≤mass c ps-1+f q := by
  induction ps with
  | nil => simp [agg,mass]
  | cons t L ih =>
    simp only [agg,mass,List.forall_mem_cons]
    have := h t
    refine ⟨by omega,by omega,fun _ => by omega,?_⟩
    intro r m z;have := ih.2.2 r m z;omega

theorem ranges (g : EqualGrid s p ps) (x z : Int) :
    (0≤P ps x z ∧ P ps x z≤1) ∧ (0≤Q ps x z ∧ Q ps x z≤1) := by
  have a := dominated (f:=horiz x z) (c:=below x z) ps (by
    intro q;simp only [horiz,Box.ind];grind)
  have b := dominated (f:=vert x z) (c:=above x z) ps (by
    intro q;simp only [vert,Box.ind];grind)
  rw [g.cover] at a b
  have f (t : Cell) : (hex s).ind t≤1 := by unfold Box.ind;split <;> omega
  have := f (above x z);have := f (below x z)
  unfold P Q;omega

theorem fixedH (g : EqualGrid s p ps) (u : q∈ps) (v : ¬moves q)
    (h : q.has (below x z)) : P ps x z=0 := by
  have a := dominated (f:=horiz x z) (c:=below x z) ps (by
    intro q;simp only [horiz,Box.ind];grind)
  have t := a.2.2 q u (if_pos h)
  have k : ¬alongX q := fun x => v (.inl x)
  rw [g.cover,horiz,if_neg k] at t
  unfold P;unfold Box.ind at t;split at t <;> omega

theorem fixedV (g : EqualGrid s p ps) (u : q∈ps) (v : ¬moves q)
    (h : q.has (above x z)) : Q ps x z=0 := by
  have b := dominated (f:=vert x z) (c:=above x z) ps (by
    intro q;simp only [vert,Box.ind];grind)
  have t := b.2.2 q u (if_pos h)
  have k : ¬alongZ q := fun x => v (.inr x)
  rw [g.cover,vert,if_neg k] at t
  unfold Q;unfold Box.ind at t;split at t <;> omega
end Rail20
