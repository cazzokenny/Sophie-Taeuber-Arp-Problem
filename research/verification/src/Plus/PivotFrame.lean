import Plus.TwinSteps
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m : Int} {ps : List Box} {q C D : Box}


/-- Grid side lengths. The unpaired side of C faces up and that of D
faces down. The formulas allow degeneracies in the other four slots. -/
structure Caps (C D : Box) (k : Int) : Prop where
  pos : 0<k
  south : C.e=C.b+C.c
  top : C.f=C.a+C.d+k
  north : D.f=D.a+D.d
  bottom : D.e=D.b+D.c-k

def dx (C D : Box) (k : Int) := D.b-k-C.a
def dz (C D : Box) (k : Int) := C.f-k-D.e

theorem inPair (e : exceptions ps=[C,D]) : C∈ps ∧ D∈ps :=
  ⟨(List.mem_filter.mp (show C∈exceptions ps by rw [e];simp)).1,
   (List.mem_filter.mp (show D∈exceptions ps by rw [e];simp)).1⟩

theorem limits (g : EqualGrid s p ps) (e : q∈ps) :
    -s≤q.a ∧ q.b≤s ∧ -s≤q.c ∧ q.d≤s ∧ -s≤q.e ∧ q.f≤s :=
  Junction.coordinates (g.ok _ e) (q:=hex s) (fun _ => Trident.inFrame g e)

theorem capValue (g : EqualGrid s p ps) (_e : exceptions ps=[C,D]) (f : Caps C D k) :
    imbalance s C=(k:Rat)*(s:Rat)⁻¹ ∧ unpaired s C D .y := by
  have b : lengthDiff C=k := by
    simp only [lengthDiff,J,Int.one_mul];obtain ⟨_,u,v,_,_⟩ := f;omega
  have v := Rat.mul_pos (Rat.intCast_pos.mpr f.pos) (Rat.inv_pos.mpr (Rat.intCast_pos.mpr g.side))
  constructor
  · unfold imbalance delta;rw [b,if_pos (by grind)]
  obtain ⟨_,a,_,y,_⟩ := f
  simp [unpaired,tile,number,axes,row,mirror,lower,upper,a,y,Rat.intCast_sub]
  <;> grind

theorem capsFrom (l : Large p) (g : EqualGrid s p ps) (e : exceptions ps=[C,D])
    (f : unpaired s C D .y) : Caps C D (lengthDiff C) := by
  have h := (threeCounts g 0).1
  rw [e] at h
  have u := (inPair e).1
  have pos : (s:Rat)⁻¹≠0 := by have := Rat.inv_pos.mpr (Rat.intCast_pos.mpr g.side);grind
  have a : (C.e:Rat)=(C.b:Rat)+C.c := by
    apply mulCancel pos
    have x := f.1
    simp [tile,number,axes,row,mirror,lower,upper,Rat.intCast_sub] at x;grind
  have b : (D.f:Rat)=(D.a:Rat)+D.d := by
    apply mulCancel pos
    have x := f.2
    simp [tile,number,axes,row,mirror,lower,upper,Rat.intCast_sub] at x;grind
  have A : C.e=C.b+C.c := Rat.intCast_inj.mp (by rw [Rat.intCast_add];exact a)
  have B : D.f=D.a+D.d := Rat.intCast_inj.mp (by rw [Rat.intCast_add];exact b)
  have m : lengthDiff C≠0 := by
    intro r;apply notIntegral l g e;unfold delta;rw [r];simpa using O.zero p
  have z := g.ok _ u
  simp only [Box.ok,agg,lengthDiff,J,Int.one_mul] at m z h ⊢
  constructor <;> omega

theorem Caps.extent (f : Caps C D k) (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) :
    -2*s<dx C D k ∧ dx C D k<2*s ∧ -2*s<dz C D k ∧ dz C D k<2*s ∧
    dx C D k + dz C D k=C.d-D.c ∧ C.d-D.c≤2*s := by
  have a := limits g (inPair e).1
  have b := limits g (inPair e).2
  have c := g.ok _ (inPair e).1
  have d := g.ok _ (inPair e).2
  unfold Box.ok at c d
  obtain ⟨_,_,_,_,_⟩ := f
  unfold dx dz;omega

theorem Caps.torque (f : Caps C D k) :
    2*(M 0 C+M 0 D+k*dx C D k)=C.area+D.area ∧
    2*(M 2 C+M 2 D+k*dz C D k)=C.area+D.area := by
  obtain ⟨_,a,b,c,d⟩ := f
  simp [M,J,axes,swapZ,dx,dz,Box.area,a,b,c,d] <;> grind

theorem countsAlong (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) (j : Nat)
    (u : 2*(M j C+M j D+k*x)=C.area+D.area) :
    (p:Int)*k*x=(p-3*((p:Int)-2-touching j ps))*s^2 := by
  have b := (threeCounts g j).2
  rw [e] at b;simp only [agg] at b
  have c := g.areas _ (inPair e).1
  have d := g.areas _ (inPair e).2
  have w := congrArg (fun t => (p:Int)*t) u
  dsimp only at w;grind
end Two20
