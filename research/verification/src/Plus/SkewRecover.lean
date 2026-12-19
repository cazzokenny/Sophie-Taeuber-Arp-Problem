import Plus.SkewLift
open Std Lean.Grind LinearProof
namespace Frames39.Model
set_option maxHeartbeats 1350000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {m : Slice I K} {x z : I → K} {A : K}

theorem zeroSide (M : Model m) (q : I → K) (w : ∀ i,M.W q i=0) : M.side q=0 := by
  have z := (equality m.faces (fun i => diag (m.atRow (M.W q) (M.Z q) i)) (by
    intro i _
    have := OrderedRing.sq_nonneg (a:=m.R (M.W q) i)
    have := OrderedRing.sq_nonneg (a:=m.S (M.W q) i)
    dsimp only [diag,Slice.atRow];rw [w];grind)).1
  rw [M.area] at z
  by_cases h : M.side q=0
  · exact h
  have := OrderedRing.sq_pos h;grind

theorem corrected (M : Model m) (z q : I → K)
    (orth : ∀ r,pairing m.faces (M.W r) (diff z (M.Z q))=0) :
    ∃ p, M.W p=M.W q ∧ M.Z p=z ∧ M.side p=M.side q := by
  obtain ⟨b,e⟩ := M.onto (diff z (M.Z q))
  have w := M.closed b (by rw [e];exact orth b)
  have t := M.zeroSide b w
  refine ⟨plus q 1 b,?_,?_,by rw [M.length,t];grind⟩
  · funext i;rw [M.lw,w];grind
  · funext i;rw [M.lz]
    have l := congrFun e i;unfold paired diff at l;rw [w] at l;grind

theorem orthogonal (M : Model m) (q : I → K) (h : M.side q=1) (e : M.W q=x)
    (r : m.RealRoot A x z) (norm : total m.faces (fun _ => A)=3) :
    ∀ u,pairing m.faces (M.W u) (diff z (M.Z q))=0 := by
  subst x
  have u0 : pairing m.faces (M.W q) (diff z (M.Z q))=0 := by
    have b : (fun i => diag (m.atRow (M.W q) z i))=(fun _ => A) := funext r.area
    have j : pairing m.faces (M.W q) (diff z (M.Z q))=
        total m.faces (fun i => diag (m.atRow (M.W q) z i))-
        total m.faces (fun i => diag (m.atRow (M.W q) (M.Z q) i)) := by
      rw [←sumDiff];unfold pairing
      apply congrArg (total m.faces);funext i;dsimp only [Slice.atRow,diff,diag];grind
    rw [j,b,norm,M.area,h];grind
  have v0 (v : I → K) (d : m.dirs v) : pairing m.faces v (diff z (M.Z q))=0 := by
    have s : pairing m.faces v (diff z (M.Z q))=
        total m.faces (m.form v (M.W q) z)-m.omega v (M.W q) := by
      rw [M.descent _ _ d,←sumDiff];unfold pairing
      apply congrArg (total m.faces);funext i;dsimp only [Slice.form,diff];grind
    rw [s,r.eqns _ d];grind
  intro u
  let v := plus u (-M.side u) q
  have d : m.dirs (M.W v) := M.tangent _ (by unfold v;rw [M.length,h];grind)
  have j : pairing m.faces (M.W v) (diff z (M.Z q))=
      pairing m.faces (M.W u) (diff z (M.Z q))-
      M.side u*pairing m.faces (M.W q) (diff z (M.Z q)) := by
    unfold pairing;rw [←sumScale,←sumDiff]
    apply congrArg (total m.faces);funext i;unfold v;rw [M.lw];grind
  rw [v0 _ d,u0] at j;grind

def solves (M : Model m) (A : K) (q : I → K) :=
  M.side q=1 ∧ (∀ i,M.W q i≠0) ∧ ∀ i,diag (m.atRow (M.W q) (M.Z q) i)=A

theorem equivalent (M : Model m) (norm : total m.faces (fun _ => A)=3) :
    m.RealRoot A x z ↔ ∃ q,M.W q=x ∧ M.Z q=z ∧ M.solves A q := by
  constructor
  · intro r
    obtain ⟨q,e,h⟩ := (M.frame x).mp r.normalized
    obtain ⟨p,w,t,l⟩ := M.corrected z q (M.orthogonal q h e r norm)
    have k := w.trans e
    refine ⟨p,k,t,l.trans h,?_,?_⟩
    · rw [k];exact r.finite
    · rw [k,t];exact r.area
  rintro ⟨q,rfl,rfl,h,f,a⟩
  exact ⟨(M.frame _).mpr ⟨q,rfl,h⟩,f,a,fun v hv => (M.descent q v hv).symm⟩

theorem liftUnique (M : Model m) (q r : I → K)
    (w : M.W q=M.W r) (z : M.Z q=M.Z r) : q=r := by
  have a := M.recover (diff q r)
    (by intro i;rw [Frames39.lin.sub M.W M.lw,w];grind)
    (by intro i;rw [Frames39.lin.sub M.Z M.lz,z];grind)
  funext i;have := a i;unfold diff at this;grind
#print axioms equivalent
#print axioms liftUnique
end Frames39.Model
