import Plus.FitCount
open Contact hiding side
open Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}


theorem allAtOnce {α : Type} (F : α → List Box) (l : List α) :
    Peel.eventually (fun d => ∀ i∈l,clear d (F i)) := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons i l ih =>
    refine ((clearAll (F i)).both ih).imp ?_
    intro d _ v
    exact List.forall_mem_cons.mpr v

def build (p m : Nat) (d : Int) (us vs zs : List Box) :=
  layout (p*d) (2*d) d (panels p m us) (panels p m vs) zs

def raw (p m : Nat) (us vs zs : List Box) :=
  zs++(panels p m us++panels p m vs)

structure Certified (p m : Nat) (d : Int) (zs : List Box) (ps : List Poly.Box) : Prop where
  grid : EqualGrid (p*d) p ps
  ends : Equality p (p*d) ps
  mark : ∃ C D,exceptions ps=[C,D] ∧ first (p*d) (2*d) C ∧ last (p*d) (2*d) D ∧ Poly.sides C=5
  original : extract (p*d) (2*d) d ps=zs
  length : zs.length=m+2

theorem realize (hp : Poly.IsPrime p) (hq : Poly.IsPrime (p+2)) (lp : 11≤p)
    (r : p=3*m+2) (l : 3≤m) (o : m%2=1) (H : Split20.Built p idx xs ys)
    {us vs : List Box} (u : Square m us) (v : Square m vs)
    (cl : clear d (raw p m us vs (join (side p) xs ys))) (hd : 0<d) :
    let zs := join (side p) xs ys
    let ps := build p m d us vs zs
    Certified p m d zs ps ∧ (Double p m us vs → Twice p ps) ∧
    ((us++vs).Pairwise (fun e f => e.w≠f.w) → Poly.Dissection (p*d) p ps) := by
  have U := make hd (show 2<p by omega)
  have z := core r l o H
  have a := enlarge r u
  have b := enlarge r v
  obtain ⟨g,e,j⟩ := assemble U r a b z cl
  have c := cl
  simp only [raw,clear,List.forall_mem_append] at c
  refine ⟨⟨g,sharp U g e,markers U z c.1 a b c.2.1 c.2.2 r,?_,z.len⟩,?_,?_⟩
  · exact recover U z (armEnd u r) (armEnd v r) cl
  · intro f;exact double U hp r u v z f cl (sublistDistinct r l o hq H u v f)
  intro w;exact perfect (by omega) g (j.distinct (joinedDistinct r l o hq H u v (panelsDistinct hp r u v w)))

theorem inject {qs : List Poly.Box} (U : Scale p d (p*d) (2*d))
    (f : Certified p m d xs ps) (g : Certified p m d ys qs) (e : Poly.SameLayout ps qs) :
    Equivalent (side p) xs ys := by
  have i := project U.leg U.less f.mark g.mark f.grid e d
  rw [f.original,g.original] at i;exact i

/-- Simultaneous denominator clearing over every admissible split.
The two square choices are shared. No enumeration of the large family
is performed in the proof. -/
theorem latticeFamilies (hp : Poly.IsPrime p) (hq : Poly.IsPrime (p+2)) (lp : 11≤p)
    (r : p=3*m+2) (l : 3≤m) (o : m%2=1) (u : Square m xs) (v : Square m ys) :
    Peel.eventually (fun d => ∃ F : choices m → List Poly.Box,
      (∀ i,EqualGrid (p*d) p (F i) ∧ Equality p (p*d) (F i) ∧
        (Double p m xs ys → Twice p (F i)) ∧
        ((xs++ys).Pairwise (fun e f => e.w≠f.w) → Poly.Dissection (p*d) p (F i))) ∧
      ∀ i j,Poly.SameLayout (F i) (F j) → i=j) := by
  obtain ⟨Z,h,_,q⟩ := families r l o
  apply (allAtOnce (fun i => raw p m xs ys (Z i)) (List.finRange ((m-1)/2))).imp
  intro d w c
  let F := fun i => build p m d xs ys (Z i)
  have v1 (i : choices m) : Certified p m d (Z i) (F i) ∧
      (Double p m xs ys → Twice p (F i)) ∧
      ((xs++ys).Pairwise (fun e f => e.w≠f.w) → Poly.Dissection (p*d) p (F i)) := by
    obtain ⟨as1,bs,h1,h2⟩ := h i
    have k := c i (List.mem_finRange _)
    unfold F
    rw [h2] at k ⊢
    exact realize hp hq lp r l o h1 u v k w
  refine ⟨F,fun i => ⟨(v1 i).1.grid,(v1 i).1.ends,(v1 i).2⟩,?_⟩
  exact fun i j e => q i j (inject (make w (by omega)) (v1 i).1 (v1 j).1 e)
end Fit20
