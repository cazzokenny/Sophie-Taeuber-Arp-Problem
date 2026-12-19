import Plus.SkewRaw
open Std Lean.Grind
namespace Frames39
open Minty Slice
set_option maxHeartbeats 1550000
variable {K I : Type} [Field K]
structure Lift (D : Support I K) where
  T : Vec I K → Vec I K
  lin : mapsLin T
  hit : ∀ q, D.W (T (D.W q))=D.W q

theorem Support.hasLift (D : Support I K) : Nonempty (Lift D) := by
  obtain ⟨T,l,k⟩ := splitting D.L _ D.lw
  exact ⟨T,l,fun q => k q (fun i h => False.elim (h (D.all i)))⟩
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
namespace Lift
variable {D : Support I K} (H : Lift D)

def plane : Slice I K where
  faces := D.L
  all := D.all
  points := fun x => ∃ q,D.W q=x ∧ D.side q=1
  dirs := fun x => ∃ q,D.W q=x ∧ D.side q=0
  parallel := by
    rintro _ _ ⟨q,rfl,u⟩ ⟨r,rfl,v⟩
    exact ⟨diff q r,D.lw.sub _ _,by rw [D.lengthSub,u,v];grind⟩
  R := fun x => D.R (H.T x)
  S := fun x => D.S (H.T x)
  omega := fun x y => D.omega (H.T x) (H.T y)
  rowR := by intro x y i;rw [H.lin.sub,D.lr.sub];rfl
  rowS := by intro x y i;rw [H.lin.sub,D.ls.sub];rfl
  skew := by intro v _;exact D.alternating _
  linear := by
    intro v x y
    rw [show diff x y=move x y (-1) by funext i;unfold diff move;grind,H.lin,D.right];grind

theorem affinePlane : Affine H.plane := by
  constructor
  · rintro _ _ t ⟨x,rfl,l⟩ ⟨y,rfl,p⟩
    exact ⟨move x y t,D.lw x y t,by rw [D.length,l,p];grind⟩
  · intro x y t i;dsimp only [plane];rw [H.lin,D.lr];rfl
  · intro x y t i;dsimp only [plane];rw [H.lin,D.ls];rfl
  intro x v t;dsimp only [plane]
  rw [show diff (move x v t) x=move (fun _ => 0) v t by funext;unfold diff move;grind,
    H.lin,D.left]
  have a : D.omega (H.T (fun _ => 0)) (H.T x)=0 := by
    have k := D.left (H.T (fun _ => 0)) (H.T (fun _ => 0)) (H.T x) 1
    rw [←H.lin,show move (fun _ : I => (0:K)) (fun _ => 0) 1=(fun _ => 0)
      by funext;unfold move;grind] at k;grind
  rw [a];grind

theorem pair : Bilinear H.plane := by
  constructor
  · intro x y;dsimp only [plane]
    rw [show diff x y=move x y (-1) by funext;unfold diff move;grind,H.lin,D.left,D.alternating]
    grind
  intro v x y t;dsimp only [plane];rw [H.lin,D.right]

theorem firstLinear (x : Vec I K) : Minty.linear (fun v => H.plane.omega v x) := by
  intro v y t;dsimp only [plane];rw [H.lin,D.left]

theorem readings (q : Vec I K) :
    H.plane.R (D.W q)=D.R q ∧ H.plane.S (D.W q)=D.S q := by
  obtain ⟨_,r,s,_⟩ := D.descends (H.hit q)
  exact ⟨r,s⟩

def model : Model H.plane where
  W := D.W
  Z := D.Z
  side := D.side
  lw := D.lw.coord
  lz := D.lz.coord
  length := fun x c y => D.length x y c
  recover := fun q w z => D.recover q w z (D.vanishing q w).2.1 (D.vanishing q w).2.2
  once := D.nodup
  frame := fun _ => Iff.rfl
  tangent := fun q l => ⟨q,rfl,l⟩
  area := by
    intro q
    obtain ⟨r,s⟩ := H.readings q
    dsimp only [diag,atRow];rw [r,s];exact D.area q
  descent := by
    rintro q _ ⟨v,rfl,l⟩
    obtain ⟨a,_,_,_⟩ := D.descends (H.hit v)
    obtain ⟨_,r,s,j⟩ := D.descends (H.hit q)
    dsimp only [plane];rw [j,Support.omega,H.hit,a,l,r,s];grind
#print axioms model
end Lift
end Frames39
