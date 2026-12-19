import Plus.CrownMatrix
open Std Lean.Grind LinearProof
namespace Perim08
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]
open Poly.Spectrum
variable {I : Type}
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem polarSum (l : List I) (u v : I → Triple K) :
    total (fun i => normD (tadd (u i) 1 (v i))) l =
    total (fun i => normD (u i)) l + total (fun i => normD (v i)) l +
      2*total (fun i => dotD (u i) (v i)) l := by
  induction l with
  | nil => simp only [total];grind
  | cons i l ih =>
    simp only [total,ih];simp only [tadd,dotD,normD];grind

theorem polarScalar (l : List I) (x y : I → K) :
    total (fun i => (plus x 1 y i)^2) l =
    total (fun i => (x i)^2) l + total (fun i => (y i)^2) l +
      2*total (fun i => x i*y i) l := by
  induction l with
  | nil => simp only [total];grind
  | cons i l ih =>
    simp only [total,ih,plus] at ih ⊢;grind

theorem polarization (w : MatrixData I K) (x y : I → K) :
    total (fun i => dotD (w.A x i) (w.A y i)) w.ids+w.b x*w.b y =
      total (fun i => x i*y i) w.ids := by
  have t := w.isometry (plus x 1 y)
  simp only [w.linear,w.row,polarSum,polarScalar] at t
  have u := w.isometry x
  have v := w.isometry y
  grind

variable (a : Atlas) (m : a.fits K)

theorem Atlas.signedArea (x : a.Tile → K) (i : a.Tile) :
    (a.matrix m).area x i =
      6*total Side.cross (a.atFace (a.back m x) i.val).edges := by
  rw [←Face.shoelace]
  have t := (a.atFace (a.back m x) i.val).localLaw
  have p := a.right m x i
  change _ - normD (a.atFace (a.back m x) i.val).dev=_
  unfold per at p
  rw [p] at t
  grind

theorem Atlas.realAndSimple (q x v : a.Tile → K) (hq : ∀i,0<q i)
    (h : (a.matrix m).complexRoot q x v) :
    v=(fun _ => 0) ∧ (∀i,x i≠0) ∧
    (∀b c,∃r s,(a.matrix m).complexJ x v r s=(b,c) ∧
      ∀t u,(a.matrix m).complexJ x v t u=(b,c) → t=r ∧ u=s) ∧
    (∀y w,(a.matrix m).complexRoot q y w → (∀i,0<x i*y i) → x=y ∧ v=w) :=
  (a.matrix m).simple q x v hq h
end Perim08
