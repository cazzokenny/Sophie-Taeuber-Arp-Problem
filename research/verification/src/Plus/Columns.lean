import Plus.OneSided
open Contact Poly Peel
namespace Thin
set_option maxHeartbeats 1600000
/-- The two switch coordinates in increasing order. The top changes
from horizontal to falling. The bottom changes from falling to horizontal.
Their order has no effect on the height profile. -/
structure Band where
  l : Rat
  m : Rat
  v : Rat
  r : Rat
  H : Rat
  w : Nat
def Band.last (a : Band) (δ : Rat) := a.H+2*δ*(a.m-a.l-(a.r-a.v))
def Band.valid (a : Band) (δ : Rat) :=
  0≤a.l ∧ a.l<a.r ∧ a.r≤1 ∧ a.l≤a.m ∧ a.m≤a.v ∧ a.v≤a.r ∧
  a.w=(a.r-a.l)*a.H+δ*((a.r-a.l)^2-(a.r-a.m)^2-(a.r-a.v)^2)
def Band.flat (a : Band) := a.l=a.m ∧ a.v=a.r
def Band.column (a : Band) (δ x : Rat) :=
  a.H*step a.l x - a.last δ*step a.r x+
    (2*δ)*(ramp a.l x-ramp a.m x-ramp a.v x+ramp a.r x)
def sign (x : Rat) (a : Band) := step a.l x-step a.m x-step a.v x+step a.r x
def jump (δ x : Rat) (a : Band) := stamp x a.l a.H-stamp x a.r (a.last δ)
def board (k : Nat) (δ : Rat) : Band := ⟨0,0,0,1,k+δ,k⟩
def Cover (k : Nat) (δ : Rat) (xs : List Band) :=
  ∀ x, total xs (fun a => a.column δ x)=(board k δ).column δ x

theorem bandJet (δ x : Rat) (a : Band) : Jet x (a.column δ) (2*δ*sign x a) (jump δ x a) := by
  have e := (((stepJet x a.l).scale a.H).sub ((stepJet x a.r).scale (a.last δ))).add
    (((((rampJet x a.l).sub (rampJet x a.m)).sub (rampJet x a.v)).add (rampJet x a.r)).scale (2*δ))
  have s : a.H*0-a.last δ*0+(2*δ)*(step a.l x-step a.m x-step a.v x+step a.r x)=
      2*δ*sign x a := by unfold sign;grind
  have j : a.H*stamp x a.l 1-a.last δ*stamp x a.r 1+(2*δ)*(0-0-0+0)=jump δ x a := by
    unfold jump stamp;grind
  rw [s,j] at e
  exact e

variable {k : Nat} {δ : Rat} {xs : List Band}
theorem balances (c : Cover k δ xs) (d : 0<δ) (x : Rat) :
    total xs (sign x)=sign x (board k δ) ∧ total xs (jump δ x)=jump δ x (board k δ) := by
  have a := Jet.sum (x:=x) xs (fun t => t.column δ) (fun t => 2*δ*sign x t)
    (jump δ x) (bandJet δ x)
  have w := a.unique (bandJet δ x (board k δ)) c
  rw [times] at w
  exact ⟨canc (x:=2*δ) (by grind) (by grind),w.2⟩

theorem ends (c : Cover k δ xs) (d : 0<δ) (f : Rat → Rat) :
    total xs (fun a => f a.r*a.last δ - f a.l*a.H)=f 1*(k-δ)-f 0*(k+δ) := by
  let z := board k δ
  let points := xs.map (fun a : Band => (a.l,a.r,a.H,a.last δ))
  let e0 : Rat × Rat × Rat × Rat := (z.l,z.r,-z.H,-z.last δ)
  have eq (g : Rat → Rat → Rat) :
      total points (fun e => g e.1 e.2.2.1)-total points (fun e => g e.2.1 e.2.2.2)=
      total xs (fun a => g a.l a.H-g a.r (a.last δ)) := by
    rw [minus xs (fun a => g a.l a.H) (fun a => g a.r (a.last δ))]
    simp [points,total,Function.comp_def]
  have h := byLabels (e0::points) Prod.fst (fun e => e.2.1) (fun e => e.2.2.1) (fun e => e.2.2.2)
    (by
      intro l
      have t := eq (stamp l)
      have q := (balances c d l).2
      unfold jump at q
      rw [q] at t
      rw [cons,cons]
      dsimp only [e0,z] at *
      unfold stamp at *;grind) f
  have t := eq (fun p a => f p*a)
  rw [cons,cons] at h
  dsimp only [e0,z,board,Band.last] at h
  rw [minus xs (fun a => f a.l*a.H) (fun a => f a.r*a.last δ)] at t
  rw [minus xs (fun a => f a.r*a.last δ) (fun a => f a.l*a.H)]
  grind
end Thin
