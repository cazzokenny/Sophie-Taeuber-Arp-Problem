import Plus.Ring65Shape
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

/-- A four-sided core and a ray from every corner. All area information
is recorded by the same meter, even after changing coordinates. -/
structure Shell (s : Int) (k : Nat) (F : Gates) (v w x y : V) (i j d f r₁ r₂ r₃ r₄ : D) : Prop where
  meter : Meter s k F
  a : Deep (hex s) v
  b : Deep (hex s) w
  c : Deep (hex s) x
  z : Deep (hex s) y
  ab : Wall F v i w
  bc : Wall F w j x
  cz : Wall F x d y
  za : Wall F y f v
  ra : Beam F v r₁
  rb : Beam F w r₂
  rc : Beam F x r₃
  rz : Beam F y r₄

def Model (s : Int) (k : Nat) (i j d f r₁ r₂ r₃ r₄ : D) :=
  ∃F v w x y, Shell s k F v w x y i j d f r₁ r₂ r₃ r₄
abbrev Layout (s : Int) (k : Nat) (j r₁ r₂ r₃ r₄ : D) :=
  Model s k E j W S r₁ r₂ r₃ r₄

theorem Frame.model (r : Frame s k F v w x y i j d f)
    (a : Beam F v r₁) (b : Beam F w r₂) (c : Beam F x r₃) (z : Beam F y r₄) :
    Model s k i j d f r₁ r₂ r₃ r₄ :=
  ⟨_,_,_,_,_,r.land.meter,r.a,r.b,r.c,r.z,r.ab,r.bc,r.cz,r.za,a,b,c,z⟩

theorem Shell.roll (a : Shell s k F v w x y i j d f r₁ r₂ r₃ r₄) :
    Shell s k F w x y v j d f i r₂ r₃ r₄ r₁ :=
  ⟨a.meter,a.b,a.c,a.z,a.a,a.bc,a.cz,a.za,a.ab,a.rb,a.rc,a.rz,a.ra⟩

theorem Shell.rot (a : Shell s k F v w x y i j d f r₁ r₂ r₃ r₄) :
    Shell s k (rotate F) (spin v) (spin w) (spin x) (spin y)
      (nxt i) (nxt j) (nxt d) (nxt f) (nxt r₁) (nxt r₂) (nxt r₃) (nxt r₄) :=
  ⟨a.meter.rot,dspin a.a,dspin a.b,dspin a.c,dspin a.z,a.ab.rot,a.bc.rot,
    a.cz.rot,a.za.rot,a.ra.rot,a.rb.rot,a.rc.rot,a.rz.rot⟩

theorem Shell.neg (a : Shell s k F v w x y i j d f r₁ r₂ r₃ r₄) :
    Shell s k (negF F) (negV v) (negV w) (negV x) (negV y)
      (rev i) (rev j) (rev d) (rev f) (rev r₁) (rev r₂) (rev r₃) (rev r₄) :=
  ⟨a.meter.neg,dneg a.a,dneg a.b,dneg a.c,dneg a.z,a.ab.neg,a.bc.neg,
    a.cz.neg,a.za.neg,a.ra.neg,a.rb.neg,a.rc.neg,a.rz.neg⟩

theorem Shell.mirror (a : Shell s k F v w x y i j d f r₁ r₂ r₃ r₄) :
    Shell s k (rf F) (rv v) (rv y) (rv x) (rv w)
      (rd (rev f)) (rd (rev d)) (rd (rev j)) (rd (rev i)) (rd r₁) (rd r₄) (rd r₃) (rd r₂) := by
  have b {v : V} (h : Deep (hex s) v) : Deep (hex s) (rv v) := by
    simp only [Deep,hex,rv,V.z] at *;omega
  have o := a.meter.loc
  exact ⟨a.meter.reflect,b a.a,b a.z,b a.c,b a.b,(a.za.back o).reflect,(a.cz.back o).reflect,
    (a.bc.back o).reflect,(a.ab.back o).reflect,a.ra.reflect,a.rz.reflect,a.rc.reflect,a.rb.reflect⟩

theorem half (r : Layout s k N r₁ r₂ r₃ r₄) :
    Layout s k N (rev r₃) (rev r₄) (rev r₁) (rev r₂) := by
  obtain ⟨_,_,_,_,_,a⟩ := r;exact ⟨_,_,_,_,_,a.roll.roll.neg⟩

theorem flipP (r : Layout s k N r₁ r₂ r₃ r₄) :
    Layout s k N (rev (rd r₁)) (rev (rd r₄)) (rev (rd r₃)) (rev (rd r₂)) := by
  obtain ⟨_,_,_,_,_,a⟩ := r;exact ⟨_,_,_,_,_,a.mirror.neg⟩

def tilt (d : D) := nxt (nxt (rev (rd d)))
theorem flipT (r : Layout s k L r₁ r₂ r₃ r₄) :
    Layout s k L (tilt r₂) (tilt r₁) (tilt r₄) (tilt r₃) := by
  obtain ⟨_,_,_,_,_,a⟩ := r;exact ⟨_,_,_,_,_,a.roll.mirror.neg.rot.rot⟩
#print axioms flipT

end Ring65
