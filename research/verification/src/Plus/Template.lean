import Plus.Area
/-! Study 07. The rectangle template is an external input from platers
and contributors. Its coordinates, coverage, area and scaling are checked. -/
open Poly Peel
namespace Exact
set_option maxHeartbeats 40000000
set_option maxRecDepth 18000
structure Rect where
  a : Int
  b : Int
  u : Int
  v : Int

def Rect.image (r : Rect) (x y : Int) :=
  move (tile (r.u*x) (r.v*y) 0) (r.a*x) (r.b*y)
def place (x y : Int) (r : Rect) := r.image x y
def project (x y : Int) (q : Cell) : Cell :=
  ⟨q.x/x,q.y/y,q.x/x+q.y/y,by omega,by omega⟩

theorem inRect (r : Rect) (x y : Int) (q : Cell) :
    (r.image x y).has q ↔ r.a*x≤q.x ∧ q.x<(r.a+r.u)*x ∧
        r.b*y≤q.y ∧ q.y<(r.b+r.v)*y := by
  have := q.low;have := q.high
  simp only [Rect.image,move,tile,Box.has,Int.add_mul];omega

theorem massRects (rs : List Rect) (x y : Int) (hx : 0<x) (hy : 0<y) (q : Cell) :
    mass q (rs.map (place x y)) = mass (project x y q) (rs.map (place 1 1)) := by
  induction rs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,mass,ih,place,Box.ind,inRect,project,Int.mul_one,
      Int.le_ediv_iff_mul_le hx,Int.le_ediv_iff_mul_le hy,
      Int.ediv_lt_iff_lt_mul hx,Int.ediv_lt_iff_lt_mul hy]
theorem rectCover {rs : List Rect} {D : Int} (h : Covers (tile D D 0) (rs.map (place 1 1)))
    (x y : Int) (hx : 0<x) (hy : 0<y) :
    Covers (tile (D*x) (D*y) 0) (rs.map (place x y)) := by
  intro q
  rw [massRects rs x y hx hy,h]
  have a : tile D D 0=(Rect.mk 0 0 D D).image 1 1 := by simp [tile,Rect.image,move]
  have b : tile (D*x) (D*y) 0=(Rect.mk 0 0 D D).image x y := by simp [tile,Rect.image,move]
  rw [a,b]
  simp only [Box.ind,inRect,project,Int.mul_one,Int.le_ediv_iff_mul_le hx,
    Int.le_ediv_iff_mul_le hy,Int.ediv_lt_iff_lt_mul hx,Int.ediv_lt_iff_lt_mul hy]

def board (b : Bool) : List Rect :=
  Frame.coords.map fun (x,y,u,v) => if b then ⟨y,x,v,u⟩ else ⟨x,y,u,v⟩
def dimD : Int := 4435200
def GoodRect (r : Rect) (D : Int) := 0<r.u ∧ 0<r.v ∧ 24*r.u*r.v=D*D
instance (r D) : Decidable (GoodRect r D) := by unfold GoodRect;infer_instance

theorem boardOK (b : Bool) :
    (∀ r ∈ board b, GoodRect r dimD) ∧
    (∀ p ∈ (board b).map (place 1 1), p.ok) ∧
    Balanced (tile dimD dimD 0) ((board b).map (place 1 1)) := by
  cases b <;> decide +kernel
theorem boardCover (b : Bool) (x y : Int) (hx : 0<x) (hy : 0<y) :
    Covers (tile (dimD*x) (dimD*y) 0) ((board b).map (place x y)) :=
  rectCover (balanced_covers (by decide +kernel) (boardOK b).2.1 (boardOK b).2.2) x y hx hy

def length (w : Rat) (r : Rect) := w*(r.u:Rat)/dimD
def entries (w : Rat) (b : Bool) := (board b).map (length w)
theorem edim : (0:Rat)<dimD := castPos (by decide)
theorem scaled {w : Rat} {d x : Int} (h : sc d (w/dimD) x) :
    sc d w (dimD*x) := by
  unfold sc at *
  rw [Rat.intCast_mul,h,← Rat.mul_assoc,Rat.mul_comm (dimD:Rat),
    Rat.div_mul_cancel (by have := edim;grind)]

theorem multiply {w : Rat} {d x : Int} (h : sc d (w/dimD) x) (r : Rect) :
    sc d (length w r) (r.u*x) := by
  unfold sc length at *
  simp only [Rat.intCast_mul,h,Rat.div_def];grind

theorem facts {w h A : Rat} (hw : 0<w) (hh : 0<h) (mass : w*h=24*A)
    {r : Rect} (good : GoodRect r dimD) :
    0<length w r ∧ 0<h*(r.v:Rat)/dimD ∧ length w r*(h*(r.v:Rat)/dimD)=A := by
  have s := Rat.inv_pos.mpr edim
  have p := Rat.mul_pos hw (castPos good.1)
  have q := Rat.mul_pos hh (castPos good.2.1)
  unfold length
  rw [Rat.div_def,Rat.div_def]
  refine ⟨Rat.mul_pos p s, Rat.mul_pos q s,?_⟩
  have k := congrArg (fun a : Int => (a:Rat)) good.2.2
  simp only [Rat.intCast_mul,Rat.intCast_ofNat] at k
  have c := Rat.mul_inv_cancel (dimD:Rat) (by have := edim;grind)
  calc
    _ = w*h*(r.u:Rat)*r.v*((dimD:Rat)⁻¹*(dimD:Rat)⁻¹) := by grind
    _ = A*(24*(r.u:Rat)*r.v)*((dimD:Rat)⁻¹*(dimD:Rat)⁻¹) := by rw [mass];grind
    _ = A*((dimD:Rat)*(dimD:Rat)⁻¹)^2 := by rw [k];grind
    _ = _ := by rw [c];grind
#print axioms boardCover
end Exact
