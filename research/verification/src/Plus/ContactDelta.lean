import Plus.SmallInclusion
import Plus.GridScale

/-! Mixed area for integral boxes on different scales. All linear tests use
integer arithmetic. The two scaled drawings have the same area per tile. -/
open Poly Few Mixed
namespace ContactOrder
set_option maxHeartbeats 2600000

inductive Normal | x | z | y | nx | nz | ny
deriving DecidableEq, Repr
open Normal

def opp : Normal → Normal
  | x => nx | z => nz | y => ny | nx => x | nz => z | ny => y
def dir : Normal → Nat
  | x | nx => 0 | z | nz => 1 | y | ny => 2

def level (p : Box) : Normal → Int
  | x => p.b | z => p.f | y => p.d | nx => -p.a | nz => -p.e | ny => -p.c
def len (p : Box) : Normal → Int
  | x => -p.c+p.f-p.b | z => p.b+p.d-p.f | y => p.f-p.a-p.d
  | nx => p.d-p.e+p.a | nz => -p.a-p.c+p.e | ny => -p.e+p.b+p.c

def dot6 (f g : Normal → Int) :=
  f x*g x+f z*g z+f y*g y+f nx*g nx+f nz*g nz+f ny*g ny

def delta (D s : Int) (r a : Box) (d : Normal) := level a d*D-level r d*s

def translation (f : Normal → Int) : Prop :=
  f z=f x+f y ∧ f nx= -f x ∧ f nz= -f z ∧ f ny= -f y

theorem twoNormals {f : Normal → Int} (t : translation f) {d e : Normal}
    (v : dir d ≠ dir e) (h : f d=0) (k : f e=0) : ∀ u, f u=0 := by
  have g : f x=0 ∧ f y=0 := by
    unfold translation at t
    cases d <;> cases e <;> simp only [dir] at v <;> omega
  intro u;unfold translation at t;cases u <;> omega

variable {s D : Int} {r a : Box}
theorem fromZero (h : ∀ u, delta D s r a u=0) : stretch D a=stretch s r := by
  have h0 := h x; have h1 := h z; have h2 := h y
  have h3 := h nx; have h4 := h nz; have h5 := h ny
  simp only [delta,level,stretch,Box.mk.injEq,Int.neg_mul] at *
  omega

private theorem expand (s D : Int) (r a : Box) :
    dot (C (support (stretch s r))) (support (stretch D a)) -
        area (support (stretch s r)) =
    ((s*dot6 (len r) (delta D s r a) : Int) : Rat) := by
  simp only [area,form,dot,C,support,stretch,len,level,delta,dot6,
    Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_neg]
  grind

theorem localBound (hs : 0<s) (hd : 0<D) (u : r.ok) (v : a.ok)
    (w : 0<r.area) (h : D^2*a.area=s^2*r.area) :
    0≤dot6 (len r) (delta D s r a) ∧
    (dot6 (len r) (delta D s r a)=0 → translation (delta D s r a)) := by
  have c := lengths (scaleOK hs u)
  have b := lengths (scaleOK hd v)
  have e : area (support (stretch D a))=area (support (stretch s r)) := by
    rw [areaEq,areaEq,scaleArea,scaleArea,h]
  have t : 0<area (support (stretch s r)) := by
    rw [areaEq,scaleArea]
    exact Rat.intCast_pos.mpr (Int.mul_pos (by have := Int.mul_pos hs hs;grind) w)
  have g : below (support (stretch D a)) (support (stretch D a)) := by unfold below;grind
  have l := mixed c b (Rat.le_of_lt t) (e.symm ▸ t) g
    (R:=area (support (stretch s r))) (by rw [e];grind)
  have m := expand s D r a
  constructor
  · have j : 0≤s*dot6 (len r) (delta D s r a) := Rat.intCast_nonneg.mp (by rw [←m];grind)
    exact Int.nonneg_of_mul_nonneg_right j hs
  intro z0
  rw [z0,Int.mul_zero,Rat.intCast_zero] at m
  obtain ⟨i,j,g0,g1,g2,g3,g4,g5⟩ := equalScale c b rfl e g t (by grind)
  unfold translation
  simp only [support,stretch,Rat.intCast_mul] at g0 g1 g2 g3 g4 g5
  repeat' apply And.intro
  all_goals
    apply Rat.intCast_inj.mp
    simp only [delta,level,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_neg]
    grind

end ContactOrder
