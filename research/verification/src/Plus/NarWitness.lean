import Plus.NarStrips
namespace Patch15
open Narrow
set_option maxHeartbeats 2000000

structure Code where
  side : Int
  area : Int
  w : Int
  r : Int
  start : Box
  outer : List Move
  middle : Box
  inner : List Move
  last : Box
  s : Int
  t : Int

def Code.keys (c : Code) := labels c.inner ++ finish c.last c.s c.t
def Code.omit (c : Code) := Key.trap c.w :: labels c.outer

def Code.setup (c : Code) (r : Row) :=
  0<c.side ∧ c.side%D=0 ∧ 0<c.area ∧
  D*c.w=c.side*r.f ∧ 2*D*c.r=c.side*(2*D+4*r.f-2*r.a-2*r.e) ∧
  prime*c.area=3*c.side^2 ∧
  c.start.x=c.w ∧ c.w<c.r-c.start.y ∧ c.w*(2*(c.r-c.start.y)-c.w)=2*c.area ∧
  c.w*(2*c.r-c.w)=2*r.k*c.area ∧ c.middle.area=139*c.area ∧
  Tip c.area c.last c.s c.t
instance (c : Code) (r : Row) : Decidable (Code.setup c r) := by
  unfold Code.setup;infer_instance

def Code.path (c : Code) :=
  check c.area c.middle c.start c.outer &&
  check c.area c.last c.middle c.inner &&
  c.inner.all (fun m => decide (m.n=1)) &&
  c.outer.any (fun m => decide (1<m.n))

def Code.unique (c : Code) : Prop := c.keys.Nodup ∧ ∀ x∈c.omit, x∉c.keys

/-- The inner box has a tiling of its own and can be left unsplit until
    the other cuts are made. The outer list records all the remaining units. -/
def Featured (r : Row) (N : Int) :=
  OnGrid r N ∧ ∃ (w b A : Int) (mid : Box) (out ins : List Key),
    Inputs r N w b A ∧ mid.area=139*A ∧
    Tiles A mid ins ∧ ins.length=139 ∧ ins.Nodup ∧
    (∀ x∈out, x∉ins) ∧ ¬out.Nodup ∧
    (∀ ys, Tiles A mid ys → Sector A w b (out++ys)) ∧
    Sector A w b (out++ins) ∧ ((out++ins).length:Int)=r.k

theorem featured {c : Code} {r : Row} (h : c.setup r) (p : c.path=true) (s : c.unique) :
    Featured r c.side := by
  obtain ⟨l,d,a,u,v,y,z,o,e,full,f,t⟩ := h
  unfold Code.path at p
  simp only [Bool.and_eq_true] at p
  obtain ⟨⟨⟨g,j⟩,w⟩,k⟩ := p
  have M : Tiles c.area c.middle c.keys := by
    have tmp := chain j _ (Tiles.tip t)
    rw [simple w] at tmp;exact tmp
  have N : c.keys.length=139 := by
    have x : (c.keys.length:Int)=139 :=
      Int.eq_of_mul_eq_mul_right (show c.area≠0 by omega) (M.size.2.2.symm.trans f)
    omega
  let outside := Key.trap c.w::units c.outer
  have all (ys) (q : Tiles c.area c.middle ys) :
      Sector c.area c.w c.r (outside++ys) := .leg z o e (chain g ys q)
  have Q := all _ M
  have C := Q.count
  have size : ((outside++c.keys).length:Int)=r.k :=
    Int.eq_of_mul_eq_mul_right (show 2*c.area≠0 by omega) (by grind)
  have grid : OnGrid r c.side := by
    have q := Int.dvd_of_emod_eq_zero d
    exact ⟨l,fun x _ => Int.dvd_mul_of_dvd_left q⟩
  refine ⟨grid,c.w,c.r,c.area,c.middle,outside,c.keys,⟨u,v,y⟩,f,M,N,s.1,?_,?_,all,Q,size⟩
  · intro x b
    apply s.2 x
    rcases List.mem_cons.mp b with b|b
    · exact List.mem_cons.mpr (.inl b)
    exact List.mem_cons_of_mem _ (represented b)
  · exact fun q => repeated k (List.nodup_cons.mp q).2
end Patch15
