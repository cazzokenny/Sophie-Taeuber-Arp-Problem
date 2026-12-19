import Plus.Transfer73
import Plus.TransferPhysical
import Plus.FitTheorem
open Contact Rect Join20
namespace Transfer19
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

/-- Use the untransposed Study 07 board of platers and contributors.
The coordinates are read from the same source as Exact.exists24. -/
def rect (D : Int) (r : Exact.Rect) : Box :=
  ⟨frac D r.a,frac D (r.a+r.u),frac D r.b,frac D (r.b+r.v)⟩

def point (D : Int) (x y : Rat) : Poly.Cell :=
  ⟨index D x,index D y,index D x+index D y,by omega,by omega⟩

variable {D : Int} {r : Exact.Rect} {rs : List Exact.Rect}
theorem normLengths (h : 0<D) (r : Exact.Rect) :
    (rect D r).w*D=(r.u:Rat) ∧ (rect D r).h*D=(r.v:Rat) := by
  simp only [Box.w,Box.h,rect,subMul,fracMul h,Rat.intCast_add];grind

theorem normalizedValid (h : 0<D) (r : Exact.Rect)
    (bounds : 0≤r.a ∧ 0≤r.b ∧ r.a+r.u≤D ∧ r.b+r.v≤D)
    (pos : 0<r.u ∧ 0<r.v) : (rect D r).ok := by
  obtain ⟨a,b,c,d⟩ := bounds
  obtain ⟨i,j,k⟩ := validSpan h a (by omega : r.a<r.a+r.u) c
  exact ⟨i,j,k,validSpan h b (by omega) d⟩

theorem normMass (h : 0<D) (x y : Rat)
    (w : ∀ r∈rs, (rect D r).ok) :
    total (rs.map (rect D)) (weight (step x) (step y)) =
      (Poly.mass (point D x y) (rs.map (Exact.place 1 1)):Rat) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forall_mem_cons] at w
    rw [List.map_cons,cons,indicator _ _ w.1,ih w.2,List.map_cons,Poly.mass,Rat.intCast_add,
      Poly.Box.ind,Exact.place]
    simp only [Exact.inRect]
    have a := inSpan h r.a (r.a+r.u) x
    have b := inSpan h r.b (r.b+r.v) y
    simp only [point,rect,Int.mul_one]
    split <;> split <;> simp only [Rat.intCast_zero,Rat.intCast_one] <;> grind

theorem normCover (h : 0<D) (w : ∀ r∈rs, (rect D r).ok)
    (c : Poly.Covers (Peel.tile D D 0) (rs.map (Exact.place 1 1))) :
    covers (rs.map (rect D)) := by
  intro x y
  rw [mass,normMass h x y w,c,unitBox,Poly.Box.ind]
  have a := inUnit h x
  have b := inUnit h y
  have k : (Peel.tile D D 0).has (point D x y) ↔ Join20.unit x y := by
    simp only [Join20.unit,Poly.Box.has,Peel.tile,point]
    constructor
    · rintro ⟨s,t,u,v,_⟩
      exact ⟨(a.mpr ⟨s,t⟩).1,(a.mpr ⟨s,t⟩).2,b.mpr ⟨u,v⟩⟩
    rintro ⟨s,t,u,v⟩
    have := a.mp ⟨s,t⟩
    have := b.mp ⟨u,v⟩
    omega
  by_cases f : Join20.unit x y
  · rw [if_pos f,if_pos (k.mpr f),Rat.intCast_one];grind
  rw [if_neg f,if_neg (mt k.mp f),Rat.intCast_zero];grind

theorem normDiff (h : 0<D) (w : (rs.map Exact.Rect.u).Nodup) :
    Different (rs.map (rect D)) := by
  unfold List.Nodup at w
  rw [Different,List.pairwise_map]
  rw [List.pairwise_map] at w
  apply w.imp
  intro a b v eq
  apply v;apply Rat.intCast_inj.mp
  rw [←(normLengths h a).1,←(normLengths h b).1,eq]

theorem normArea (h : 0<D) (g : Exact.GoodRect r D) :
    ((24:Nat):Rat)*(rect D r).w*(rect D r).h=1 := by
  have p := Rat.intCast_pos.mpr h
  apply Two20.mulCancel (k:=(D:Rat)*D) (by have := Rat.mul_pos p p;grind)
  have e := Rat.intCast_inj.mpr g.2.2
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_ofNat] at e
  rw [←(normLengths h r).1,←(normLengths h r).2] at e
  rw [Rat.natCast_ofNat];grind
end Transfer19
