import Plus.SmallArms
import Plus.EqualMixed
open Poly Junction Mixed
namespace Few
set_option maxHeartbeats 1500000
variable {p q : Box}
def support (p : Box) : Six Rat := ⟨p.b,p.f,p.d,-p.a,-p.e,-p.c⟩
theorem areaEq (p : Box) : Mixed.area (support p)=p.area := by
  simp only [Mixed.area,form,C,dot,support,Box.area,Rat.intCast_sub,Rat.intCast_add,
    Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat]
  grind
theorem lengths (a : p.ok) : sides (C (support p)) := by
  unfold Box.ok at a
  simp only [Mixed.sides,C,support]
  repeat' apply And.intro
  all_goals
    simp only [←Rat.intCast_neg,←Rat.intCast_add,←Rat.intCast_sub]
    exact Rat.intCast_nonneg.mpr (by omega)

theorem included (a : p.ok) (b : q.ok) (h : ∀ t, p.has t → q.has t)
    (pos : 0<p.area) (e : p.area=q.area) : p=q := by
  have g := coordinates a h
  have s : below (support p) (support q) := by
    simp only [below,support,←Rat.intCast_neg,Rat.intCast_le_intCast];omega
  have F : dot (C (support q)) (support q)≤(p.area:Rat) := by
    change Mixed.area (support q)≤_
    rw [areaEq,e];exact Rat.le_refl
  obtain ⟨x,y,u,v,w,d,i,j⟩ := equalScale (lengths b) (lengths a)
    (by rw [areaEq,e]) (areaEq p) s (by simpa using Rat.intCast_lt_intCast.mpr pos) F
  have X : q.b-q.a=p.b-p.a := Rat.intCast_inj.mp (by
    simp only [support,Rat.intCast_sub] at u d ⊢;grind)
  have Y : q.d-q.c=p.d-p.c := Rat.intCast_inj.mp (by
    simp only [support,Rat.intCast_sub] at w j ⊢;grind)
  have Z : q.f-q.e=p.f-p.e := Rat.intCast_inj.mp (by
    simp only [support,Rat.intCast_sub] at v i ⊢;grind)
  cases p;cases q;simp only [Box.mk.injEq] at *;omega
#print axioms included
end Few
