import Plus.StepSelLimit
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

variable {q n : Nat} {d e f i j : Int} {R : Type} [CommRing R]

def Fits (d e f i j : Int) (w : Four R) :=
  (d:R)*(w.x*w.x)+(i:R)*(w.t*w.t)=(e:R)*(w.y*w.y) ∧
  (d:R)*(w.x*w.x)+((i+j:Int):R)*(w.t*w.t)=(f:R)*(w.z*w.z)

def Live (w : Four R) := w.t≠0 ∨ w.x≠0 ∨ w.y≠0 ∨ w.z≠0
def HasPoint (R : Type) [CommRing R] (d e f i j : Int) :=
  ∃ w : Four R, Live w ∧ Fits d e f i j w

def UnitOne (q : Nat) (w : Four Int) :=
  ¬(q:Int)∣w.t ∨ ¬(q:Int)∣w.x ∨ ¬(q:Int)∣w.y ∨ ¬(q:Int)∣w.z
def ModSol (q k : Nat) (d e f i j : Int) (w : Four Int) :=
  Equations q k d e f i j w.t w.x w.y w.z

theorem term (q n : Nat) (d : Int) {x : Z q} {y : Int} (u : Cong q n (x.res n) y) :
    Cong q n (((d:Z q)*(x*x)).res n) (d*y^2) := by
  rw [show y^2=y*y by grind]
  exact (Z.valM _ _ _).trans ((Z.valC _ _ _).mul ((Z.valM _ _ _).trans (u.mul u)))

theorem bridge {w : Four (Z q)} {b : Four Int} (h : Close q n (residues w n) b) :
    ModSol q n d e f i j b ↔
      Cong q n (((d:Z q)*(w.x*w.x)+(i:Z q)*(w.t*w.t)).res n) (((e:Z q)*(w.y*w.y)).res n) ∧
      Cong q n (((d:Z q)*(w.x*w.x)+((i+j:Int):Z q)*(w.t*w.t)).res n) (((f:Z q)*(w.z*w.z)).res n) := by
  have p := term q n d (x:=w.x) h.2.1
  have u := (Z.valA _ _ n).trans (p.add (term q n i (x:=w.t) h.1))
  have v := (Z.valA _ _ n).trans (p.add (term q n (i+j) (x:=w.t) h.1))
  have a := term q n e (x:=w.y) h.2.2.1
  have c := term q n f (x:=w.z) h.2.2.2
  constructor
  · rintro ⟨k,l⟩
    exact ⟨u.trans ((show Cong q n _ _ from k).trans a.symm),
      v.trans ((show Cong q n _ _ from l).trans c.symm)⟩
  rintro ⟨k,l⟩
  exact ⟨u.symm.trans (k.trans a),v.symm.trans (l.trans c)⟩

theorem projectToIntegral (q : Nat) [Place q] (h : Projective q d e f i j) :
    ∃ w : Four (Z q), UnitOne q (residues w 1) ∧ Fits d e f i j w := by
  have a (n : Nat) : ∃ b : Four Int, UnitOne q b ∧ ModSol q n d e f i j b := by
    obtain ⟨t,x,y,z,g,k⟩ := h n
    exact ⟨⟨t,x,y,z⟩,g,k⟩
  let F (n : Nat) := Classical.choose (a n)
  have g (n : Nat) : UnitOne q (F n) ∧ ModSol q n d e f i j (F n) :=
    Classical.choose_spec (a n)
  obtain ⟨w,r⟩ := compact q F
  refine ⟨w,?_,?_⟩
  · obtain ⟨m,_,k⟩ := r 1
    have rel {x y : Int} (u : Cong q 1 x y) (t : ¬(q:Int)∣y) : ¬(q:Int)∣x := by
      unfold Cong at u;rw [M,Int.pow_one] at u
      exact fun h => t (Zig.viaD (Int.dvd_sub h u) (by grind))
    exact (g m).1.imp (rel k.1) (Or.imp (rel k.2.1) (Or.imp (rel k.2.2.1) (rel k.2.2.2)))
  have l (n : Nat) := by
    let m := Classical.choose (r n)
    have u : n≤m ∧ Close q n (residues w n) (F m) := Classical.choose_spec (r n)
    have z := (g m).2
    exact (bridge (d:=d) (e:=e) (f:=f) (i:=i) (j:=j) u.2).mp
      ⟨Int.dvd_trans (powerDiv _ u.1) z.1,Int.dvd_trans (powerDiv _ u.1) z.2⟩
  exact ⟨Z.ext (fun n => (l n).1),Z.ext (fun n => (l n).2)⟩
end Sel05
