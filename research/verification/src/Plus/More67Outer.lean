import Plus.More67Section
namespace More67.Scale
open Poly Narrow
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
variable {k m R x a b u v r s z i j L n Q D H J h S G U A B C : Nat}

theorem gapReduce (p : 0<G) (g : L=J+D ∨ J=L+D) (x : L=G*A) (y : J=G*B) :
    ∃C, D=G*C ∧ (A=B+C ∨ B=A+C) := by
  have ul : G∣L := ⟨A,x⟩
  have uj : G∣J := ⟨B,y⟩
  have f : G∣D := by
    rcases g with z|z
    · exact (Nat.dvd_add_iff_right uj).mpr (by rw [←z];exact ul)
    exact (Nat.dvd_add_iff_right ul).mpr (by rw [←z];exact uj)
  obtain ⟨C,l⟩ := f
  refine ⟨C,l,?_⟩
  rw [x,y,l,←Nat.mul_add,←Nat.mul_add] at g
  exact g.imp (Nat.eq_of_mul_eq_mul_left p) (Nat.eq_of_mul_eq_mul_left p)

theorem clearBase (p : 0<G) (e : R=G*U) (y : L=prime*G*A)
    (q : x*L=96*m*prime*R^2) : x*A=96*m*G*U^2 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0<prime) p)
  rw [show prime*G*(x*A)=x*L by rw [y];ac_rfl,q,e,Nat.mul_pow,Nat.pow_two G]
  ac_rfl

theorem depthBound (gp : 0<G) (mp : 0<U) (e : R=G*U) (cap : x≤48*k*R)
    (z : x*A=96*m*G*U^2) : 2*m*U≤k*A := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0<48) gp) mp)
  rw [show 48*G*U*(2*m*U)=x*A by rw [z];grind,
    show 48*G*U*(k*A)=48*k*R*A by rw [e];ac_rfl]
  exact Nat.mul_le_mul_right _ cap

theorem bySubtraction (gp : 0<G) (t : D+H=x) (e : D=prime*G*C)
    (l : x*A=96*m*G*U^2) (r : H*B=96*h*G*U^2) :
    96*U^2*(m*B)=96*U^2*(h*A)+prime*(A*B*C) := by
  apply Nat.eq_of_mul_eq_mul_left gp
  calc
    _ = x*A*B := by rw [l];ac_rfl
    _ = H*B*A+G*(prime*(A*B*C)) := by rw [←t,e];grind
    _ = _ := by rw [r,Nat.mul_add G];congr 1;ac_rfl

theorem Retained.chord (p : Width k m R x a b) (w : Retained m R x L D H J h)
    (scale : k*S=R) (lp : 0<L) (bound : L≤2*(prime*R)) (e : x*L=96*m*prime*R^2)
    (d : R*prime∣a*b*D) : ∃U A B C, Common k S U ∧ Chord k U A B C m h := by
  have t : R*prime∣a*b*L := by
    rw [show a*b*L=b*(a*L) by ac_rfl,p.sumBase e,Nat.mul_comm prime R]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  have v : R*prime∣a*b*J := by
    rcases w.gap with g|g
    · rw [g,Nat.mul_add] at t;exact (Nat.dvd_add_iff_left d).mpr t
    rw [g,Nat.mul_add];exact Nat.dvd_add t d
  have np : ¬prime∣a*b := fun f => Nat.ne_of_gt prime_ok.1 (p.unit.symm.eq_one_of_dvd f)
  obtain ⟨q,f,l⟩ := extract np t
  obtain ⟨z,r,j⟩ := extract np v
  obtain ⟨G,U,A,B,gp,up,ru,qa,zb,cop⟩ := normalize p.rp q z
  obtain ⟨g,unit⟩ := consume gp ru scale qa zb cop l j p.factors
  have al : L=prime*G*A := by rw [f,qa,Nat.mul_assoc]
  have bl : J=prime*G*B := by rw [r,zb,Nat.mul_assoc]
  have pg := Nat.mul_pos (by decide : 0<prime) gp
  obtain ⟨C,cl,sub⟩ := gapReduce pg w.gap al bl
  have pos {n x : Nat} (h : n=prime*G*x) (u : 0<n) : 0<x :=
    Nat.pos_of_dvd_of_pos (show x∣n from ⟨_,h.trans (Nat.mul_comm _ _)⟩) u
  have lim {n x : Nat} (f : n=prime*G*x) (s : n≤2*(prime*R)) : x≤2*U := by
    apply Nat.le_of_mul_le_mul_left _ pg
    rw [←f,show prime*G*(2*U)=2*(prime*R) by rw [ru];ac_rfl]
    exact s
  have upper := clearBase gp ru al e
  have lower := clearBase gp ru bl w.area
  refine ⟨U,A,B,C,g,up,pos al lp,pos bl w.pos,pos cl w.distance,lim al bound,lim bl w.limit,
    sub,?_,subcop p.unit unit (Nat.dvd_refl _),cop,
    ⟨w.weight.1,w.weight.2,p.weights.2⟩,depthBound gp up ru p.limit upper,
    bySubtraction gp w.add cl upper lower⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=G)
  rw [show G*(prime*C)=D by rw [cl];ac_rfl,show G*(48*k*U)=48*k*R by rw [ru];ac_rfl]
  have := w.height
  have := w.add
  have := p.limit
  omega

theorem Section.reduce (p : Width k m R x a b) (t : Section m R x u v r s z i j)
    (e : k*S=R) : ∃U A B C h, Common k S U ∧ Chord k U A B C m h := by
  obtain ⟨D,H,J,h,w,f⟩ := t.pick p
  have l := t.long
  have c := t.cap
  have q := t.short
  have s1 := t.sp
  obtain ⟨U,A,B,C,g,b⟩ := w.chord p e (by omega) (by omega) t.whole f
  exact ⟨U,A,B,C,h,g,b⟩
end More67.Scale
