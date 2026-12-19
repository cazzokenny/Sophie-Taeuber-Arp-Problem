import Plus.RailArms
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}

variable (H : Setting p s k t ps C D)
include H

def coreBox (s k t : Int) : Box := ⟨t-s,t+k,-s,s,t-s,t+k⟩
def upperLeft (s t : Int) : Box := ⟨-s,t-s,0,s,-s,t⟩

theorem membership (l : Large p) (m : q∈ps) {c : Cell} (h : q.has c) :
    (coreBox s k t).has c ↔ ¬moves q := by
  have f := Trident.inFrame H.g m h
  have v := place H l m
  simp only [coreBox,hex,Box.has,Arm,Core,moves] at f v h ⊢
  grind

theorem coreCover (l : Large p) : Covers (coreBox s k t) (ps.filter (fun q => decide (¬moves q))) := by
  intro c
  have w (L : List Box) (m : ∀ q∈L,q∈ps) :
      mass c (L.filter (fun q => decide (¬moves q)))=
        if (coreBox s k t).has c then mass c L else 0 := by
    induction L with
    | nil => simp [mass]
    | cons q L ih =>
      rw [List.forall_mem_cons] at m
      have i := fun (h : q.has c) => membership H l m.1 h
      rw [List.filter_cons];split <;> simp only [mass,ih m.2,Box.ind] <;> grind
  rw [w ps (fun _ a => a),H.g.cover]
  have i := H.left;have j := H.right
  simp only [coreBox,hex,Box.ind,Box.has];grind

theorem closedLeft (l : Large p) : HalfNet.closed ps (upperLeft s t) := by
  intro q m c d a b h
  have v := place H l m
  have j := Trident.inFrame H.g m b
  have := c.low;have := c.high;have := d.low;have := d.high
  have := H.g.side;have := H.cap.pos
  simp only [Arm,Core,upperLeft,Box.has,hex] at a b v h j ⊢
  omega

theorem stepSize (l : Large p) (h : (p:Int)=3*m+r) (v : r=1 ∨ r=2) :
    ∃ i : Int,0≤i ∧ i≤m ∧ (p:Int)*t=3*s*i := by
  have a := H.left;have b := H.right;have c := H.cap.pos;have d := H.g.side
  have u := l.lower
  by_cases o : t=0
  · exact ⟨0,by omega,by omega,by rw [o];grind⟩
  have x : (upperLeft s t).ok := by simp only [upperLeft,Box.ok];omega
  have y : upperLeft s t≠hex s := by
    intro e;have := congrArg Box.c e;simp only [upperLeft,hex] at this;omega
  obtain ⟨i,ip,_,fee⟩ := Trident.regionWeight H.g x y (by
    intro w a;simp only [upperLeft,Box.has,hex] at a ⊢;omega) (closedLeft H l)
  have z : (upperLeft s t).area=2*s*t := by simp only [upperLeft,Box.area];grind
  unfold Junction.weight at fee;rw [z] at fee
  have eq : (p:Int)*t=3*s*i := Int.eq_of_mul_eq_mul_left
    (show 2*s≠0 by omega) (by grind)
  have j := Int.mul_lt_mul_of_pos_left (show t<s by omega) (show 0<(p:Int) by omega)
  have r1 : 3*(i:Int)<p := by
    apply Int.lt_of_mul_lt_mul_left _ (show 0≤s by omega);grind
  exact ⟨i,by omega,by omega,eq⟩

/-- Integer-grid form of the four-arm description. Every tile, including
ones touching the midline, is assigned as a whole. -/
def Layout (s k m : Int) (p : Nat) (ps : List Box) (C D : Box) :=
  ∃ t i : Int,0≤t ∧ t+k≤s ∧ 0≤i ∧ i≤m ∧ (p:Int)*t=3*s*i ∧
    C.d=s ∧ D.c= -s ∧ C.a=t-s ∧ C.f=t+k ∧ D.e=t-s ∧ D.b=t+k ∧
    Covers (coreBox s k t) (ps.filter (fun q => decide (¬moves q))) ∧
    ∀ q∈ps,(¬moves q ∧ Core s k t q) ∨ Arm s k t q

omit H in
theorem layoutOfAligned (l : Large p) (g : EqualGrid s p ps) (e : exceptions ps=[C,D])
    (f : Caps C D k) (h : (p:Int)=3*m+r) (v : r=1 ∨ r=2)
    (a : Aligned s k C D) : Layout s k m p ps C D := by
  obtain ⟨t,b,c,d,i,j,n,o,u⟩ := a
  have H : Setting p s k t ps C D := ⟨g,e,f,b,c,d,i,j,n,o,u⟩
  obtain ⟨a1,a2,a3,a4⟩ := stepSize H l h v
  exact ⟨t,a1,b,c,a2,a3,a4,d,i,j,n,o,u,coreCover H l,fun _ m => place H l m⟩
end Rail20
