import Plus.Parameters73
open Poly Poly.Lengths Peel
namespace Exact.Data
set_option maxHeartbeats 1800000
variable {N m r : Nat} (d : Data N m r)
theorem stopped (extra flip : Bool) {q : Fr} {x y : Rat}
    (h : Rest d.A 0 d.S m q x y)
    (enough : (if extra then 48 else 24)≤m) :
    let stop := if extra then 48 else 24
    let a := peel N 0 stop (m-stop) q
    ∃ us, Names (a.1++(if extra then widths++heights else data flip).map (Lengths.mul a.2)) us ∧
      Plan d.A x y 0 (us.map (bar d.A)) := by
  intro stop a
  have j : stop≤m := enough
  have k : 1≤stop := by unfold stop;split <;> omega
  have t : Rest d.A 0 d.S (stop+(m-stop)) q x y := by rw [Nat.add_sub_of_le j];exact h
  obtain ⟨us,u,v,b,w,_,_,f⟩ := walk d.emptyLaw stop k (m-stop) t
  have e : u*v=(if extra then 48 else 24)*d.A := by
    have z := w.mass
    unfold stop at z
    cases extra <;> simp at z ⊢ <;> grind
  exact ⟨us++patch u extra flip,b.join (seedNames w.rx extra flip),
    by rw [List.map_append];exact f _ (fill extra flip w.cx w.cy e)⟩
theorem wing (hm : 24≤m) (first : Bool) :
    ∃ us, Names (arm N m first) us ∧
      Plan d.A (if first then 1 else d.W) (if first then d.W else 1) 0 (us.map (bar d.A)) := by
  let q : Fr := if first then (1,1) else (3*m,N)
  have pc := d.pc;have u := d.span
  have w : 0<d.W := by unfold W;grind
  have g : d.W≤d.S := by unfold W S;grind
  have s : 1≤d.S := by unfold S;grind
  have e := d.weight
  have r0 : Rest d.A 0 d.S m q (if first then 1 else d.W) (if first then d.W else 1) := by
    have wp : d.W*N=↑(3*m:Nat) := by
      rw [e,Rat.mul_assoc,d.area,Rat.natCast_mul];simp;grind
    cases first
    · exact ⟨⟨w,d.pn,wp⟩,w,by grind,by simp;grind,g,s⟩
    · exact ⟨⟨by grind,by change (0:Rat)<(↑(1:Nat):Rat);grind,by simp [q]⟩,by grind,w,by simp;grind,s,g⟩
  have z := d.cnt;have t := d.rem
  have h : (if (N == 385 && first) then 48 else 24)≤m := by
    split
    · next l => simp at l;omega
    · exact hm
  have a := d.stopped _ (N == 77) r0 h
  exact a

def gold (N m r : Nat) :=
  (peel N r 1 (m+r-2) (if r=1 then (N+1,N) else (N*N+N+2,N*(N+2)))).1
theorem centre :
    ∃ us u v, Names (gold N m r) us ∧ u<d.S ∧ v<d.S ∧
      Plan d.A d.B d.S d.c ((us.map (bar d.A))++[shape u v d.c]) := by
  let q := if r=1 then (N+1,N) else (N*N+N+2,N*(N+2))
  let x := if r=1 then d.S else d.B
  let y := if r=1 then d.B else d.S
  have p := d.pc;have w := d.span;have e := d.middle
  have a : d.c<d.B := by unfold B S;grind
  have b : d.B≤d.S := by unfold B;grind
  have z : d.c<d.S := by unfold S;grind
  have start : Rest d.A d.c d.S (1+(m+r-2)) q x y := by
    refine ⟨d.firstE,?_,?_,?_,?_,?_⟩ <;> simp only [x,y] <;> split <;> grind
  obtain ⟨us,u,v,g,k,_,l,f⟩ := walk d.law 1 (by omega) (m+r-2) start
  have u2 : 2≤m+r-2 := by have := d.big;have := d.cnt;have := d.rem;omega
  have t := l (by omega)
  have endp := base k.cx k.cy (Rat.le_of_lt p) (A:=d.A) (by have a := k.mass;simp at a;grind)
  have out := f _ endp
  refine ⟨us,u,v,g,t.1,t.2 (.inr u2),?_⟩
  unfold x y at out
  split at out
  · exact swap out
  · exact out
#print axioms wing
#print axioms centre
end Exact.Data
