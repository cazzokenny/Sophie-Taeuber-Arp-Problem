import Plus.JoinWidths
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
namespace Join20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}


def Squares (N : Nat) : Prop :=
  ∃ l r : List Rect.Box,Rect.Square N l ∧ Rect.Square N r ∧
    (l++r).Pairwise (fun a b => a.w≠b.w)

theorem congruentAxes (a : Nat) (q : Box) : Cong q (axes a q) := by
  unfold axes;split
  · exact .refl _
  split
  · exact .mirror _
  exact .trans (.turn _) (.mirror _)

theorem orientUnique (i : Two20.Axis) (d : unique ps) : unique (ps.map (orient i)) := by
  have f (q) : Cong q (orient i q) := .trans (congruentAxes _ _) (congruentAxes 1 _)
  unfold unique
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} h w => h ((f a).trans (w.trans (f b).symm))) d

theorem equalOfPerfect (h : Dissection s p ps) : EqualGrid s p ps := by
  refine ⟨h.side,h.count,h.valid,?_,h.covers⟩
  intro q m
  have v := h.areas q m;rw [count_area q (h.valid q m)] at v;grind

theorem cleared (g : EqualGrid s p ps) (hp : 0<p) (h : 0≤lengthDiff C)
    (v : imbalance s C=2/(p:Rat)) : 0<lengthDiff C ∧ (p:Int)*lengthDiff C=2*s := by
  have i := Rat.intCast_pos.mpr g.side
  have w : 0≤delta s C := Rat.mul_nonneg (Rat.intCast_nonneg.mpr h) (by have := Rat.inv_pos.mpr i;grind)
  rw [imbalance,if_pos w] at v
  have l : delta s C*(s:Rat)=lengthDiff C := by
    have y := Rat.mul_inv_cancel (s:Rat) (by grind)
    unfold delta;grind
  have z := Rat.div_mul_cancel (a:=(2:Rat)) (b:=(p:Rat)) (by have := Rat.natCast_pos.mpr hp;grind)
  have r : (p:Int)*lengthDiff C=2*s := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,←l,v]
    rw [show ((2:Int):Rat)=2 by decide]
    grind
  refine ⟨?_,r⟩
  have := g.side
  by_cases n : lengthDiff C=0
  · rw [n,Int.mul_zero] at r;omega
  omega

theorem joined (g : EqualGrid s p ps) (mem : C∈ps) (u : unique ps) (h : p=3*N+2) (n : 3≤N)
    (v : imbalance s C=2/(p:Rat)) (o : Layout s (lengthDiff C) N p ps C D) : Squares N := by
  obtain ⟨t,i,l,r,_,_,_,a,_,b,c,_,_,_,z⟩ := o
  have y := g.ok _ mem;unfold Box.ok at y
  have f : 0≤lengthDiff C := by omega
  obtain ⟨e,w⟩ := cleared g (by omega) f v
  have j : (p:Int)=3*(N:Int)+2 := by omega
  have x : (p:Int)*(s-lengthDiff C)=3*N*s := by
    rw [Int.mul_sub,w,j];grind
  have B : Assembly p N s (lengthDiff C) t ps := ⟨g,n,by omega,x,e,l,r,z⟩
  exact ⟨_,_,square B true,square B false,distinct B u⟩

/-- Necessity in Study 20, Theorem C. No primality assumption on p+2
occurs in this implication for p congruent to 2 modulo 3. -/
theorem necessity (hp : IsPrime p) (lp : 11≤p) (h : p=3*N+2)
    (g : Dissection s p ps) (e : exceptions ps=[C,D]) (a : Poly.sides C=5) (b : Poly.sides D=5)
    (i : Two20.Axis) (c : parallel i C) (d : parallel i D)
    (v : imbalance s C=2/(p:Rat)) : Squares N := by
  have w := equalOfPerfect g
  have y := theoremBGrid hp (by omega) w e a b i c d (m:=N) (r:=2) (by omega) (.inr rfl)
  obtain ⟨r,t⟩ := orientGrid i w e
  have z := orientUnique i g.separate
  have e1 := (orientBalance i s C).trans v
  rcases y.2.2.2.2 (by rw [v,show ((2:Int):Rat)=2 by decide]) with l|l
  · exact joined r (inPair t).1 z h (by omega) e1 l
  exact joined r (inPair t).2 z h (by omega) ((sameBalance r t).trans e1) l

theorem theoremC_forward (hp : IsPrime p) (hq : IsPrime (p+2)) (lp : 11≤p)
    (g : Dissection s p ps) (e : exceptions ps=[C,D]) (a : Poly.sides C=5) (b : Poly.sides D=5)
    (i : Two20.Axis) (c : parallel i C) (d : parallel i D)
    (v : imbalance s C=2/(p:Rat)) : Squares (p/3) := by
  have := hp.2 3 (by decide) (by omega)
  have := hq.2 3 (by decide) (by omega)
  exact necessity hp lp (by omega) g e a b i c d v
end Join20
