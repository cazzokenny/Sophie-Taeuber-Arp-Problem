import Plus.Map
/-! Study 03. A uniform existence theorem in the same lattice model
as the finite witnesses. All equalities are exact. -/
open Poly
namespace Peel.Frame
set_option maxHeartbeats 1800000
variable (f : Frame) {k n : Nat}
theorem left (a : f.Good k) (hk : 0<k) :
    Feasible f.N f.W 1 (block f.A 1 k) := by
  have e := cuts f.r f.N f.W 1 0 k hk f.Npos (by grind)
    (by have := a.mass;have := f.rad;grind)
    (by rw [show f.r-(↑(0:Nat):Rat)=f.r by grind];exact f.root)
    (by intro j _ h;exact (a.arm j (by omega)).1)
  simpa only [labels,block,A,Nat.zero_add] using e
theorem right (a : f.Good k) (hk : 0<k) :
    Feasible f.W f.N 1 (block f.B 1 k) := by
  have e := cuts f.r f.W f.N 1 0 k hk f.wpos (by grind)
    (by have := a.mass;have := f.rad;grind)
    (by rw [Rat.mul_comm];rw [show f.r-(↑(0:Nat):Rat)=f.r by grind];exact f.root)
    (by intro j _ h;exact (a.arm j (by omega)).2)
  simpa only [labels,block,B,Nat.zero_add] using e
theorem top (a : f.Good k) :
    Feasible (f.D 0) f.H f.p (block f.D f.p (k+1)) := by
  have e := cuts f.s (f.s/f.H) f.H f.p 0 (k+1) (by omega) f.dp
    (Rat.le_of_lt f.ppos) (by rw [cast1];have := a.mass;have := f.radD;grind)
    (by rw [show f.s-(↑(0:Nat):Rat)=f.s by grind];exact f.D0)
    (by intro j _ h;exact (a.tip j (by omega)).1)
  simpa only [labels,block,D,Nat.zero_add] using e
theorem baseArea : 2*f.H*f.T=2+f.p^2 := by
  have e := f.D0;have := f.mul;have := f.radD
  unfold T H at *;grind
theorem tBound (a : f.Good k) : f.p<f.T ∧ f.T<f.N := by
  have u := f.ppos;have := f.psmall;have := f.mul
  have l := Rat.mul_lt_mul_of_pos_left (show f.p<1 by grind) u
  have b := f.baseArea
  have r := (a.tip 0 (by omega)).1
  constructor
  · apply small f.hpos
    unfold H at *;grind
  · unfold T H;grind

theorem build (a : f.Good k) (hk : 0<k) :
    ∃ d s : Int, 0<d ∧ sc d f.N s ∧ Layout d (hex s) (f.roster k) := by
  have r := eventually.both (f.left a hk) (eventually.both (f.right a hk) (f.top a))
  have z := (clearRat f.N).both ((clearRat f.p).both (clearRat f.T))
  obtain ⟨d,hd,⟨A,B,D⟩,⟨s,hs⟩,⟨p,hp⟩,⟨t,ht⟩⟩ := (r.both z).some
  have l := f.tBound a
  have hH : sc d f.H (s+p) := hs.add hp
  have hD : sc d (f.D 0) (s+p-t) := by
    have b := hH.sub ht;rw [show f.H-f.T=f.D 0 by unfold T;grind] at b; exact b
  have u := f.ppos
  have smallP := f.psmall;have big := f.big
  have c := single hd hH ht hp (by unfold H;grind) l.1 (Rat.le_of_lt u) f.baseArea
  have e := single hd (one d) (one d) (zero d) (by grind) (by grind) (by grind) (by grind)
  exact ⟨d,s,hd,hs,assemble hd (hp.pos hd u) (hp.lt ht hd l.1) (ht.lt hs hd l.2)
    (hp.lt (hs.sub (one d)) hd (by grind)) (A _ _ _ hs (hs.sub hp) (one d))
    (B _ _ _ (hs.sub hp) hs (one d)) (D _ _ _ hD hH hp) c e⟩

theorem result (a : f.Good k) (hk : 0<k) (g : f.N=(n:Rat)) (nn : k+2=n*n) :
    Attainable (3*n^2) := by
  obtain ⟨d,s,hd,hs,ps,c,o,t⟩ := f.build a hk
  have l := congrArg List.length t
  rw [List.length_map,rosterLen] at l
  have v : s=(n:Int)*d := by
    apply Rat.intCast_inj.mp;rw [hs,g,Rat.intCast_mul,Rat.intCast_natCast]
  refine ⟨s,ps,hs.pos hd f.Npos,?_,?_,fun i h => (o i h).1,c,?_,?_⟩
  · rw [Nat.pow_two];omega
  · rw [Nat.pow_two];omega
  · intro i hi
    rw [count_area i (o i hi).1,(o i hi).2,Int.natCast_mul,Int.natCast_pow,v]
    grind
  · have w := f.noCopies a g
    rw [←t,List.nodup_iff_pairwise_ne,List.pairwise_map] at w
    exact w.imp (fun u h => u (conKey h d))
end Peel.Frame
namespace Poly
theorem quadratic (n : Nat) (h : 2≤n) : Attainable (3*n^2) := by
  by_cases e : n=3
  · subst n;exact ⟨_,_,certCount27.dissection⟩
  have k := Nat.mul_le_mul h h
  have j : n*n-2+2=n*n := by omega
  exact (Peel.Frame.standard n h).result (Peel.Frame.good h e j) (by omega) rfl j

theorem quadratic_unbounded (n : Nat) (h : 2≤n) (M : Nat) :
    ∃ s ps, (M:Int)<s ∧ Dissection s (3*n^2) ps := unbounded (quadratic n h) M
#print axioms quadratic
#print axioms quadratic_unbounded
end Poly
