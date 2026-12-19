import Plus.Step68Layer
open Poly Contact Cut68
namespace Layer68
set_option maxHeartbeats 1200000
variable {x y : Rat}

theorem twiceI (g : O 2 x) (e : y=2*x) : small 2 y := ⟨x,g,by rw [e];rfl⟩
theorem fourI (g : O 2 x) (e : y=4*x) : small 4 y := by
  obtain ⟨d,p,r,b,v⟩ := g
  exact ⟨x,⟨d,p,r.pow_left 2,b,v⟩,by rw [e];rfl⟩
theorem liftTwo (g : small 2 x) : small 4 (2*x) := by
  obtain ⟨v,h,a⟩ := g
  change x=2*v at a
  exact fourI h (by grind)
theorem twoTwo (a : small 2 x) (b : small 2 y) : small 4 (x*y) := by
  obtain ⟨u,h,e⟩ := a;obtain ⟨v,k,f⟩ := b
  change x=2*u at e;change y=2*v at f
  exact fourI (h.mul k) (by grind)

theorem evenNumerator {b : Nat} {a : Int} (p : 0<b) (g : Nat.Coprime 2 b)
    (e : x*b=a) (h : 2∣a) : small 2 x := by
  obtain ⟨v,r⟩ := h
  have w : x/2*2=x := Rat.div_mul_cancel (by decide)
  refine twiceI (x:=x/2) ⟨b,p,g,v,?_⟩ (by grind)
  rw [r,Rat.intCast_mul,Rat.intCast_ofNat] at e
  grind

theorem oddResidue (h : O 2 x) (u : ¬small 2 x) : small 2 (x-1) := by
  obtain ⟨b,p,g,a,e⟩ := h
  have k : ¬2∣a := fun f => u (evenNumerator p g e f)
  have t : ¬2∣b := by
    intro d;have v := Nat.dvd_gcd (Nat.dvd_refl 2) d;rw [Nat.coprime_iff_gcd_eq_one.mp g] at v
    omega
  exact evenNumerator (a:=a-b) p g (by rw [Rat.intCast_sub,Rat.intCast_natCast];grind) (by omega)

theorem nextResidue (a : small 2 x) (u : ¬small 4 x) : small 4 (x-2) := by
  obtain ⟨v,h,e⟩ := a;change x=2*v at e
  have p : ¬small 2 v := fun w => u ((liftTwo w).change (by grind))
  exact (liftTwo (oddResidue h p)).change (by grind)

def minimal (x : Rat) := ¬small 2 x
def higher (x : Rat) := small 2 x ∧ ¬small 4 x

theorem shared (a : O 2 x) (b : O 2 y) (m : minimal x) (n : minimal y) :
    small 4 (x+y-x*y-1) :=
  (twoTwo (oddResidue a m) (oddResidue b n)).neg.change (by grind)

open Classical in
noncomputable def flag (p : Prop) : Int := if p then 1 else 0
theorem yes {p : Prop} (h : p) : flag p=1 := by unfold flag;exact if_pos h
theorem no {p : Prop} (h : ¬p) : flag p=0 := by unfold flag;exact if_neg h

theorem oneSide (h : small 2 x) : small 4 (x-2*(flag (higher x):Rat)) := by
  by_cases u : small 4 x
  · rw [no (p:=higher x) (fun a => a.2 u)]
    exact u.change (by grind)
  rw [yes (p:=higher x) ⟨h,u⟩]
  exact (nextResidue h u).change (by grind)

-- Zero entries pad both lists to the same edge set. After normalisation
-- a shared edge has signed product 1 or -1, a one-sided edge has product 0.
theorem paired (a : O 2 x) (b : O 2 y) (m : minimal x ↔ minimal y)
    (p : x*y=0 ∨ x*y=1 ∨ x*y= -1) :
    small 4 (x+y-x*y-((flag (minimal x)+2*(flag (higher x)+flag (higher y)):Int):Rat)) := by
  rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_ofNat]
  by_cases u : minimal x
  · have v := m.mp u
    rw [yes u,no (p:=higher x) (fun h => u h.1),no (p:=higher y) (fun h => v h.1)]
    exact (shared a b u v).change (by grind)
  have v : ¬minimal y := fun h => u (m.mpr h)
  rw [no u]
  unfold minimal at u v
  have f := Classical.byContradiction u;have g := Classical.byContradiction v
  have t : x*y=0 := by
    have z := twoTwo f g
    rcases p with h|h|h
    · exact h
    · have := small.integer (i:=1) (z.change (by rw [h];rfl));omega
    have := small.integer (i:= -1) (z.change (by rw [h];rfl));omega
  exact ((oneSide f).add (oneSide g)).change (by grind)

noncomputable def count {E : Type} (l : List E) (p : E → Prop) := weight l (fun e => flag (p e))
theorem pairWeight {E : Type} (l : List E) (a b c : E → Prop) :
    weight l (fun e => flag (a e)+2*(flag (b e)+flag (c e)))=
      count l a + 2*(count l b + count l c) := by
  unfold count weight
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons];omega

theorem parity {E : Type} (l : List E) (x y : E → Rat)
    (a : ∀ e∈l, O 2 (x e)) (b : ∀ e∈l, O 2 (y e))
    (m : ∀ e∈l, minimal (x e) ↔ minimal (y e))
    (p : ∀ e∈l, x e*y e=0 ∨ x e*y e=1 ∨ x e*y e= -1)
    (circuit : tot l x=0) (cut : tot l y=0) (orth : tot l (fun e => x e*y e)=0) :
    let k := count l (fun e => minimal (x e))
    let r := count l (fun e => higher (x e))
    let s := count l (fun e => higher (y e))
    2∣k ∧ (r+s)%2=(k/2)%2 := by
  let u := fun e => flag (minimal (x e))+2*(flag (higher (x e))+flag (higher (y e)))
  have z : small 4 (tot l (fun e => x e+y e-x e*y e-(u e:Rat))) :=
    sumSmall (fun i n => paired (a i n) (b i n) (m i n) (p i n))
  have d : tot l (fun e => x e+y e)=0 := by
    have t : tot l (fun e => x e+y e)-tot l x=tot l y := by
      rw [←diff];apply rewriteSum;intros;grind
    grind
  rw [diff l (fun e => x e+y e-x e*y e) (fun e => (u e:Rat)),←cast,diff l
      (fun e => x e+y e) (fun e => x e*y e),d,orth] at z
  have h := small.integer (i:=weight l u) (z.neg.change (by grind))
  unfold u at h;rw [pairWeight] at h
  dsimp only;omega
end Layer68
