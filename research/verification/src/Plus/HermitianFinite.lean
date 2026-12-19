import Plus.HermitianShape
import Plus.ConeInterval
open Orientation.Four
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

variable {h k : H K} {x : Col K}
theorem posT (p : h.Pos) : 0<h.t := by
  obtain ⟨s,d⟩ := p
  have := OrderedRing.sq_nonneg (a:=h.v)
  have := OrderedRing.sq_nonneg (a:=h.u)
  by_cases b : 0<h.t
  · exact b
  have := OrderedRing.mul_le_mul_of_nonneg_left (show h.t≤0 by grind) (Std.le_of_lt s)
  unfold H.det at d;grind
theorem normal (p : h.Pos) (x : Col K) : 0≤h.Q x := by
  have b : 0≤N x.c x.d := by
    have := OrderedRing.sq_nonneg (a:=x.c);have := OrderedRing.sq_nonneg (a:=x.d)
    unfold N;grind
  have := OrderedRing.mul_le_mul_of_nonneg_left b (Std.le_of_lt p.2)
  have := boundS h x
  by_cases y : 0≤h.Q x
  · exact y
  have := OrderedRing.mul_lt_mul_of_pos_left (show h.Q x<0 by grind) p.1
  grind
theorem Rel.pos (p : h.Pos) (a : Rel h k) : k.Pos := by
  obtain ⟨x,y,z,_,_,_,_,_,_,s,t,_⟩ := transport a
  have d := a.det
  have g : 0<k.det := d ▸ p.2
  have b := normal p x
  by_cases e : 0<k.s
  · exact ⟨e,g⟩
  have r : k.s=0 := by grind
  unfold H.det at g;rw [r] at g
  have := OrderedRing.sq_nonneg (a:=k.v);have := OrderedRing.sq_nonneg (a:=k.u)
  grind

theorem arch (lub : completeOrder K) (a : K) : ∃ n : Nat, a<(n:K) := by
  apply Classical.byContradiction
  intro w
  let P := fun x : K => ∃ n : Nat, x=(n:K)
  have b : ∀ x,P x → x≤a := by
    rintro _ ⟨n,rfl⟩
    by_cases t : (n:K)≤a
    · exact t
    exact False.elim (w ⟨n,by grind⟩)
  obtain ⟨s,u,v⟩ := lub P ⟨_,0,rfl⟩ ⟨a,b⟩
  have y : s≤s-1 := by
    apply v
    rintro _ ⟨n,rfl⟩
    have r := u _ ⟨n+1,rfl⟩
    rw [Semiring.natCast_add,Semiring.natCast_one] at r
    grind
  grind

theorem rangeBound (lub : completeOrder K) {d : K} (a : 0<d) (m : K) :
    ∃ l : List K, ∀ z,zi z → d*z^2≤m → z∈l := by
  obtain ⟨n,r⟩ := arch lub (m*d⁻¹)
  have q : m<d*(n:K) := by
    have := OrderedRing.mul_lt_mul_of_pos_right r a
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind)] at this;grind
  refine ⟨(List.range (2*n+1)).map (fun j : Nat => (((j:Int)-n:Int):K)),?_⟩
  intro z e t
  have b : z^2≤(n:K) := by
    by_cases i : z^2≤(n:K)
    · exact i
    have := OrderedRing.mul_lt_mul_of_pos_left (show (n:K)<z^2 by grind) a;grind
  have i := e.low;have j := e.neg.low
  have g : -z≤(n:K) ∧ z≤(n:K) := by grind
  obtain ⟨w,rfl⟩ := e
  have u : -w≤(n:Int) := OrderedRing.le_of_intCast_le_intCast (R:=K) _ _
    (by rw [Ring.intCast_neg,Ring.intCast_natCast];exact g.1)
  have v : w≤(n:Int) := OrderedRing.le_of_intCast_le_intCast (R:=K) _ _
    (by rw [Ring.intCast_natCast];exact g.2)
  apply List.mem_map.mpr
  refine ⟨(w+n).toNat,List.mem_range.mpr (by omega),?_⟩
  exact congrArg (fun i : Int => (i:K)) (by omega : (((w+n).toNat:Int)-n)=w)

def cols (a b : List K) : List (Col K) :=
  a.flatMap fun i => a.flatMap fun j => b.flatMap fun u => b.map fun v => ⟨i,j,u,v⟩
theorem finiteCols (lub : completeOrder K) (p : h.Pos) (m : K) :
    ∃ l : List (Col K),∀ x,L x → h.Q x≤m → x∈l := by
  obtain ⟨a,f⟩ := rangeBound lub p.2 (h.t*m)
  obtain ⟨b,g⟩ := rangeBound lub p.2 (h.s*m)
  refine ⟨cols a b,?_⟩
  intro x i z
  have w := OrderedRing.mul_le_mul_of_nonneg_left z (Std.le_of_lt p.1)
  have v := OrderedRing.mul_le_mul_of_nonneg_left z (Std.le_of_lt (posT p))
  have l := boundS h x;have r := boundT h x
  have bound (a b M : K) (u : h.det*N a b≤M) : h.det*a^2≤M ∧ h.det*b^2≤M := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (OrderedRing.sq_nonneg (a:=a)) (Std.le_of_lt p.2)
    have := OrderedRing.mul_le_mul_of_nonneg_left (OrderedRing.sq_nonneg (a:=b)) (Std.le_of_lt p.2)
    unfold N at u;grind
  obtain ⟨r1,r2⟩ := bound _ _ _ r
  obtain ⟨l1,l2⟩ := bound _ _ _ l
  exact List.mem_flatMap.mpr ⟨_,f _ i.1 (Std.le_trans r1 v),
    List.mem_flatMap.mpr ⟨_,f _ i.2.1 (Std.le_trans r2 v),
    List.mem_flatMap.mpr ⟨_,g _ i.2.2.1 (Std.le_trans l1 w),
    List.mem_map.mpr ⟨_,g _ i.2.2.2 (Std.le_trans l2 w),rfl⟩⟩⟩⟩
end Shape24
