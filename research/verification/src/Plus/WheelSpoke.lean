import Plus.WheelPair
namespace Wheel12
open Peel
set_option maxHeartbeats 1200000

/-- The hub is at zero. w is the spoke/rim energy ratio.
The balance equation is divided by the rim energy and multiplied
by the nonzero height at the vertex. The marked level need not be one. -/
structure Cycle (n : Nat) (w : Rat) (x : Nat → Rat) : Prop where
  closed : x n=x 0
  nonzero : ∀ i, i≤n → x i≠0
  edge : ∀ i, i<n → x (i+1)≠x i
  balance : ∀ i, i+1<n →
    x (i+1)/(x (i+1)-x i) + w = x (i+1)/(x (i+2)-x (i+1))

def read (x : Nat → Rat) (i : Nat) := x (i+1)/(x (i+1)-x i)

variable {n : Nat} {w : Rat} {x : Nat → Rat}

theorem Cycle.reading (s : Cycle n w x) {i : Nat} (p : i<n) :
    read x i=read x 0+i*(1+w) := by
  induction i with
  | zero => simp;grind
  | succ i ih =>
    have b := s.balance i p
    have e := s.edge (i+1) p
    have a : x (i+2)/(x (i+2)-x (i+1))=1+x (i+1)/(x (i+2)-x (i+1)) := by
      have h := Rat.mul_inv_cancel (x (i+2)-x (i+1)) (by grind)
      rw [Rat.div_def,Rat.div_def]; grind
    change read x i+w=_ at b
    rw [ih (by omega)] at b
    unfold read at *;rw [a,←b,Rat.natCast_add];simp;grind

theorem Cycle.cross (s : Cycle n w x) {i : Nat} (p : i<n) :
    (read x 0+i*(1+w))*(x (i+1)-x i)=x (i+1) := by
  rw [←s.reading p];apply Rat.div_mul_cancel
  have := s.edge i p; grind

theorem integerData (r : Rat) (odd : Odd w) :
    ∃ R E T : Int, (T:Rat)≠0 ∧ E%2=0 ∧ (T%2=0 → R%2=1) ∧
      r*T=R ∧ (1+w)*T=E := by
  obtain ⟨a,b,ha,hb,h⟩ := odd
  have hden : r*(r.den:Rat)=r.num := by
    have h' := r.num_divInt_den
    rw [Rat.divInt_eq_div,Rat.intCast_natCast] at h'
    exact (congrArg (fun z : Rat => z * r.den) h').symm.trans
      (Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr r.den_pos;grind))
  refine ⟨r.num*b,(a+b)*r.den,(r.den:Int)*b,?_,?_,?_,?_,?_⟩
  · have v : (b:Rat)≠0 := by
      intro z;have := Rat.intCast_inj.mp (show (b:Rat)=(↑(0:Int):Rat) by simpa using z);omega
    have := Rat.natCast_pos.mpr r.den_pos
    rw [Rat.intCast_mul,Rat.intCast_natCast];grind
  · rw [Int.mul_emod,show (a+b)%2=0 by omega];simp
  · intro z
    rw [Int.mul_emod,hb] at z
    have b2 : r.den%2=0 := by simp at z;omega
    apply oddmul _ _ _ hb
    by_cases o : r.num%2=1
    · exact o
    have t : r.num.natAbs%2=0 := by rw [Int.natAbs_emod_two,show r.num%2=0 by omega];rfl
    have u := Nat.dvd_gcd (by omega : 2∣r.num.natAbs) (by omega : 2∣r.den)
    rw [Nat.coprime_iff_gcd_eq_one.mp r.reduced] at u;omega
  · simp only [Rat.intCast_mul,Rat.intCast_natCast,←hden];grind
  · simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_natCast,←h];grind

theorem Cycle.telescope (s : Cycle n w x) {R E T : Int}
    (r : read x 0*T=R) (e : (1+w)*T=E) {m : Nat} (u : m≤n) :
    (prod (line R E) m:Rat)*x 0=(prod (line (R-T) E) m:Rat)*x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := congrArg (fun t : Rat => t*T) (s.cross (i:=m) (by omega))
    dsimp only at h
    have k : (line R E m : Rat)*x m = (line (R-T) E m:Rat)*x (m+1) := by
      unfold line
      simp only [Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,←r,←e]
      grind
    rw [prod,prod,Rat.intCast_mul,Rat.intCast_mul]
    rw [show (prod (line R E) m:Rat)*line R E m*x 0=prod (line R E) m*x 0*line R E m by grind,
        ih (by omega),Rat.mul_assoc,Rat.mul_comm (x m),k,Rat.mul_assoc]

theorem Cycle.forced (s : Cycle n w x) (p : 0<n) (odd : Odd w) :
    n%2=0 ∧ 2*read x 0+((n:Rat)-1)*(1+w)=1 := by
  obtain ⟨R,E,T,z,a,b,r,e⟩ := integerData (read x 0) odd
  have q := s.telescope r e (Nat.le_refl n)
  rw [s.closed] at q
  have xx := s.nonzero 0 (by omega)
  have h := closure (R:=R) (T:=T) p a (by intro t;rw [t] at z;simp at z) b
    (Rat.intCast_inj.mp (by grind))
  have u := congrArg (fun j : Int => (j:Rat)) h.2
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast,
    Rat.intCast_ofNat,←e,←r] at u
  refine ⟨h.1,?_⟩
  have k : (2*read x 0+((n:Rat)-1)*(1+w))*T=(T:Rat) := by grind
  grind
end Wheel12
