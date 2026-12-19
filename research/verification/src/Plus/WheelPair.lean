import Plus.WheelBlock
namespace Wheel12
set_option maxHeartbeats 1000000

def line (R E : Int) (i : Nat) := R+i*E
def pairs (R E : Int) (m i : Nat) :=
    (R+i*E)*(R+(2*(m:Int)-1-i)*E)

theorem congrProd {f g : Nat → Int} {m : Nat} (h : ∀ i, i<m → f i=g i) :
    prod f m=prod g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [prod,prod,h m (by omega),ih (fun i l => h i (by omega))]

theorem prodMul (f g : Nat → Int) (m : Nat) :
    prod (fun i => f i*g i) m=prod f m * prod g m := by
  induction m with
  | zero => simp [prod]
  | succ m ih => rw [prod,prod,prod,ih];grind

theorem revProd (f g : Nat → Int) (m : Nat) (h : ∀ i j, i+j+1=m → f i=g j) :
    prod f m=prod g m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    have k := ih (tail f 1) (by intro i j l;unfold tail;apply h;omega)
    rw [Nat.add_comm,block f 1,Nat.add_comm 1 m,prod.eq_2 g,k]
    simp [prod,Int.mul_comm,h 0 m (by omega)]


theorem pairProd (R E : Int) (m : Nat) :
    prod (line R E) (m+m) = prod (pairs R E m) m := by
  let g := fun i : Nat => R+(2*(m:Int)-1-i)*E
  have t : prod (tail (line R E) m) m=prod g m := by
    apply revProd
    intro i j h
    unfold tail line g;rw [show (↑(m+i):Int)=2*(m:Int)-1-j by omega]
  rw [block,t,←prodMul];rfl

theorem atParity (R E : Int) (e : E%2=0) (n : Nat) (p : 0<n) :
    prod (line R E) n%2=R%2 := by
  have q : ∀ i, line R E i%2=R%2 := by
    intro i;unfold line;rw [Int.add_emod,Int.mul_emod _ E,e];simp
  by_cases o : R%2=1
  · rw [o];exact oddProd (fun i => (q i).trans o) _
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [prod,Int.mul_emod,q,show R%2=0 by omega];simp

theorem smoothPairs (r E : Int) (m : Nat) (e : E%2=0) : Smooth (pairs r E m) := by
  intro i n
  refine ⟨(2*(m:Int)-1-2*i-n)*(E/2)^2,?_⟩
  unfold pairs;rw [Int.natCast_add]
  have k : E=2*(E/2) := by omega
  generalize E/2=v at *
  rw [k];grind

theorem unitPairs (r E : Int) (m : Nat) (e : E%2=0) (o : r%2=1) :
    Units (pairs r E m) := by
  intro i
  have a : ∀ j : Int, (r+j*E)%2=1 := by
    intro j;rw [Int.add_emod,Int.mul_emod _ E,e,o];simp
  exact Peel.oddmul _ _ (a i) (a _)

theorem paired (r E T : Int) (m : Nat) (p : 0<m) (e : E%2=0)
    (t : T%2=0) (nt : T≠0) (o : r%2=1)
    (eq : prod (line (r+T) E) (m+m)=prod (line r E) (m+m)) :
    2*r+(2*(m:Int)-1)*E+T=0 := by
  let Z := T*(2*r+(2*(m:Int)-1)*E+T)
  have hz : Z%4=0 := by
    have k : (2*r+(2*(m:Int)-1)*E+T)%2=0 := by
      have a : ((2*(m:Int)-1)*E)%2=0 := by rw [Int.mul_emod _ E,e];simp
      omega
    have w : 4∣Z := by
      have d : 2∣T := by omega
      have c : 2∣2*r+(2*(m:Int)-1)*E+T := by omega
      exact Int.mul_dvd_mul d c
    omega
  have cs : pairs (r+T) E m = up (pairs r E m) Z := by
    funext i;unfold pairs up Z;grind
  rw [pairProd,pairProd,cs,shift] at eq
  obtain ⟨d,⟨j,jh⟩,a,ha,A⟩ := oddScale (unitPairs r E m e o) (smoothPairs r E m e) hz m p
  have hd : d≠0 := by intro h;rw [h] at jh;simp at jh;omega
  have da : delta Z (pairs r E m) m≠0 := by
    rw [A];exact Int.mul_ne_zero (by omega) (by omega)
  have k : Z=0 := (Int.mul_eq_zero.mp (show Z*delta Z (pairs r E m) m=0 by omega)).resolve_right da
  exact (Int.mul_eq_zero.mp k).resolve_left nt

theorem closure {R E T : Int} {n : Nat} (p : 0<n) (e : E%2=0)
    (nt : T≠0) (primitive : T%2=0 → R%2=1)
    (eq : prod (line R E) n = prod (line (R-T) E) n) :
    n%2=0 ∧ 2*R+((n:Int)-1)*E=T := by
  have t : T%2=0 := by
    have a := atParity R E e n p;have b := atParity (R-T) E e n p;rw [eq] at a;omega
  have o := primitive t
  have q : Units (line (R-T) E) := by
    intro i;unfold line;rw [Int.add_emod,Int.mul_emod _ E,e];simp;omega
  have ne : n%2=0 := by
    have s : line R E=up (line (R-T) E) T := by funext i;change R+i*E=R-T+i*E+T;omega
    rw [s,shift] at eq
    have z := (Int.mul_eq_zero.mp (show T*delta T (line (R-T) E) n=0 by omega)).resolve_left nt
    have a := parity q t n;rw [z] at a;omega
  let m:=n/2
  have k : n=m+m := by unfold m;omega
  rw [k] at eq
  have v := paired (R-T) E T m (by omega) e t nt (by omega) (by rw [show R-T+T=R by omega]; exact eq)
  rw [show (n:Int)=2*m by omega]; exact ⟨ne,by omega⟩
end Wheel12
