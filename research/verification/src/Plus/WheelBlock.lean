import Plus.Parity

namespace Wheel12
set_option maxHeartbeats 1000000

def prod (f : Nat → Int) : Nat → Int
| 0 => 1
| n+1 => prod f n * f n

def delta (z : Int) (f : Nat → Int) : Nat → Int
| 0 => 0
| n+1 => delta z f n * (f n+z) + prod f n

def up (f : Nat → Int) (z : Int) (i : Nat) := f i+z
def tail (f : Nat → Int) (n i : Nat) := f (n+i)
def Smooth (f : Nat → Int) := ∀ i n : Nat, 4*(n:Int) ∣ f (n+i) - f i
def Units (f : Nat → Int) := ∀ i : Nat, f i%2=1

theorem shift (f : Nat → Int) (z : Int) (n : Nat) :
    prod (up f z) n = prod f n + z*delta z f n := by
  induction n with
  | zero => simp [prod,delta]
  | succ n ih => rw [prod,prod,delta,ih];unfold up;grind

theorem block (f : Nat → Int) (n m : Nat) :
    prod f (n+m) = prod f n * prod (tail f n) m := by
  induction m with
  | zero => simp [prod]
  | succ m ih => rw [←Nat.add_assoc,prod,prod,ih];unfold tail;grind

theorem diffBlock (f : Nat → Int) (z : Int) (n m : Nat) :
    delta z f (n+m) = delta z f n * prod (up (tail f n) z) m +
      prod f n * delta z (tail f n) m := by
  induction m with
  | zero => simp [prod,delta]
  | succ m ih =>
    rw [←Nat.add_assoc,delta,delta,prod,ih,block]
    unfold up tail;grind

theorem uniform {f : Nat → Int} (h : Smooth f) (z : Int) (n m : Nat) :
    4*(n:Int) ∣ prod (tail f n) m - prod f m ∧
    4*(n:Int) ∣ delta z (tail f n) m - delta z f m := by
  induction m with
  | zero => simp [prod,delta]
  | succ m ih =>
    obtain ⟨⟨a,A⟩,⟨b,B⟩⟩ := ih
    obtain ⟨c,C⟩ := h m n
    rw [prod,prod,delta,delta]
    have t : tail f n m = f m + 4*n*c := by unfold tail;omega
    rw [t,show prod (tail f n) m=prod f m+4*n*a by omega,
         show delta z (tail f n) m=delta z f m+4*n*b by omega]
    exact ⟨⟨a*f m+c*(prod f m+4*n*a),by grind⟩,
           ⟨b*(f m+z)+c*(delta z f m+4*n*b)+a,by grind⟩⟩

theorem oddProd {f : Nat → Int} (u : Units f) (n : Nat) : prod f n%2=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod];exact Peel.oddmul _ _ ih (u n)

theorem parity {f : Nat → Int} (u : Units f) {z : Int} (e : z%2=0) (n : Nat) :
    delta z f n%2 = (n:Int)%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have q := u n
    have v := oddProd u n
    rw [delta,Int.add_emod,Int.mul_emod,ih,show (f n + z)%2=1 by omega,v]
    simp

theorem oddScale {f : Nat → Int} (u : Units f) (h : Smooth f)
    {z : Int} (e : z%4=0) (n : Nat) (p : 0<n) :
    ∃ d : Nat, d∣n ∧ ∃ a : Int, a%2=1 ∧ delta z f n = d*a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases o : n%2=1
    · exact ⟨1,Nat.one_dvd _,delta z f n,by have := parity u (show z%2=0 by omega) n;omega,by simp⟩
    let m := n/2
    have eq : n=m+m := by unfold m;omega
    obtain ⟨d,⟨k,t⟩,a,ha,H⟩ := ih m (by omega) (by omega)
    obtain ⟨⟨b,B⟩,⟨c,C⟩⟩ := uniform h z m m
    have q : (m:Int) = d*(k:Int) := by rw [t,Int.natCast_mul]
    have L : prod (tail f m) m = prod f m + 4*d*k*b := by rw [q] at B;grind
    have M : delta z (tail f m) m = delta z f m + 4*d*k*c := by rw [q] at C;grind
    let w := a*(prod f m)+2*(a*(d:Int)*k*b+prod f m*k*c+
                     z/4*(d:Int)*a*(a+4*k*c))
    refine ⟨2*d,⟨k,by rw [Nat.mul_assoc,←t];omega⟩,w,?_,?_⟩
    · have := Peel.oddmul _ _ ha (oddProd u m); unfold w;omega
    · rw [eq,diffBlock,shift,L,M,H,Int.natCast_mul,show (↑(2:Nat):Int)=2 by rfl]
      unfold w
      have ez : z = 4*(z/4) := by omega
      generalize z/4 = v at *
      rw [ez];grind
end Wheel12
