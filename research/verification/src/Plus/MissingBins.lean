import Plus.MissingPair
import Plus.BandCounts
open Poly
namespace Shapes10
set_option maxHeartbeats 1200000
def span (X : Nat) := X.log2+1
abbrev Label (X : Nat) := Fin (span X) × Fin (span X) × Fin (3*X)
variable {X m n a b i j k z t U V W x y : Nat} {A : Int}

theorem logOrder (l : 0<m) (u : m≤n) : m.log2≤n.log2 :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) u)

theorem room (X : Nat) : Band.Size (Label X) (3*X*(span X)^2) := by
  rw [show 3*X*(span X)^2=span X*(span X*(3*X)) by grind]
  exact (Band.finite _).times ((Band.finite _).times (Band.finite _))

structure Bin (a b x i j k : Nat) : Prop where
  fst : 2^i≤a
  fstHi : a<2^i+2^i
  snd : 2^j≤b
  sndHi : b<2^j+2^j
  low : k*(2^i*2^j)≤2*x
  high : 2*x<(k+1)*(2^i*2^j)

def pack (a b i j k : Nat) := (k*2^i+(a-2^i))*2^j+(b-2^j)

theorem lessPack (l : z<U) (h : t<V) : (k*U+z)*V+t<(k+1)*(U*V) := by
  have f := Nat.mul_le_mul_right V (show k*U+z+1≤(k+1)*U by rw [Nat.add_mul];omega)
  rw [Nat.add_mul (k*U+z),Nat.one_mul,Nat.mul_assoc (k+1)] at f
  omega

theorem readDigit (r : z<U) (s : t<U) (w : x*U+z=y*U+t) : x=y ∧ z=t := by
  have f : x≤y := by
    by_cases e : y<x
    · have v := Nat.mul_le_mul_right U e
      rw [Nat.succ_mul] at v;omega
    omega
  have g : y≤x := by
    by_cases e : x<y
    · have v := Nat.mul_le_mul_right U e
      rw [Nat.succ_mul] at v;omega
    omega
  have e := Nat.le_antisymm f g
  subst y;omega

def Marks (A : Int) (x m : Nat) (l : Label X) :=
  ∃ a b k, Pair A x m a b ∧ Bin a b x l.1.val l.2.1.val k ∧
    pack a b l.1.val l.2.1.val k=l.2.2.val

theorem labelExists (d : (m:Int) ∣ A+(x:Int)^2) (pm : 0<m) (g : x≤m) (h : m≤X) :
    ∃ l : Label X, Marks A x m l := by
  obtain ⟨a,b,f⟩ := encode pm d
  let i := a.log2
  let j := b.log2
  have n := Nat.le_trans f.small h
  have pi : i<span X := Nat.lt_succ_of_le (logOrder f.left
    (Nat.le_trans (Nat.le_mul_of_pos_right _ f.right) n))
  have pj : j<span X := Nat.lt_succ_of_le (logOrder f.right
    (Nat.le_trans (Nat.le_mul_of_pos_left _ f.left) n))
  have s : 2^i≤a := Nat.log2_self_le (Nat.ne_of_gt f.left)
  have t : 2^j≤b := Nat.log2_self_le (Nat.ne_of_gt f.right)
  have u : a<2^i+2^i := by
    have w := Nat.lt_log2_self (n:=a)
    rw [Nat.pow_succ] at w;unfold i;omega
  have v : b<2^j+2^j := by
    have w := Nat.lt_log2_self (n:=b)
    rw [Nat.pow_succ] at w;unfold j;omega
  let D := 2^i*2^j
  let k := 2*x/D
  have w : D≤X := Nat.le_trans (Nat.mul_le_mul s t) n
  have l : k*D≤2*x := Nat.div_mul_le_self _ _
  have r : 2*x<(k+1)*D := by
    have pos : 0<D := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have e := Nat.mod_add_div (2*x) D
    have m0 := Nat.mod_lt (2*x) pos
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm k];unfold k;omega
  have y : pack a b i j k<3*X := by
    have bnd : (k+1)*D≤3*X := by rw [Nat.add_mul,Nat.one_mul];omega
    exact Nat.lt_of_lt_of_le (lessPack (by omega) (by omega)) bnd
  exact ⟨(⟨i,pi⟩,⟨j,pj⟩,⟨_,y⟩),a,b,k,f,⟨s,u,t,v,l,r⟩,rfl⟩

theorem readLabel {l : Label X} (r : Marks A x m l) (s : Marks A y n l) : m=n ∧ x=y := by
  obtain ⟨a,b,k,f,⟨a1,a2,b1,b2,x1,x2⟩,w⟩ := r
  obtain ⟨c,d,h,g,⟨c1,c2,d1,d2,y1,y2⟩,v⟩ := s
  have eq := w.trans v.symm
  unfold pack at eq
  obtain ⟨e,b3⟩ := readDigit (by omega) (by omega) eq
  obtain ⟨rfl,a3⟩ := readDigit (by omega) (by omega) e
  have ea : a=c := by omega
  have eb : b=d := by omega
  subst c;subst d
  obtain ⟨u,p⟩ := f.decode g
  refine ⟨u,?_⟩
  have bound := Nat.mul_le_mul a1 b1
  rw [Nat.add_mul,Nat.one_mul] at x2 y2
  by_cases ne : x=y
  · exact ne
  have := Nat.le_of_dvd (by omega : 0<(2*((x:Int)-y)).natAbs) p
  omega
end Shapes10
