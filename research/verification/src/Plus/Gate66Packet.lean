import Plus.Gate66Base
open Ring65
namespace Gate66

set_option maxHeartbeats 1400000
structure Packet where
  num : Int
  size : Nat

def pc (v : Int) : Packet := ⟨v,v.natAbs⟩
def px : Packet := ⟨radix,1⟩
def py : Packet := ⟨1,1⟩
def plus (v w : Packet) : Packet := ⟨v.num+w.num,v.size+w.size⟩
def neg (v : Packet) : Packet := ⟨-v.num,v.size⟩
def minus (v w : Packet) : Packet := plus v (neg w)
def prodP (v w : Packet) : Packet := ⟨v.num*w.num,v.size*w.size⟩
def sqP (v : Packet) := prodP v v

def Tracks (x y : Int) (d : Nat) (z : Int) (p : Packet) := Enc x y d z p.num p.size
variable {x y z t : Int} {p q : Packet} {d e : Nat}

theorem tc (x y v : Int) : Tracks x y 0 v (pc v) :=
  ⟨rfl,Nat.le_refl _⟩
theorem tx (x y : Int) : Tracks x y 1 x px := by
  have h := encX (show Enc x y 0 1 1 1 from tc x y 1)
  simpa [Tracks,px] using h
theorem ty (x y : Int) : Tracks x y 1 y py := by
  have h := encY (show Enc x y 0 1 1 1 from tc x y 1)
  simpa [Tracks,py] using h
theorem ta (a : Tracks x y d z p) (b : Tracks x y d t q) :
    Tracks x y d (z+t) (plus p q) := encAdd a b
theorem tn (a : Tracks x y d z p) :
    Tracks x y d (-z) (neg p) := by
  have h := encScale (-1) a
  simpa [Tracks,neg] using h
theorem ts (a : Tracks x y d z p) (b : Tracks x y d t q) :
    Tracks x y d (z-t) (minus p q) := by
  rw [Int.sub_eq_add_neg];exact ta a (tn b)
theorem tm (a : Tracks x y d z p) (b : Tracks x y e t q) :
    Tracks x y (d+e) (z*t) (prodP p q) := encMul a b
theorem tq (a : Tracks x y d z p) : Tracks x y (d+d) (z^2) (sqP p) := by
  rw [Int.pow_succ,Int.pow_one];exact tm a a

def lp (A : Int) (l : List Int) : Packet :=
  ⟨hom A radix 1 l,l.foldr (fun a s => a.natAbs+s) A.natAbs⟩

theorem tl (x y A : Int) (l : List Int) :
    Tracks x y l.length (hom A x y l) (lp A l) := by
  induction l with
  | nil => exact tc x y A
  | cons a l ih =>
    rw [List.length_cons,hom]
    refine ⟨a,_,_,_,ih,rfl,?_,?_⟩
    · simp [lp,hom,Int.one_pow]
    · simp [lp,Nat.add_comm]

def scaleP (g : Int) (a : Nat) (l : Packet) : Packet :=
  ⟨g*radix^a*l.num,g.natAbs*l.size⟩

theorem tp (g : Int) (a b : Nat) (h : Tracks x y d z p) :
    Tracks x y (a+b+d) (g*x^a*y^b*z) (scaleP g a p) := by
  have f : Enc x y a (x^a) (radix^a) 1 := by
    induction a with
    | zero => rw [Int.pow_zero,Int.pow_zero];exact tc x y 1
    | succ n ih =>
      rw [Int.pow_succ,Int.pow_succ,Int.mul_comm _ x,Int.mul_comm _ radix]
      exact encX ih
  have r := encScale g (encMul f (encYPow b h))
  rw [Nat.add_assoc,show g*x^a*y^b*z=g*(x^a*(y^b*z)) by grind]
  unfold Tracks scaleP
  dsimp
  rw [Int.mul_assoc g]
  simpa only [Nat.one_mul] using r

def fits (u v : Packet) : Bool :=
  (u.num==v.num) && Nat.blt (u.size+v.size) radix.natAbs

theorem same (a : Tracks x y d z p) (b : Tracks x y d t q)
    (h : fits p q = true) : z=t := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq] at h
  exact encExact a b h.2 h.1

def Obligation (s : Nat) (p : Packet) : Prop :=
  ∀x y : Int, 0<y → 0<x → x<2*y → Tracks x y s 0 p → False

theorem polynomial {A g : Int} {a b : Nat} {l : List Int}
    (h : Tracks x y d 0 p) (e : a+b+l.length=d)
    (u : fits p (scaleP g a (lp A l)) = true)
    (n : g≠0) (mx : 0<x) (my : 0<y) : hom A x y l=0 := by
  subst d
  have eq := same h (tp g a b (tl x y A l)) u
  have nz {v : Int} (r : 0<v) (k : Nat) : v^k≠0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Int.pow_succ];exact Int.mul_ne_zero ih (by omega)
  exact (Int.mul_eq_zero.mp eq.symm).resolve_left (Int.mul_ne_zero
    (Int.mul_ne_zero n (nz mx _)) (nz my _))
#print axioms polynomial
end Gate66
