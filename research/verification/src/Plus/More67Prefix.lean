import Plus.More67Odd

/-! Two decreasing products encode a whole alternating trace. The prefix proof
checks a separate modular obstruction for each of its six possible roots. -/
namespace More67
open Narrow Count15 Gate66 Ring65
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
variable {a b k h t m i j : Nat}

def fall (h : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => fall h t * (h-2*t)

def den (h t : Nat) := fall h t
def num (k h t : Nat) := k*fall (h-1) t

def NoY (a b : Nat) := ∀j : Nat,1≤j → j≤2 →
  ¬Root (Yeq (24*(a:Int)^2) (prime*(b:Int)^2) 1 j)
def NoB (a b : Nat) := ∀i j : Nat,1≤i → i≤2 → 1≤j → j≤2 →
  ¬Root (Beq (24*(a:Int)^2) (prime*(b:Int)^2) i j)

abbrev Witness := Nat × Nat
def testY (a b j : Nat) (w : Witness) : Bool :=
  let D := 24*(a:Int)^2
  let C := prime*(b:Int)^2
  testMod w.1 w.2 (-D) [-C*j,C*(1+j),D]

def testB (a b i j : Nat) (w : Witness) : Bool :=
  let D := 24*(a:Int)^2
  let C := prime*(b:Int)^2
  testMod w.1 w.2 (-D) [-C*i,D+C*(i+j)]

theorem testY_ok {w : Witness} (z : testY a b j w=true) :
    ¬Root (Yeq (24*(a:Int)^2) (prime*(b:Int)^2) 1 j) := by
  rintro ⟨u,v,p,q,r⟩
  unfold testY at z
  apply noMod p (show 0<v by omega) z
  simp only [hom,List.length_cons,List.length_nil]
  unfold Yeq at r
  grind

theorem testB_ok {w : Witness} (z : testB a b i j w=true) :
    ¬Root (Beq (24*(a:Int)^2) (prime*(b:Int)^2) i j) := by
  rintro ⟨u,v,p,q,r⟩
  unfold testB at z
  apply noMod p (show 0<v by omega) z
  simp only [hom,List.length_cons,List.length_nil]
  unfold Beq at r
  grind

abbrev Cert := List Witness
def point (y : Bool) (a b : Nat) : Cert → Bool
  | [x,z] => y && testY a b 1 x && testY a b 2 z
  | [w,x,r,z] => !y && testB a b 1 1 w && testB a b 1 2 x &&
    testB a b 2 1 r && testB a b 2 2 z
  | _ => false

def Exclude (y : Bool) := if y then NoY else NoB

theorem point_ok {y : Bool} {l : Cert} (z : point y a b l=true) :
    Exclude y a b := by
  unfold point at z
  split at z
  · simp only [Bool.and_eq_true] at z
    rw [z.1.1]
    change NoY a b
    intro j l r
    rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
    · exact testY_ok z.1.2
    exact testY_ok z.2
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at z
    rw [z.1.1.1.1]
    change NoB a b
    intro i j l r s t
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;>
      rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
    · exact testB_ok z.1.1.1.2
    · exact testB_ok z.1.1.2
    · exact testB_ok z.1.2
    exact testB_ok z.2
  contradiction

def reduced (y : Bool) (a b : Nat) (l : Cert) : Bool :=
  let g := Nat.gcd a b
  Nat.blt 0 g && point y (a/g) (b/g) l

theorem reduced_ok {y : Bool} {l : Cert} (z : reduced y a b l=true) :
    Exclude y a b := by
  simp only [reduced,Bool.and_eq_true,Nat.blt_eq] at z
  let g := Nat.gcd a b
  have pg : 0<g := z.1
  have ga : a=g*(a/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have gb : b=g*(b/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have nz : (g:Int)^2≠0 := Int.ne_of_gt (Int.pow_pos (by omega))
  have ok : Exclude y (a/g) (b/g) := point_ok z.2
  cases y
  · change NoB _ _ at ok
    change NoB a b
    rintro i j w x s t ⟨u,v,p,q,r⟩
    refine ok i j w x s t ⟨u,v,p,q,?_⟩
    unfold Beq at *
    apply Int.eq_of_mul_eq_mul_left nz
    rw [ga,gb,Int.natCast_mul,Int.natCast_mul] at r
    grind
  change NoY _ _ at ok
  change NoY a b
  rintro j s t ⟨u,v,p,q,r⟩
  refine ok j s t ⟨u,v,p,q,?_⟩
  unfold Yeq at *
  apply Int.eq_of_mul_eq_mul_left nz
  rw [ga,gb,Int.natCast_mul,Int.natCast_mul] at r
  grind

def batch (y : Bool) (k h : Nat) : Nat → List Cert → Bool
  | _,[] => true
  | t,l::ls => reduced y (num k h t) (den h t) l && batch y k h (t+1) ls

def block (y : Bool) (k h low high : Nat) (ls : List Cert) :=
  (low+ls.length==high) && batch y k h low ls

def Clear (y : Bool) (k h low high : Nat) :=
  ∀ t,low≤t → t<high → Exclude y (num k h t) (den h t)

theorem block_ok {y : Bool} {l : List Cert} {u v : Nat}
    (z : block y k h u v l=true) : Clear y k h u v := by
  simp only [block,Bool.and_eq_true,beq_iff_eq] at z
  obtain ⟨rfl,w⟩ := z
  induction l generalizing u with
  | nil => intro t p q;simp only [List.length_nil] at q;omega
  | cons x l ih =>
    rw [batch,Bool.and_eq_true] at w
    intro t p q
    simp only [List.length_cons] at q
    by_cases e : t=u
    · subst t;exact reduced_ok w.1
    exact ih w.2 t (by omega) (by omega)

theorem Clear.join {y : Bool} {u v w : Nat}
    (x : Clear y k h u v) (z : Clear y k h v w) : Clear y k h u w := by
  intro t p q
  by_cases r : t<v
  · exact x t p r
  exact z t (by omega) q
end More67
