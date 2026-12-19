import ReadSystem

/-! Exact integer packing. A bound is carried with each signed sum.
A zero word is read as a polynomial identity only below the radix. -/
namespace Pack104
set_option maxHeartbeats 1700000
attribute [local simp] Rat.add_zero Rat.zero_add
abbrev Vec := Nat → Rat
abbrev Word := Int × Nat

def atBase (b : Nat) : List Int → Int
 | [] => 0
 | a::p => a + (b:Int)*atBase b p

def lin (v : Vec) : List Int → Rat
 | [] => 0
 | c::p => (c:Rat)*v 0 + lin (fun i => v (i+1)) p

def limited (n : Nat) (p : List Int) := ∀c∈p,Int.natAbs c ≤ n

def Records (b : Nat) (v : Vec) (w : Word) (y : Rat) :=
  ∃p,atBase b p=w.1 ∧ limited w.2 p ∧ lin v p=y

variable {n m b : Nat} {p q : List Int} {x y : Rat} {v : Vec} {u w : Word}

theorem smallDigit {c : Int} (h : b ∣ c.natAbs) (k : c.natAbs < b) : c=0 := by
  by_cases z : c=0
  · exact z
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr z) h
  omega

theorem separate (l : limited n p) (h : atBase b p=0) (s : n<b) (v : Vec) : lin v p=0 := by
  induction p generalizing v with
  | nil => rfl
  | cons c p ih =>
    obtain ⟨a,d⟩ := List.forall_mem_cons.mp l
    rw [atBase] at h
    have dvd : (b:Int) ∣ c := ⟨-atBase b p,by rw [Int.mul_neg];omega⟩
    have z := smallDigit (b:=b) (c:=c) (by simpa using Int.natAbs_dvd_natAbs.mpr dvd) (by omega)
    subst c
    rw [Int.zero_add] at h
    have z' := (Int.mul_eq_zero.mp h).resolve_left (by omega)
    simp [lin,ih d z']

theorem readZero (h : Records b v u x) (s : u.2<b) (e : u.1=0) : x=0 := by
  obtain ⟨p,a,d,rfl⟩ := h
  exact separate d (a.trans e) s v

def plus (u w : Word) : Word := (u.1+w.1,u.2+w.2)
def mul (a : Int) (w : Word) : Word := (a*w.1,a.natAbs*w.2)
def nothing : Word := (0,0)
def basis (b i : Nat) : Word := ((↑(b^i:Nat):Int),1)

theorem empty : Records b v nothing 0 := ⟨[],rfl,by simp [limited],rfl⟩

theorem unit (b : Nat) (v : Vec) (i : Nat) : Records b v (basis b i) (v i) := by
  induction i generalizing v with
  | zero => exact ⟨[1],by simp [atBase,basis],by simp [limited,basis],by simp [lin]⟩
  | succ i ih =>
    obtain ⟨p,a,d,g⟩ := ih (fun j => v (j+1))
    refine ⟨0::p,?_,List.forall_mem_cons.mpr ⟨by simp,d⟩,?_⟩
    · simp [atBase,a,basis,Nat.pow_succ,Nat.mul_comm]
    simp [lin,g]

theorem combine (a : Int) (p q : List Int) (v : Vec) (b : Nat)
    (d : limited n p) (e : limited m q) :
    let z := Prime98.combine a p q
    atBase b z=a*atBase b p+atBase b q ∧ limited (a.natAbs*n+m) z ∧
    lin v z=(a:Rat)*lin v p+lin v q := by
  induction p generalizing v q with
  | nil =>
    simp only [Prime98.combine,atBase,lin]
    exact ⟨by simp,fun c h => Nat.le_trans (e c h) (Nat.le_add_left _ _),by simp⟩
  | cons c p ih =>
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp d
    have u := Nat.mul_le_mul_left a.natAbs l
    cases q with
    | nil =>
      obtain ⟨f,g,j⟩ := ih [] (fun i => v (i+1)) r e
      clear ih d e
      simp only [Prime98.combine,atBase,lin,Rat.intCast_mul,f,j]
      exact ⟨by grind,List.forall_mem_cons.mpr ⟨by rw [Int.natAbs_mul];omega,g⟩,by grind⟩
    | cons t q =>
      obtain ⟨k,s⟩ := List.forall_mem_cons.mp e
      obtain ⟨f,g,j⟩ := ih q (fun i => v (i+1)) r s
      have z := Int.natAbs_add_le (a*c) t
      rw [Int.natAbs_mul] at z
      clear ih d e
      simp only [Prime98.combine,atBase,lin,Rat.intCast_mul,Rat.intCast_add,f,j]
      exact ⟨by grind,List.forall_mem_cons.mpr ⟨by omega,g⟩,by grind⟩

def blend (a : Int) (u w : Word) := plus (mul a u) w

theorem merge (h : Records b v u x) (k : Records b v w y) (a : Int) :
    Records b v (blend a u w) ((a:Rat)*x+y) := by
  obtain ⟨p,d,l,rfl⟩ := h
  obtain ⟨q,e,r,rfl⟩ := k
  obtain ⟨s,t,f⟩ := combine a p q v b l r
  exact ⟨_,by rw [s,d,e];rfl,t,f⟩

theorem product (h : Records b v w y) (a : Int) : Records b v (mul a w) ((a:Rat)*y) := by
  simpa [blend,plus,nothing] using merge h empty a

#print axioms readZero
#print axioms merge
end Pack104
