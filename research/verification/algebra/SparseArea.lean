import Std

/- A sparse certificate language for rational area equations. An input
   can be unsorted and need not generate a zero-dimensional ideal. -/
namespace Sparse97
attribute [local simp] Rat.add_zero Rat.zero_add
abbrev Mono := List Nat
abbrev Term := Mono × Int
abbrev Pol := List Term
abbrev Point := Nat → Rat
abbrev Rows := List Pol

def mon (x : Point) : Mono → Rat
 | [] => 1
 | a::l => x a * mon x l

def val (x : Point) : Pol → Rat
 | [] => 0
 | (m,c)::q => (c:Rat)*mon x m + val x q

def addVar (a : Nat) : Mono → Mono
 | [] => [a]
 | b::l => if b≤a then a::b::l else b::addVar a l

def shift : Mono → Mono → Mono
 | [],l => l
 | a::r,l => addVar a (shift r l)

def scale (k : Int) (u : Mono) (p : Pol) : Pol :=
 if k=0 then [] else p.map fun (m,c) => (shift u m,k*c)

def const (k : Int) : Pol := if k=0 then [] else [([],k)]
def atom (i : Nat) : Pol := [([i],1)]

def before (m n : Mono) :=
 m.length>n.length || (m.length==n.length && List.compareLex compare m n == .lt)

def merge : Nat → Pol → Pol → Pol
 | 0,p,q => p++q
 | _+1,[],q => q
 | _+1,p,[] => p
 | n+1,(a,c)::p,(b,d)::q =>
    if a=b then
      if c+d=0 then merge n p q else (a,c+d)::merge n p q
    else if before a b then (a,c)::merge n p ((b,d)::q)
    else (b,d)::merge n ((a,c)::p) q

def add (p q : Pol) : Pol := merge (p.length+q.length) p q
def times : Pol → Pol → Pol
 | [],_ => []
 | (m,c)::p,q => add (scale c m q) (times p q)
def zeroAt (x : Point) (B : Rows) := ∀p∈B,val x p=0

variable (x : Point)
@[simp] theorem varValue (a : Nat) (m : Mono) :
    mon x (addVar a m)=x a*mon x m := by
  induction m with
  | nil => rfl
  | cons b l ih =>
    rw [addVar]
    split
    · rfl
    simp only [mon,ih];grind

@[simp] theorem shiftValue (a b : Mono) :
    mon x (shift a b)=mon x a*mon x b := by
  induction a with
  | nil => simp [shift,mon]
  | cons i t ih => simp only [shift,varValue,ih,mon];grind

@[simp] theorem scaleValue (c : Int) (u : Mono) (p : Pol) :
    val x (scale c u p)=(c:Rat)*mon x u*val x p := by
  unfold scale
  split
  · subst c;simp [val]
  induction p with
  | nil => simp [val]
  | cons t p ih =>
    rcases t with ⟨m,k⟩
    simp only [List.map_cons,val,Rat.intCast_mul,shiftValue,ih];grind

@[simp] theorem constValue (c : Int) : val x (const c)=(c:Rat) := by
  unfold const;split <;> simp_all [val,mon]

@[simp] theorem atomValue (i : Nat) : val x (atom i)=x i := by
  simp [atom,val,mon]

theorem appendValue (p q : Pol) : val x (p++q)=val x p+val x q := by
  induction p with
  | nil => simp [val]
  | cons t p ih => rcases t with ⟨m,k⟩; simp only [List.cons_append,val,ih];grind

theorem mergeValue (n : Nat) (p q : Pol) : val x (merge n p q)=val x p+val x q := by
  induction n generalizing p q with
  | zero => exact appendValue x p q
  | succ n ih =>
    match p,q with
    | [],q => simp [merge,val]
    | (a,c)::p,[] => simp [merge,val]
    | (a,c)::p,(b,d)::q =>
      rw [merge]
      split
      · subst b
        split
        · rename_i h
          have t := congrArg (fun y : Int => (y:Rat)) h
          dsimp only at t
          rw [Rat.intCast_add,Rat.intCast_zero] at t
          simp only [val,ih];grind
        simp only [val,ih,Rat.intCast_add];grind
      split <;> simp only [val,ih] <;> grind

@[simp] theorem addValue (p q : Pol) : val x (add p q)=val x p+val x q :=
  mergeValue x _ _ _

@[simp] theorem timesValue (p q : Pol) : val x (times p q)=val x p*val x q := by
  induction p with
  | nil => simp [val,times]
  | cons u p ih =>
    rcases u with ⟨m,k⟩
    simp only [times,val,addValue,scaleValue,ih];grind

#print axioms timesValue
end Sparse97
