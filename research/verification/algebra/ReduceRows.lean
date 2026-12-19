import ClearContent
namespace Sparse97
set_option maxHeartbeats 1500000
/- Quotients are search hints. Even a poor choice can only subtract a
multiple of a previously checked zero. Fuel exhaustion returns the
actual remainder. -/

def quotient : Mono → Mono → Option Mono
 | [],[] => some []
 | [],_::_ => none
 | a::s,[] => some (a::s)
 | a::s,b::t =>
    if a=b then quotient s t else
    if a>b then (quotient s (b::t)).map (a::·) else none

abbrev Hit := Int × Int × Mono × Pol
def lookup (t : Term) (p : Pol) : Option Hit :=
 match p with
 | [] => none
 | (m,b)::_ =>
    (quotient t.1 m).map (fun u =>
       let g := (Int.gcd b t.2 : Int)
       (b/g,-(t.2/g),u,p))

def locate (B : Rows) (p : Pol) :=
  p.findSome? (fun t => B.findSome? (lookup t))

variable {x : Point} {z : Rat} {a : Frac} {B : Rows} {p : Pol}

theorem found {α β : Type} {l : List α} {f : α → Option β} {y : β}
    (h : l.findSome? f=some y) : ∃t∈l,f t=some y := by
  obtain ⟨r,t,s,rfl,v,_⟩ := List.findSome?_eq_some_iff.mp h
  exact ⟨t,by simp,v⟩

theorem memberHit {h : Hit} (v : locate B p=some h) : h.2.2.2∈B := by
  obtain ⟨t,_,u⟩ := found v
  obtain ⟨f,k,l⟩ := found u
  unfold lookup at l
  split at l
  · contradiction
  obtain ⟨m,_,e⟩ := Option.map_eq_some_iff.mp l
  subst h
  exact k

def reduce (B : Rows) : Nat → Frac → Frac
 | 0,a => trim a
 | n+1,a =>
   match locate B a.1 with
   | none => trim a
   | some (b,c,m,f) =>
      let r := update a b c m f
      reduce B n (if n%4=0 then trim r else r)

theorem reduceOk (h : zeroAt x B) (v : Represents x a z) (n : Nat) :
    Represents x (reduce B n a) z := by
  induction n generalizing a with
  | zero => exact trimOk v
  | succ n ih =>
    rw [reduce];split
    · exact trimOk v
    rename_i b c m f e
    have g : f∈B := memberHit e
    have t := updateOk v m f (h f g) b c
    apply ih
    dsimp only
    split
    · exact trimOk t
    exact t

/-- A common multiplier, constructed with componentwise maximum exponents. -/
def missing : Mono → Mono → Mono
 | [],_ => []
 | a::t,l => if l.contains a then missing t (l.erase a) else a::missing t l

def pairRow (p q : Pol) : Pol :=
 match p,q with
 | (m,a)::_ ,(n,b)::_ =>
   add (scale b (missing n m) p) (scale (-a) (missing m n) q)
 | _,_ => []

theorem pairZero {q : Pol} (u : val x p=0) (w : val x q=0) :
    val x (pairRow p q)=0 := by
  unfold pairRow;split
  · simp only [addValue,scaleValue,u,w];grind
  rfl

def normal (B : Rows) (p : Pol) : Pol :=
  (reduce B 8192 (p,0)).1

theorem normalZero (h : zeroAt x B) (u : val x p=0) : val x (normal B p)=0 := by
  have t : Represents x (p,0) 0 := ⟨by simp [u],by simp⟩
  exact (reduceOk h t 8192).1.trans (by simp)

#print axioms normalZero
end Sparse97
