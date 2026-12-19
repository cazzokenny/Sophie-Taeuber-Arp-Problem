import Plus.Ring65Filter
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

open Shape

def axis : Shape → D
  | P1 | P2 | P3 => N
  | _ => L
def checkSign (t : Shape) (a b c d : Int) : Flags := match t with
  | P1 => sign (a) (b) (c) (d)
  | P2 => sign (b) (c) (d) (a + d)
  | P3 => sign (b) (d) (a + d) (b + c)
  | T1 => sign (a) (b) (d) (c + d)
  | T2 => sign (b) (d) (a + d) (c + d)
  | T3 => sign (a) (b) (c) (c + d)
  | T4 => sign (b) (c) (a + d) (c + d)
  | T5 => sign (a) (c) (a + d) (c + d)

/-- The arithmetic part of a sign case, before checking its geometric inequalities. -/
def equations (k : Nat) (t : Shape) (z : Flags) (s a b c d : Int) := match t with
  | P1 => quadraticP1 s k a b c d
      (sq z.p (a)) (sq z.q (b)) (sq z.r (c)) (sq z.t (d))
  | P2 => quadraticP2 s k a b c d
      (sq z.p (b)) (sq z.q (c)) (sq z.r (d)) (sq z.t (a + d))
  | P3 => quadraticP3 s k a b c d
      (sq z.p (b)) (sq z.q (d)) (sq z.r (a + d)) (sq z.t (b + c))
  | T1 => quadraticT1 s k a b c d
      (sq z.p (a)) (sq z.q (b)) (sq z.r (d)) (sq z.t (c + d))
  | T2 => quadraticT2 s k a b c d
      (sq z.p (b)) (sq z.q (d)) (sq z.r (a + d)) (sq z.t (c + d))
  | T3 => quadraticT3 s k a b c d
      (sq z.p (a)) (sq z.q (b)) (sq z.r (c)) (sq z.t (c + d))
  | T4 => quadraticT4 s k a b c d
      (sq z.p (b)) (sq z.q (c)) (sq z.r (a + d)) (sq z.t (c + d))
  | T5 => quadraticT5 s k a b c d
      (sq z.p (a)) (sq z.q (c)) (sq z.r (a + d)) (sq z.t (c + d))

def inCell (t : Shape) (z : Flags) (s a b c d : Int) :=
  Range s (axis t) a b c d ∧ checkSign t a b c d=z

theorem readBranch {t : Shape} {z : Flags} (r : run s k t z) :
    ∃a b c d,inCell t z s a b c d ∧ equations k t z s a b c d := by
  cases t <;> obtain ⟨a,b,c,d,h,i,j⟩ := r <;> exact ⟨_,_,_,_,⟨h,i⟩,j⟩

theorem heightBounds {t : Shape} {z : Flags} {a b c d : Int} (r : inCell t z s a b c d) :
    0<s ∧ 0<d-b ∧ d-b<2*s := by
  have h := r.1;unfold Range at h;omega

structure Candidate where
  layout : Shape
  flags : Flags
  count : Nat
  den : Int
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def matchesRow (w : Candidate) (k : Nat) (t : Shape) (z : Flags) (s a b c d : Int) :=
  t=w.layout ∧ z=w.flags ∧ k=w.count ∧
    w.den*a=w.a*s ∧ w.den*b=w.b*s ∧ w.den*c=w.c*s ∧ w.den*d=w.d*s

def candidates : List Candidate :=
  [⟨P1,⟨true,false,false,false⟩,10,10,-4,-5,6,-2⟩,
   ⟨P1,⟨true,true,false,true⟩,10,10,-6,2,4,5⟩,
   ⟨T1,⟨true,true,false,false⟩,10,20,-3,-14,4,-4⟩,
   ⟨T1,⟨true,true,false,false⟩,10,10,-7,-6,-6,4⟩,
   ⟨T1,⟨true,true,false,true⟩,10,20,-3,-14,4,-4⟩,
   ⟨T2,⟨true,false,false,false⟩,10,5,-2,-3,-3,2⟩,
   ⟨T2,⟨true,false,false,false⟩,10,10,-7,-3,-3,7⟩,
   ⟨T2,⟨true,false,true,false⟩,10,5,-2,-3,-3,2⟩,
   ⟨T2,⟨true,false,true,false⟩,10,10,-7,-3,-3,7⟩,
   ⟨T2,⟨true,true,true,true⟩,10,5,-10,0,-3,1⟩,
   ⟨T4,⟨false,false,false,false⟩,10,10,-7,-6,0,4⟩,
   ⟨T4,⟨false,true,false,false⟩,10,5,-17,9,-15,14⟩,
   ⟨T4,⟨false,true,false,false⟩,10,10,-7,-6,0,4⟩,
   ⟨P1,⟨true,false,false,false⟩,13,529932,-261569,46956,387495,346494⟩,
   ⟨P1,⟨true,true,false,true⟩,13,529932,-387495,-346494,261569,-46956⟩,
   ⟨P2,⟨false,false,false,false⟩,13,2990,-8280,10985,-1932,11960⟩,
   ⟨P1,⟨true,false,false,false⟩,17,1143420,-610945,276828,616455,840750⟩,
   ⟨P1,⟨true,true,false,true⟩,17,1143420,-616455,-840750,610945,-276828⟩,
   ⟨P2,⟨false,false,false,false⟩,17,5270,-14880,19805,-3348,21080⟩,
   ⟨P3,⟨true,false,false,true⟩,17,34,-1,-51,5,-17⟩,
   ⟨P3,⟨true,false,false,true⟩,17,34,-5,17,1,51⟩]

theorem candidateCount : candidates.length=21 := by decide

instance cellDecidable (t : Shape) (z : Flags) (s a b c d : Int) :
    Decidable (inCell t z s a b c d) := by unfold inCell Range;infer_instance

theorem testNegative (g : Int) (e : 0<g) (x : Int) :
    decide (g*x<0) = decide (x<0) := by
  have t : g*x<0 ↔ x<0 := by
    constructor
    · intro h
      by_cases j : 0≤x
      · have := Int.mul_nonneg (Int.le_of_lt e) j;omega
      omega
    intro h;have := Int.mul_lt_mul_of_pos_left h e;omega
  simp [t]

theorem scaleRange {a b c d g : Int} (e : 0<g) (u : Range s j a b c d) :
    Range (g*s) j (g*a) (g*b) (g*c) (g*d) := by
  have m : lastX j (g*b) (g*c) (g*d) = g*lastX j b c d := by
    unfold lastX;split <;> grind
  unfold Range
  rw [m,←Int.mul_neg,←Int.mul_add,←Int.mul_add]
  obtain ⟨l,r,t,h,i,f,n,q⟩ := u
  exact ⟨Int.mul_lt_mul_of_pos_left l e,Int.mul_lt_mul_of_pos_left r e,
    Int.mul_lt_mul_of_pos_left t e,Int.mul_lt_mul_of_pos_left h e,
    Int.mul_lt_mul_of_pos_left i e,Int.mul_lt_mul_of_pos_left f e,
    Int.mul_lt_mul_of_pos_left n e,Int.mul_lt_mul_of_pos_left q e⟩

theorem scaleCell {a b c d g : Int} {t : Shape} {z : Flags} (e : 0<g)
    (r : inCell t z s a b c d) : inCell t z (g*s) (g*a) (g*b) (g*c) (g*d) := by
  refine ⟨scaleRange e r.1,?_⟩
  rw [←r.2]
  cases t <;> simp only [checkSign,sign,←Int.mul_add,testNegative g e]

theorem cancelCell {a b c d g : Int} {t : Shape} {z : Flags} (e : 0<g)
    (r : inCell t z (g*s) (g*a) (g*b) (g*c) (g*d)) : inCell t z s a b c d := by
  have m (x y : Int) (h : g*x < g*y) : x<y := by
    by_cases l : y≤x
    · have := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt e);omega
    omega
  obtain ⟨u,w⟩ := r
  have b0 : lastX (axis t) (g*b) (g*c) (g*d) = g*lastX (axis t) b c d := by
    unfold lastX;split <;> grind
  unfold Range at u
  rw [b0,←Int.mul_neg,←Int.mul_add,←Int.mul_add] at u
  obtain ⟨l,r,t',h,i,f,n,q⟩ := u
  refine ⟨⟨m _ _ l,m _ _ r,m _ _ t',m _ _ h,m _ _ i,m _ _ f,m _ _ n,m _ _ q⟩,?_⟩
  cases t <;> simpa only [checkSign,sign,←Int.mul_add,testNegative g e] using w

def bad (w : Candidate) : Bool := decide
  (0<w.den ∧ ¬inCell w.layout w.flags w.den w.a w.b w.c w.d)

theorem allBad : candidates.all bad=true := by decide +kernel

theorem rejected {a b c d : Int} {t : Shape} {z : Flags}
    (r : inCell t z s a b c d) (w : Candidate) (m : w∈candidates)
    (h : matchesRow w k t z s a b c d) : False := by
  have p := of_decide_eq_true (show decide
    (0<w.den ∧ ¬inCell w.layout w.flags w.den w.a w.b w.c w.d)=true from List.all_eq_true.mp allBad w m)
  have l := scaleCell p.1 r
  obtain ⟨e,f,_,ua,ub,uc,ud⟩ := h
  rw [e,f,ua,ub,uc,ud,Int.mul_comm w.den,Int.mul_comm w.a,Int.mul_comm w.b,
    Int.mul_comm w.c,Int.mul_comm w.d] at l
  exact p.2 (cancelCell (heightBounds r).1 l)

/-- This completeness statement is the computational obligation.
No sign or containment test is assumed other than 0 < height < 2. -/
def CompleteAt (k : Nat) := ∀t z,(t,z)∈remaining k → ∀s a b c d : Int,
  0<s → 0<d-b → d-b<2*s → equations k t z s a b c d →
  ∃w∈candidates,matchesRow w k t z s a b c d

theorem fromComplete (h : CompleteAt k) : ¬Unresolved s k := by
  rintro ⟨t,z,m,u⟩
  obtain ⟨a,b,c,d,r,w⟩ := readBranch u
  obtain ⟨v,l,o⟩ := heightBounds r
  obtain ⟨q,f,n⟩ := h t z m s a b c d v l o w
  exact rejected r q f n

theorem result (u : Narrow04.Index k) (g : Dissection s k ps) (e : CompleteAt k) :
    NoSmall (hex s) ps ∧
      ∃n,Weave.Count s ps n ∧ 0<n ∧ 1+5*n≤k ∧
        (k=10 → n=1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
          active (hex s) (cuts (hex s) ps) w → Weave.Walk s ps v w) ∧
        (k=11 ∨ k=13 → n≤2) ∧ (k=17 → n≤3) :=
  conclusion u g (fromComplete e)

#print axioms rejected
#print axioms fromComplete
#print axioms result
end Ring65
