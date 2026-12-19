import Plus.NarScale
open Poly
namespace Narrow
set_option maxHeartbeats 2000000
variable {p : Nat} {k R W L x y z m : Int}

theorem Small.units (s : Small p k R W L) :
    ¬(p:Int)∣L ∧ ¬(p:Int)∣W ∧ R<p := by
  have a := s.toFrame.light
  have b := s.rpos;have c := s.kpos;have g := s.low
  have d := Int.mul_lt_mul_of_pos_right (show 1<2*k by omega) b
  have u := interval b (show R<p by grind)
  rw [s.area,s.width]
  exact ⟨prod s.hp (interval (by decide) (by omega)) (Zig.noSq s.hp u),
    prod s.hp (interval (by omega) a.1) u,by grind⟩

theorem Small.unitWeight (s : Small p k R W L) (l : 0<m) (b : m<p) :
    ¬(p:Int)∣m*L := by
  have := s.toFrame.light
  exact prod s.hp (interval l b) s.units.1

theorem Small.one (s : Small p k R W L) (l : 0<m) (b : m<p)
    (f : x*y=m*(L*p)) (h : (p:Int)∣y) : ¬ (p:Int)∣x := by
  obtain ⟨a,t⟩ := h
  rw [t] at f
  have P := s.large
  have e : m*L=x*a := Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by grind)
  intro d
  exact s.unitWeight l b (by rw [e];exact Int.dvd_mul_of_dvd_left d)

theorem Small.other (s : Small p k R W L) (f : x*y=m*(L*p)) (h : ¬(p:Int)∣x) :
    (p:Int)∣y := Zig.remove s.hp h ⟨m*L,by grind⟩

theorem Small.paid (s : Small p k R W L) (b : y≤R*p) (f : x*y=m*(L*p))
    (a : 0<y) (h : (p:Int)∣y) :
    ∃ t : Int, 0<t ∧ t≤R ∧ y=p*t ∧ x*t=m*L := by
  obtain ⟨t,e⟩ := h
  have P := s.large
  refine ⟨t,Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega),?_,e,?_⟩
  · by_cases h : R<t
    · have := Int.mul_lt_mul_of_pos_left h (show 0<(p:Int) by omega);grind
    omega
  rw [e] at f
  exact Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by grind)

/-- The data carried down a chain of ordinary box splits. -/
structure BoxData (p : Nat) (k R W L x y m : Int) : Prop where
  pos : 0<m
  budget : m<k
  left : 0<x
  right : 0<y
  thin : x≤W
  long : y≤R*p
  paid : x*y=m*(L*p)
  bank : (p:Int)∣y

def GoodWidth (p : Nat) (k R W L w : Int) : Prop :=
  (∃ b : Int, 0<b ∧ b≤R ∧ w=p*b) ∨
  (¬(p:Int)∣w ∧ w≤W ∧ ∃ b m : Int, 0<b ∧ b≤R ∧ 0<m ∧ m≤k ∧ w*b=m*L)

theorem BoxData.axes (d : BoxData p k R W L x y m) (s : Small p k R W L) :
    GoodWidth p k R W L x ∧ GoodWidth p k R W L y := by
  obtain ⟨b,a,r,g,h⟩ := s.paid d.long d.paid d.right d.bank
  have k1 := Int.le_of_lt d.budget
  have k2 := s.toFrame.light
  exact ⟨.inr ⟨s.one d.pos (by omega) d.paid d.bank,d.thin,b,m,a,r,d.pos,k1,h⟩,.inl ⟨b,a,r,g⟩⟩
end Narrow
