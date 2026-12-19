import Plus.Work69Bays
import Plus.Work69Caps
import Plus.Work69Turn
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

theorem nestedPair (g : Dissection s k ps) {f : Box → Box} (m : Few.Action f)
    (a : p∈ps) (b : q∈ps) (j : p≠q) (n : Under p (f q) ∨ Under (f q) p) : False := by
  have t := Join20.equalOfPerfect g
  have u := t.areas _ a
  have v := t.areas _ b
  have e : 0<(k:Int) := by have := g.nontrivial;omega
  have y := Int.mul_pos g.side g.side
  have z : 0<p.area := by
    apply Classical.byContradiction;intro h
    have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤(k:Int)) (by omega : p.area≤0)
    rw [Int.pow_succ,Int.pow_one] at u
    omega
  have d : p.area=(f q).area := by
    rw [←(m.iso _).sameArea]
    exact Int.eq_of_mul_eq_mul_left (by omega : (k:Int)≠0) (u.trans v.symm)
  have x : p=f q := by
    rcases n with l|l
    · exact Few.included (t.ok _ a) (m.ok _ (t.ok _ b)) (fun _ => below l) z d
    exact (Few.included (m.ok _ (t.ok _ b)) (t.ok _ a) (fun _ => below l)
      (by omega) d.symm).symm
  apply noncongruent (whole g) a b j
  rw [x]
  exact (m.iso _).symm

theorem eastImpossible (g : Dissection s k ps) (r : Division (hex s) qs) (l : qs.length≤4)
    (h : OneSplit ps qs) (u : Deep (hex s) v) (t : Deep (hex s) w)
    (f : Wall (gate qs) v E w) (a : Arms (gate qs) v E) (b : Arms (gate qs) w W) :
    False := by
  have j := eastZones r u t f a b
  obtain ⟨p,m,x⟩ := exactZone r l j j.zero
  obtain ⟨q,n,y⟩ := exactZone r l j j.one
  obtain ⟨o,i,z⟩ := exactZone r l j j.two
  obtain ⟨d,v',w'⟩ := exactZone r l j j.three
  by_cases e : p∈ps ∧ q∈ps
  · exact nestedPair g (actionM 0) e.1 e.2 (x.diff y (r.ok _ m) (by decide))
      (reflectedEnds x y f.1 (r.ok _ m) (r.ok _ n))
  have first : o∈ps := by
    have f1 := h _ m _ i (x.diff z (r.ok _ m) (by decide))
    have f2 := h _ n _ i (y.diff z (r.ok _ n) (by decide))
    grind
  have last : d∈ps := by
    have f1 := h _ m _ v' (x.diff w' (r.ok _ m) (by decide))
    have f2 := h _ n _ v' (y.diff w' (r.ok _ n) (by decide))
    grind
  exact nestedPair g barAction first last (z.diff w' (r.ok _ i) (by decide))
    (reflectedCaps z w' f.1 (r.ok _ i) (r.ok _ v'))

theorem oppositePair (d : D) :
    ∀{ps qs : List Box} {v w : V}, Dissection s k ps → Division (hex s) qs →
      qs.length≤4 → OneSplit ps qs → Deep (hex s) v → Deep (hex s) w →
      Wall (gate qs) v d w → Arms (gate qs) v d → Arms (gate qs) w (rev d) → False := by
  induction d using fromEast with
  | h => exact fun g r l f u t i a b => eastImpossible g r l f u t i a b
  | t d ih =>
    intro ps qs v w g r l f u t i a b
    apply ih (turnedPerfect g) (turnDivision r) (by simpa using l) f.rot (dspin u) (dspin t)
    · rw [←spunGates];exact i.rot
    · rw [←spunGates];exact a.rot
    rw [←spunGates,commute];exact b.rot

#print axioms oppositePair

end Floor69
