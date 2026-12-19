import Plus.Network
open Poly
namespace Contact
set_option maxHeartbeats 1400000
def marked (k : Nat) (f : Seam → Prop) (e : Seam) :=
  e.l<k ∧ e.r<k ∧ f e
def deep (k p t : Nat) := marked k (fun e => ¬low p (e.a.scale (p^t)) (e.b.scale (p^t)))
def thin (p : Nat) := marked p (fun e => ¬low p e.a e.b ∧ ¬O p (det e.a e.b))

variable {p k t r h : Nat} {es : List Seam} {xs : List Nat}
theorem Plan.border (g : Plan k es) (p t : Nat) (e : Seam) (w : e∈es)
    (u : ¬(e.l<k ∧ e.r<k)) : low p (e.a.scale t) (e.b.scale t) := by
  have v := g.edges e w
  have m (x : Rat) (k : x=1 ∨ x= -1) : O p (t*x) := by
    rcases k with k|k
    · exact (O.natural p t).change (by rw [k];grind)
    · exact (O.natural p t).neg.change (by rw [k];grind)
  rcases g.outer e w (by omega) with ⟨b,z⟩|⟨b,z⟩|⟨b,z⟩
  · exact .inl ⟨by simp only [Point.scale,b],m _ z⟩
  · exact .inr (.inl ⟨by simp only [Point.scale,b],m _ z⟩)
  · have f (a : Point) : (a.scale t).z=t*a.z := by unfold Point.z Point.scale;dsimp;grind
    exact .inr (.inr ⟨by rw [f,f,b],by rw [f];exact m _ z⟩)

theorem lowerPower (hp : IsPrime p) (l : 2*t≤r)
    (u : p^h∣6) (v : ¬p^(h+1)∣6)
    (d : p^(h+r)∣6*(p^t)^2*k) : p^(r-2*t)∣k := by
  obtain ⟨a,e⟩ := u
  have n : ¬p∣a := by
    intro b
    apply v
    rw [Nat.pow_succ,e]
    exact Nat.mul_dvd_mul_left _ b
  let c := p^h*(p^t)^2
  have z : 0<p := by have := hp.1;omega
  have b : 0<c := Nat.mul_pos (Nat.pow_pos z) (Nat.pow_pos (Nat.pow_pos z))
  have f : p^(h+r)=c*p^(r-2*t) := by
    unfold c
    rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,show h+t*2+(r-2*t)=h+r by omega]
  have g : 6*(p^t)^2*k=c*(a*k) := by unfold c;rw [e];grind
  rw [f,g] at d
  exact ((Junction.cop hp n).pow_left _).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left b d)

/-- The divisibility theorem even for unions of components. No maximality
of the cut, or simple connectedness of its interior, is assumed. -/
theorem adjacency (hp : IsPrime p) (g : Plan k es) (sel : Selection k xs)
    (l : 2*t<r) (u : p^h∣6) (v : ¬p^(h+1)∣6) (w : p^(h+r)∣k)
    (e : Closed es (deep k p t) xs) : p^(r-2*t)∣xs.length := by
  apply lowerPower hp (Nat.le_of_lt l) u v
  apply g.divisor sel e _ w
  intro a b z
  apply costLow
  by_cases j : a.l<k ∧ a.r<k
  · by_cases q : low p (a.a.scale (p^t)) (a.b.scale (p^t))
    · exact q
    exact False.elim (z ⟨j.1,j.2,q⟩)
  exact g.border p _ a b j

theorem lengthBound (u : Selection k xs) : xs.length≤k := by
  suffices g : ∀ ys : List Nat, (∀ i∈xs,i∈ys) → xs.length≤ys.length by
    simpa using g (List.range k) (fun i h => List.mem_range.mpr (u.2 i h))
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro ys f
    obtain ⟨r,s,rfl⟩ := List.append_of_mem (f x List.mem_cons_self)
    have z := List.nodup_cons.mp u.1
    have w : Selection k xs := ⟨z.2,fun a b => u.2 a (List.mem_cons_of_mem _ b)⟩
    have c := ih w (r++s) (by
      intro a b
      have f1 := f a (List.mem_cons_of_mem _ b)
      have g1 : a≠x := by intro eq;subst a;exact z.1 b
      simpa [g1] using f1)
    simp only [List.length_cons,List.length_append] at *;omega

theorem primeSize (hp : IsPrime p) (gt : 3<p) (u : Selection p xs) (d : p∣6*xs.length) :
    xs.length=0 ∨ xs.length=p := by
  have f : ¬p∣6 := by
    have a := hp.2 2 (by omega) (by omega)
    have b := hp.2 3 (by omega) (by omega)
    intro e;have := Nat.le_of_dvd (by decide : 0<6) e
    rcases (show p=4 ∨ p=5 ∨ p=6 by omega) with h|h|h
    · rw [h] at e;exact (by decide : ¬4∣6) e
    · rw [h] at e;exact (by decide : ¬5∣6) e
    · omega
  have v := (Junction.cop hp f).dvd_of_dvd_mul_left d
  by_cases w : 0<xs.length
  · have := Nat.le_of_dvd w v;have := lengthBound u;omega
  omega

theorem refined (hp : IsPrime p) (gt : 3<p) (g : Plan p es) : connected p es (thin p) := by
  intro xs u v
  apply primeSize hp gt u
  have h : p^1∣p := by simp
  have f : ∀ e∈es, ¬thin p e → O p (charge p 1 e) := by
    intro e b k
    have j (a : Point) : a.scale 1=a := by
      cases a;simp only [Point.scale,Point.mk.injEq];grind
    unfold charge;rw [j,j]
    by_cases l : e.l<p ∧ e.r<p
    · apply sparse hp (g.edges e b).2.2.2.2
      unfold thin marked at k;grind
    have w := g.border p 1 e b l
    rw [j,j] at w
    exact costLow w
  simpa using g.divisor u v f h

theorem connectedDeep (hp : IsPrime p) (gt : 3<p) (g : Plan p es) :
    connected p es (deep p p 0) := by
  apply fun xs u w => refined hp gt g xs u ?_
  intro e l b
  apply w e l
  obtain ⟨h,k,n,_⟩ := b
  have j (a : Point) : a.scale (p^0)=a := by
    cases a;simp only [Point.scale,Point.mk.injEq,Nat.pow_zero];grind
  exact ⟨h,k,by dsimp only;rw [j,j];exact n⟩
#print axioms adjacency
#print axioms refined
end Contact
