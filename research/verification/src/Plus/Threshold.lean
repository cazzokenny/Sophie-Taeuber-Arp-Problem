import Plus.AllBars
/-! Study 07, main theorem. No remaining length hypotheses. -/
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1500000
theorem Reads.equal {x y : Rat} {q r : Fr} (a : Reads q x) (b : Reads r y)
    (h : q.1*r.2=r.1*q.2) : x=y := by
  have v := congrArg (fun t : Nat => (t:Rat)) h
  simp only [Rat.natCast_mul,←a.eq,←b.eq] at v
  apply canc (Rat.mul_pos a.den b.den);grind

theorem equalBar {x y A : Rat} (pa : 0<A) (p : 0<x) (q : 0<y) (e : min x (A/x)=min y (A/y)) :
    bar A x=bar A y := by
  have a := Rat.div_mul_cancel (a:=A) (b:=x) (by grind)
  have b := Rat.div_mul_cancel (a:=A) (b:=y) (by grind)
  have t : x=y ∨ x=A/y ∨ A/x=y ∨ A/x=A/y := by grind
  have h : x=y ∨ (x=A/y ∧ A/x=y) ∨ A/x=A/y := by
    rcases t with rfl|t|t|t
    · exact .inl rfl
    · exact .inr (.inl ⟨t,canc p (by grind)⟩)
    · exact .inr (.inl ⟨canc q (by grind),t⟩)
    · exact .inr (.inr t)
  unfold bar shape
  rcases h with rfl|t|t
  · rfl
  · grind
  · have u : 0<A/x := by
      rw [Rat.div_def];exact Rat.mul_pos pa (Rat.inv_pos.mpr p)
    have eq := canc u (show x*(A/x)=y*(A/x) by grind)
    rw [eq]

theorem Names.sound {A : Rat} {N : Nat} {s : List Fr} {u : List Rat}
    (b : Names s u) (a : A*N=3) (pn : 0<(N:Rat)) (pa : 0<A)
    (h : (u.map (bar A)).Nodup) : (s.map (short N)).Pairwise Unequal := by
  induction b with
  | nil => simp
  | @cons q x l xs r t ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih h.2⟩
    intro v hv hit
    obtain ⟨q',g,rfl⟩ := List.mem_map.mp hv
    have aux {l xs} (t : Names l xs) (g : q'∈l) : ∃ y∈xs, Reads q' y := by
      induction t with
      | nil => simp at g
      | cons f _ e =>
        rcases List.mem_cons.mp g with rfl|j
        · exact ⟨_,List.mem_cons_self,f⟩
        obtain ⟨w,p,z⟩ := e j;exact ⟨w,List.mem_cons_of_mem _ p,z⟩
    obtain ⟨y,hy,c⟩ := aux t g
    have e := (r.minLength a pn pa).equal (c.minLength a pn pa) hit
    exact h.1 (List.mem_map.mpr ⟨y,hy,(equalBar pa r.pos c.pos e).symm⟩)

namespace Data
variable {N m r : Nat} (d : Data N m r)
theorem stampNames {q : Fr} (f : Bool) (h : Reads q (d.X f 24)) :
    Names (widths.map (Lengths.mul q)) (d.stamps f) := by
  suffices u : ∀ l : List Nat, (∀ a ∈ l, a∈seed) →
      Names ((l.map (fun n => (n,16128))).map (Lengths.mul q)) (l.map (d.item f 24))
      from u seed (fun _ a => a)
  intro l hs
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (h.mul (dimFact (i:=24) (hs a List.mem_cons_self)).1)
      (ih (fun _ t => hs _ (List.mem_cons_of_mem _ t)))

theorem armNames (hm : 260≤m) (f : Bool) :
    Names (arm N m f) (d.rest (some f) ++ d.stamps f) := by
  have e : N≠385 := by have := d.cnt;omega
  have g : N≠77 := by have := d.cnt;omega
  have l := d.xLaw f
  have u := matchPeel d.emptyLaw l.pos (by
    intro j h t;have := l.product j h t;grind) 24 (by omega) (m-24) (by omega)
    (q:=if f then (1,1) else (3*m,N)) (by rw [Nat.add_sub_of_le (by omega : 24≤m)];exact d.xStart f)
  unfold arm
  simp only [beq_iff_eq,e,g,Bool.and_eq_true,false_and,if_false]
  exact u.1.join (d.stampNames f u.2)

include d in
theorem tailDistinct (hm : 260≤m) (odd : N%2=1) :
    ((gold N m r++arm N m true++arm N m false).map (short N)).Pairwise Unequal := by
  have e := (d.goldMatch.join (d.armNames hm true)).join (d.armNames hm false)
  apply e.sound d.area d.pn d.pa
  have h := d.noCollision odd hm
  unfold ready copied at h
  simp only [List.map_append,List.append_assoc] at h ⊢
  exact h

end Data

theorem tailCase (N : Nat) (lo : 781≤N) (odd : N%2=1) (rem : N%3≠0) :
    Attainable N := by
  obtain ⟨m,h,e⟩ := splitCount N (by omega) odd rem
  let d := Data.init (r:=1+m%2) (N:=N) (m:=m) (by omega) (by omega) (by omega)
  exact d.realize h (d.tailDistinct (by omega) odd)
theorem allCoprime (N : Nat) (lo : 73≤N) (odd : N%2=1) (rem : N%3≠0) :
    Attainable N := by
  by_cases h : N<781
  · exact finiteCoprime N lo h odd rem
  exact tailCase N (by omega) odd rem
end Exact

namespace Poly
theorem hexagon73 (N : Nat) (lo : 73≤N) (cop : Nat.gcd N 6=1) : Attainable N := by
  have ex (k : Nat) (d : k ∣ 6) (ne : k≠1) : N%k ≠ 0 := by
    intro z
    have g := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr z) d
    rw [cop,Nat.dvd_one] at g
    contradiction
  exact Exact.allCoprime N lo (by have := ex 2 (by decide) (by decide);omega)
    (ex 3 (by decide) (by decide))

theorem prime73andAbove (N : Nat) (lo : 73≤N) (p : IsPrime N) : Attainable N :=
  Exact.allCoprime N lo (by have := p.2 2 (by omega) (by omega);omega)
    (p.2 3 (by omega) (by omega))

theorem infinitelyManySides (N : Nat) (lo : 73≤N) (cop : Nat.gcd N 6=1) (M : Nat) :
    ∃ s ps, (M:Int)<s ∧ Dissection s N ps := unbounded (hexagon73 N lo cop) M
#print axioms hexagon73
#print axioms prime73andAbove
#print axioms infinitelyManySides
end Poly
