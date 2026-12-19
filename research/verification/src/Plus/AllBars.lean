import Plus.Collision
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1600000
theorem inDesc {U : Nat → Rat} {s k : Nat} {x : Rat} (h : x ∈ descending U s k) :
    ∃ i, s<i ∧ i≤s+k ∧ U i=x := by
  induction k with
  | zero => simp [descending] at h
  | succ k ih =>
    rw [descending] at h
    rcases List.mem_cons.mp h with rfl|t
    · exact ⟨s+k+1,by omega,by omega,rfl⟩
    obtain ⟨j,a,b,g⟩ := ih t; exact ⟨j,a,by omega,g⟩
namespace Data
variable {N m r : Nat} (d : Data N m r)
def cutOff (b : Option Bool) := match b with
  | none => 1
  | some _ => 24
def rest (b : Option Bool) := descending (d.track b) (cutOff b) (d.height b-cutOff b)
def ready (b : Option Bool) := (d.rest b).map (bar d.A)
def stamps (b : Bool) := seed.map (d.item b 24)
def copied (b : Bool) := (d.stamps b).map (bar d.A)
theorem recover {b : Option Bool} {v} (h : v∈d.ready b) :
    ∃ i, d.live b i ∧ bar d.A (d.track b i)=v := by
  obtain ⟨_,hh,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,u,w,rfl⟩ := inDesc hh
  refine ⟨i,?_,rfl⟩
  cases b <;> simp only [live,cutOff] at * <;> omega
theorem recoverItem {b : Bool} {v} (h : v∈d.copied b) :
    ∃ a∈seed, bar d.A (d.item b 24 a)=v := by
  simp only [copied,stamps,List.map_map,List.mem_map,Function.comp_apply] at h
  exact h
theorem inv {b : Bool} {a : Nat} (hm : 260≤m) (ha : a∈seed) :
    d.A/d.item b 24 a=d.item b 25 a := by
  have p := (d.partsShort hm b ha (i:=24) (.inl rfl)).1
  apply canc p;rw [Rat.div_mul_cancel (by grind),Rat.mul_comm,d.shapeParts hm b ha]
theorem cross (odd : N%2=1) (hm : 260≤m) (b : Option Bool) (t : Bool) :
    apart (d.ready b) (d.copied t) := by
  intro x h g
  obtain ⟨i,u,rfl⟩ := d.recover h
  obtain ⟨a,j,e⟩ := d.recoverItem g
  rcases (shape_eq e).2 with z|z
  · exact d.separate odd hm t j (.inl rfl) u z.1
  · have k := z.2;rw [d.inv hm j] at k
    exact d.separate odd hm t j (.inr rfl) u k
theorem across (odd : N%2=1) (hm : 260≤m) {f g : Bool} {a b : Nat}
    (ha : a∈seed) (hb : b∈seed)
    (e : bar d.A (d.item f 24 a)=bar d.A (d.item g 24 b)) : a=b ∧ f=g := by
  rcases (shape_eq e).2 with z|z
  · exact d.inject odd hm ha hb z.1
  · have t := z.1
    rw [d.inv hm hb] at t
    exact False.elim (conflict (d.itemParity odd hm f ha (.inl rfl))
      (d.itemParity odd hm g hb (.inr rfl)) (by decide) (by omega) t)

theorem copyNo (odd : N%2=1) (hm : 260≤m) (b : Bool) : (d.copied b).Nodup := by
  rw [copied,stamps,List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp table.1)
  intro a c ha hc ne e
  exact ne (d.across odd hm ha hc e).1

theorem injectBar (odd : N%2=1) {i j : Nat} {f g : Option Bool} (h : d.live f i) (t : d.live g j)
    (e : bar d.A (d.track f i)=bar d.A (d.track g j)) : i=j ∧ f=g := by
  have u := d.liveRange h;have v := d.liveRange t
  have a := d.long odd u.1 u.2.1 u.2.2
  have b := d.long odd v.1 v.2.1 v.2.2
  rcases (shape_eq e).2 with z|z
  · exact d.unique odd u.1 h.2 v.1 t.2 z.1
  · have c := z.1
    have p := Rat.div_mul_cancel (a:=d.A) (b:=d.track g j) (by grind)
    rw [←c] at p
    have h1 : d.track g j<d.track f i := small a.1 (by grind)
    have h2 : d.track f i<d.track g j := small b.1 (by grind)
    grind

theorem stripsNo (odd : N%2=1) (b : Option Bool) : (d.ready b).Nodup := by
  suffices aux : ∀ k, k≤d.height b-cutOff b →
      ((descending (d.track b) (cutOff b) k).map (bar d.A)).Nodup from aux _ (by omega)
  intro k hk
  induction k with
  | zero => simp [descending]
  | succ k ih =>
    rw [descending,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (by omega)⟩
    intro h
    obtain ⟨_,h,e⟩ := List.mem_map.mp h
    obtain ⟨i,l,u,rfl⟩ := inDesc h
    have v : d.live b i ∧ d.live b (cutOff b+k+1) := by
      cases b <;> simp only [live,cutOff] at * <;> omega
    have := d.injectBar odd v.1 v.2 e
    omega
theorem stripsApart (odd : N%2=1) {b t : Option Bool} (ne : b≠t) :
    apart (d.ready b) (d.ready t) := by
  intro x h g
  obtain ⟨i,u,rfl⟩ := d.recover h
  obtain ⟨j,v,e⟩ := d.recover g
  exact ne (d.injectBar odd u v e.symm).2

theorem noCollision (odd : N%2=1) (hm : 260≤m) :
    (d.ready none ++ ((d.ready (some true) ++ d.copied true) ++
      (d.ready (some false) ++ d.copied false))).Nodup := by
  have z : apart (d.copied true) (d.copied false) := by
    intro x h g
    obtain ⟨a,ha,rfl⟩ := d.recoverItem h
    obtain ⟨b,hb,e⟩ := d.recoverItem g
    have := (d.across odd hm hb ha e).2
    contradiction
  have b (f : Bool) : (d.ready (some f)++d.copied f).Nodup :=
    glue (d.stripsNo odd _) (d.copyNo odd hm f) (d.cross odd hm _ _)
  have c (f : Bool) : apart (d.ready none) (d.ready (some f)++d.copied f) :=
    (d.stripsApart odd (by simp)).extend (d.cross odd hm _ _)
  refine glue (d.stripsNo odd _) (glue (b true) (b false) ?_) ((c true).extend (c false))
  intro t h g
  rcases List.mem_append.mp h with h|h
  · exact ((d.stripsApart odd (b:=some true) (t:=some false) (by decide)).extend
      (d.cross odd hm _ _)) t h g
  rcases List.mem_append.mp g with g|g
  · exact d.cross odd hm _ _ t g h
  exact z t h g
#print axioms noCollision
end Data
end Exact
