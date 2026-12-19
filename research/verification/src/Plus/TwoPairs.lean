import Plus.CutTree
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1500000

theorem descLength (U : Nat → Rat) (i k : Nat) : (descending U i k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [descending,ih]

theorem duplicatePerm {A : Type} (xs ys zs : List A) (x y : A) :
    (xs ++ ((ys++[x]) ++ (zs++[y]))).Perm (x::y::(xs++(ys++zs))) := by
  have g : (xs ++ ((ys++[x]) ++ (zs++[y]))).Perm (x::((xs++ys++zs)++[y])) := by
    rw [← List.append_assoc xs (ys++[x]),←List.append_assoc xs ys, List.append_assoc (xs++ys) [x]]
    simp only [List.cons_append,List.nil_append]
    rw [List.append_assoc (xs++ys) zs]
    exact List.perm_middle
  apply g.trans;apply List.Perm.cons
  rw [List.append_assoc xs ys zs]
  simpa using (List.perm_middle (a:=y) (l₁:=xs++(ys++zs)) (l₂:=[]))

namespace Data
variable {N m r : Nat} (d : Data N m r)
theorem rawInject (odd : N%2=1) {i j : Nat} {f g : Option Bool}
    (a : 2≤i) (b : i≤d.height f) (u : 2≤j) (v : j≤d.height g)
    (e : bar d.A (d.track f i)=bar d.A (d.track g j)) : i=j ∧ f=g := by
  have x := (d.lemma73 odd).1 f i a b
  have y := (d.lemma73 odd).1 g j u v
  rcases (shape_eq e).2 with z|z
  · exact d.unique odd a b u v z.1
  have c := z.1
  have p := Rat.div_mul_cancel (a:=d.A) (b:=d.track g j) (by grind)
  rw [←c] at p
  have h1 : d.track g j<d.track f i := small x.1 (by grind)
  have h2 : d.track f i<d.track g j := small y.1 (by grind)
  grind

theorem rawUnique (odd : N%2=1) (b : Option Bool) : (d.body b).Nodup := by
  suffices aux : ∀ k, k≤d.height b-1 →
      ((descending (d.track b) 1 k).map (bar d.A)).Nodup from aux _ (by omega)
  intro k hk
  induction k with
  | zero => simp [descending]
  | succ k ih =>
    rw [descending,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (by omega)⟩
    intro h
    obtain ⟨_,hh,e⟩ := List.mem_map.mp h
    obtain ⟨i,l,u,rfl⟩ := inDesc hh
    have := d.rawInject odd (by omega) (by omega) (by omega) (by omega) e
    omega
theorem rawApart (odd : N%2=1) {b t : Option Bool} (ne : b≠t) :
    apart (d.body b) (d.body t) := by
  intro x h g
  obtain ⟨_,hh,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,gg,e⟩ := List.mem_map.mp g
  obtain ⟨i,l,u,rfl⟩ := inDesc hh
  obtain ⟨j,l',u',rfl⟩ := inDesc gg
  exact ne (d.rawInject odd (by omega) (by omega) (by omega) (by omega) e.symm).2

theorem inBody (b : Bool) : d.duplicate b ∈ d.body (some b) := by
  have t (i : Nat) (g : 0<i) : d.X b 2 ∈ descending (d.X b) 1 i := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [descending]
      by_cases c : i=0
      · subst i;exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih (by omega))
  exact List.mem_map_of_mem (f:=bar d.A) (t (m-1) (by have := d.nmin;omega))

def panels (s : Int) (ps : List Box) :=
  ∃ (p : Int) (front : List Key), 0<p ∧ p<s ∧ sc s d.c p ∧
    Tree d.A 1 d.W (d.twin true) ∧ Tree d.A 1 d.W (d.twin false) ∧
    (d.twin true).length=m ∧ (d.twin false).length=m ∧
    Layout d.A s (tile s (s-p) 0) (d.twin true) ∧
    Layout d.A s (tile (s-p) s 0) (d.twin false) ∧
    ps.map (key s)=front++(d.twin true++d.twin false)
theorem witness (odd : N%2=1) : ∃ s ps, TwoPairs s N ps ∧ d.panels s ps := by
  obtain ⟨e,u,v,me,hu,hv,pe⟩ := d.centre
  have h1 : d.ell-1=m+r-2 := by unfold ell;omega
  have g : e=d.raw none := me.uniq d.goldMatch
  subst e
  have j : Plan d.A 1 d.W 0 _ := d.terminal true
  have k : Plan d.A d.W 1 0 _ := d.terminal false
  have f := eventually.both j (eventually.both k pe)
  obtain ⟨s,hs,⟨left,right,big⟩,⟨p,hp⟩,⟨t,ht⟩⟩ :=
    (f.both ((clearRat d.c).both (clearRat d.t))).some
  have sw := (one s).sub hp;have sh := (one s).add hp
  have w := d.span;have c := d.pc
  have l := single (A:=d.A) hs sh ht hp (by grind) w.1 (Rat.le_of_lt c) d.tip
  obtain ⟨ps,cov,o,ks⟩ := assemble (hp.pos hs c) (hp.lt ht hs w.1) (ht.lt (one s) hs w.2)
    (left _ _ _ (one s) sw (zero s)) (right _ _ _ sw (one s) (zero s))
    (big _ _ _ (sh.sub ht) sh hp) l
  let front := d.body none ++ [shape u v d.c] ++ [shape d.S d.t d.c]
  let reps := front ++ (d.body (some true) ++ d.body (some false))
  have perm : (ps.map (key s)).Perm (d.duplicate true :: d.duplicate false :: reps) := by
    rw [ks];exact duplicatePerm front _ _ _ _
  have m3 := d.nmin;have cnt := d.cnt
  have size : reps.length+2=N := by
    simp only [reps,front,body,raw,height,descLength,List.length_append,List.length_cons,
      List.length_nil,List.length_map];omega
  have sep : apart (d.body (some true)) (d.body (some false)) := d.rawApart odd (by decide)
  have ub : (d.body none ++ (d.body (some true) ++ d.body (some false))).Nodup :=
    glue (d.rawUnique odd _) (glue (d.rawUnique odd _) (d.rawUnique odd _) sep)
      ((d.rawApart odd (by simp)).extend (d.rawApart odd (by simp)))
  have nd : reps.Nodup := by
    apply finalKeys d.pc hu hv
    rw [List.map_append,List.map_append,List.append_assoc]
    exact ub
  have aa := d.inBody true;have bb := d.inBody false
  have na : d.duplicate true≠d.duplicate false := by
    intro ne;rw [ne] at aa;exact sep _ aa bb
  have eq (p : Box) (hp : p∈ps) : (N:Int)*p.area=6*s^2 := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,(o p hp).2]
    have g := congrArg (fun x : Rat => x*(s:Rat)^2) d.area;dsimp only at g;grind
  have count (b : Bool) : (d.twin b).length=m := by
    simp only [twin,body,raw,height,List.length_append,List.length_map,descLength,
      List.length_cons,List.length_nil];omega
  have panel : d.panels s ps :=
    ⟨p,front,hp.pos hs c,hp.lt (one s) hs (by grind),hp,d.tree true,d.tree false,
      count true,count false,left _ _ _ (one s) sw (zero s),right _ _ _ sw (one s) (zero s),ks⟩
  refine ⟨s,ps,⟨⟨hs,?_,fun i h => (o i h).1,eq,cov⟩,?_,_,_,reps,na,?_,?_,nd,size,perm⟩,panel⟩
  · have y := perm.length_eq;simp only [List.length_map,List.length_cons] at y;omega
  · intro x hx y hy
    exact keyComplete hs (Rat.intCast_inj.mp ((o x hx).2.trans (o y hy).2.symm))
  · exact List.mem_append_right _ (List.mem_append_left _ aa)
  · exact List.mem_append_right _ (List.mem_append_right _ bb)
include d in
theorem pairs (odd : N%2=1) : ∃ s ps, TwoPairs s N ps := by
  obtain ⟨s,ps,h,_⟩ := d.witness odd
  exact ⟨s,ps,h⟩
end Data

theorem stripPairs (N : Nat) (lo : 11≤N) (cop : Nat.gcd N 6=1) :
    ∃ s ps, TwoPairs s N ps := by
  have ex (k : Nat) (d : k ∣ 6) (ne : k≠1) : N%k ≠ 0 := by
    intro z
    have g := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr z) d
    rw [cop,Nat.dvd_one] at g
    contradiction
  have odd := ex 2 (by decide) (by decide)
  have rem := ex 3 (by decide) (by decide)
  let d := Data.init (N:=N) (m:=N/3) (r:=N%3) (by omega) (by omega) lo
  exact d.pairs (by omega)
#print axioms stripPairs
end Exact
