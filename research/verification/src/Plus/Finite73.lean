import Plus.Whole
import Plus.Separation
open Poly Poly.Lengths Peel
namespace Exact
open Data
set_option maxHeartbeats 2000000
theorem countPeel (N r stop k : Nat) (q : Fr) : (peel N r stop k q).1.length=k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => rw [peel];simp only [List.length_cons,ih]

theorem countWing {m N r : Nat} (a : N=3*m+r) (b : r≤2) (h : 24≤m) (f : Bool) :
    (arm N m f).length=m := by
  have u : widths.length=24 := rfl
  have v : heights.length=24 := rfl
  unfold arm
  simp only [List.length_append,List.length_map,countPeel]
  split
  · next j =>
    simp at j
    have e := j.1
    rw [List.length_append,u,v];omega
  · split <;> omega

theorem countAll {m N r : Nat} (a : N=3*m+r) (b : r≤2) (h : 24≤m) :
    (gold N m r++arm N m true++arm N m false).length+2=N := by
  simp only [gold,List.length_append,countPeel,countWing a b h];omega

theorem finalKeys {A c S t u v : Rat} (p : 0<c) (hu : u<S) (hv : v<S)
    {e a b : List Rat} (h : ((e++a++b).map (bar A)).Nodup) :
    ((e.map (bar A) ++ [shape u v c] ++ [shape S t c]) ++
        (a.map (bar A) ++ b.map (bar A))).Nodup := by
  let ts := [shape u v c,shape S t c]
  have good : ts.Nodup := by
    have diff : shape u v c ≠ shape S t c := by
      intro j;have := (shape_eq j).2;grind
    simp [ts,diff]
  have sep : apart ((e++a++b).map (bar A)) ts := by
    intro x hx k
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simp [ts] at k
    rcases k with z|z <;> have := (shape_eq z).1 <;> grind
  apply (glue h good sep).perm
  simp only [List.map_append,List.append_assoc]
  exact List.Perm.append_left _ (by rw [←List.append_assoc];exact List.perm_append_comm)

theorem Data.realize {N m r : Nat} (d : Data N m r) (h : 24≤m)
    (distinct : ((gold N m r++arm N m true++arm N m false).map (short N)).Pairwise Unequal) :
    Attainable N := by
  obtain ⟨s,hs,u,v,a,b,e,me,ma,mb,hu,hv,ps,c,o,z⟩ := d.network h
  have names := (me.join ma).join mb
  have keys := finalKeys d.pc (t:=d.t) hu hv (e:=e) (a:=a) (b:=b)
    (names.bars d.area d.pn d.pa distinct)
  have cnt := countAll d.cnt (by have := d.rem;omega) h
  rw [←names.length] at cnt
  have l := congrArg List.length z
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_map] at cnt l
  refine ⟨s,ps,hs,by have := d.big;omega,by omega,fun i hi => (o i hi).1,c,?_,?_⟩
  · intro i hi
    rw [count_area i (o i hi).1]
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,(o i hi).2]
    have g := congrArg (fun x : Rat => x*(s:Rat)^2) d.area
    dsimp only at g;grind
  · rw [←z,List.nodup_iff_pairwise_ne,List.pairwise_map] at keys
    exact keys.imp (fun u h => u (conKey h s))

theorem fromLengths (m : Nat) (h : 24≤m)
    (separate : ((lengths m).map (short (3*m+1+m%2))).Pairwise Unequal) :
    Attainable (3*m+1+m%2) := by
  let N := 3*m+1+m%2
  let r := 1+m%2
  have k : N=3*m+r := by unfold N r;omega
  let d := Data.init k (by unfold r;omega) (by unfold N;omega)
  apply d.realize h
  unfold lengths at separate
  simp only [Nat.add_assoc] at separate
  unfold N r gold
  simp only [Nat.add_assoc]
  exact separate

theorem finiteCoprime (N : Nat) (lo : 73≤N) (hi : N<781)
    (odd : N%2=1) (rem : N%3≠0) : Attainable N := by
  obtain ⟨m,h,rfl⟩ := splitCount N lo odd rem
  exact fromLengths m h (distinct m h (by omega))

theorem coprime (N : Nat) (lo : 73≤N) (hi : N<781) (cop : Nat.gcd N 6=1) : Attainable N := by
  have ex (k : Nat) (d : k ∣ 6) (ne : k≠1) : N%k ≠ 0 := by
    intro z
    have g := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr z) d
    rw [cop,Nat.dvd_one] at g
    contradiction
  exact finiteCoprime N lo hi (by have := ex 2 (by decide) (by decide);omega)
    (ex 3 (by decide) (by decide))

theorem primes (N : Nat) (lo : 73≤N) (hi : N<781) (p : IsPrime N) : Attainable N :=
  finiteCoprime N lo hi (by have := p.2 2 (by omega) (by omega);omega)
    (p.2 3 (by omega) (by omega))
#print axioms fromLengths
#print axioms coprime
#print axioms primes
end Exact
