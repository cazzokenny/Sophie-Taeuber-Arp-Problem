import Plus.Counts
namespace Poly.Edge
theorem primeSquare {n a : Nat} (hn : IsPrime n) (h : n ∣ a*a) : n ∣ a := by
  obtain ⟨u,v,hu,hv,hp⟩ := Nat.dvd_mul.mp h
  have ne := hn.1
  have hd : u ∣ n := ⟨v,hp.symm⟩
  have lo := Nat.pos_of_dvd_of_pos hd (by omega : 0<n)
  have hi := Nat.le_of_dvd (show 0<n by omega) hd
  by_cases uc : u=1
  · rw [uc,Nat.one_mul] at hp
    rwa [← hp]
  by_cases eq : u=n
  · rwa [← eq]
  exact False.elim (hn.2 u (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mp hd))

theorem irrational {n : Nat} (hn : IsPrime n) (a b : Nat) (ha : 0<a) : a*a ≠ n*(b*b) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    intro eq
    have hn' := hn.1
    have pos : 0<n := by omega
    obtain ⟨c,hc⟩ := primeSquare hn (show n ∣ a*a from ⟨_,eq⟩)
    have e : n*(c*c) = b*b := by
      apply Nat.eq_of_mul_eq_mul_left pos
      rw [←eq,hc];grind
    obtain ⟨d,hd⟩ := primeSquare hn (show n ∣ b*b from ⟨_,e.symm⟩)
    have pc : 0<c := by
      by_cases hh : c=0
      · rw [hh,Nat.mul_zero] at hc;omega
      omega
    have lt : c<a := by
      rw [hc]
      simpa using Nat.mul_lt_mul_of_pos_right hn' pc
    apply ih c lt d pc
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [e,hd];grind

theorem noSquareGrid {n : Nat} (hn : IsPrime n) (s a : Int) (hs : 0<s) :
    s*s ≠ (n:Int)*(a*a) := by
  intro eq
  have k := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul] at k
  exact irrational hn s.natAbs a.natAbs (by omega) k

theorem countUnique {S p u v i j : Int}
    (a : p*(2*S-u)=i*(3*S)) (b : p*(2*S-v)=j*(3*S))
    (h1 : 0 < p*u) (h2 : p*u < 3*S) (h3 : 0 < p*v) (h4 : p*v < 3*S)
    (pos : 0<p) : u=v := by
  have e : i=j := by
    by_cases hl : i<j
    · have h := Int.mul_le_mul_of_nonneg_right (show i+1≤j by omega) (show 0≤3*S by omega)
      grind
    by_cases hg : j<i
    · have h := Int.mul_le_mul_of_nonneg_right (show j+1≤i by omega) (show 0≤3*S by omega)
      grind
    omega
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pos) (by grind : p*u=p*v)

theorem singleForbidden {s : Int} {n : Nat} (hs : 0<s) (hn : IsPrime n)
    (p : Box) (hp : p.ok) (ha : (n:Int)*p.area=6*s^2)
    (h : ¬para p) (z : lengthDiff p=0)
    (cnt : ∀ i, ∃ k : Int, (n:Int)*(2*s^2-M i p)=k*(3*s^2)) : False := by
  let a := p.d-p.e+p.a
  let b := p.b-p.e+p.c
  let c := p.e-p.a-p.c
  have cond : p.e-p.a-p.c = p.b+p.d-p.f := by
    unfold lengthDiff J at z; simp only [Int.one_mul] at z;omega
  have pos : 0<a ∧ 0<b ∧ 0<c := by
    simp only [para,X,Y,Z,Box.ok] at h hp
    dsimp only [a,b,c];omega
  have ff : p.f=p.b+p.d-(p.e-p.a-p.c) := by omega
  have e : (n:Int)*(a*b+b*c+c*a)=3*s^2 := by
    unfold Box.area at ha;rw [ff] at ha
    dsimp only [a,b,c];grind
  have x : M 0 p=a*(b+c) := by
    simp [M,J,axes,a,b,c,ff];grind
  have y : M 1 p=b*(a+c) := by
    simp [M,J,axes,mirror,a,b,c,ff];grind
  have l : M 2 p=c*(a+b) := by
    simp [M,J,axes,swapZ,a,b,c,ff];grind
  have pn : (0:Int)<n := by have := hn.1;omega
  have ab := Int.mul_pos pn (Int.mul_pos pos.1 pos.2.1)
  have bc := Int.mul_pos pn (Int.mul_pos pos.2.1 pos.2.2)
  have ca := Int.mul_pos pn (Int.mul_pos pos.2.2 pos.1)
  obtain ⟨_,h0⟩ := cnt 0
  obtain ⟨_,h1⟩ := cnt 1
  obtain ⟨_,h2⟩ := cnt 2
  rw [x] at h0
  rw [y] at h1
  rw [l] at h2
  have u : 0<(n:Int)*(a*(b+c)) := by grind
  have v : 0<(n:Int)*(b*(a+c)) := by grind
  have w : 0<(n:Int)*(c*(a+b)) := by grind
  have u' : (n:Int)*(a*(b+c))<3*s^2 := by grind
  have v' : (n:Int)*(b*(a+c))<3*s^2 := by grind
  have w' : (n:Int)*(c*(a+b))<3*s^2 := by grind
  have xy := countUnique h0 h1 u u' v v' pn
  have xz := countUnique h0 h2 u u' w w' pn
  have eq1 := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pos.2.2) (by grind : c*a=c*b)
  have eq2 := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pos.2.1) (by grind : b*a=b*c)
  exact noSquareGrid hn s a hs (by grind)

theorem twoExceptions {n : Nat} {s ps} (hn : IsPrime n) (large : 3<n)
    (h : EqualGrid s n ps) : 2 ≤ (exceptions ps).length := by
  have counts := threeCounts h
  cases he : exceptions ps with
  | nil =>
    have eq := (counts 0).2
    rw [he,agg,Int.sub_zero] at eq
    have zz := Int.mul_pos h.side h.side
    have ar := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt zz)
      (by grind : s*s*(2*(n:Int)) = s*s*(3*touching 0 ps))
    have dvd : n%3=0 := by omega
    exact False.elim (hn.2 3 (by omega) large dvd)
  | cons p l =>
    cases l with
    | cons => simp
    | nil =>
      have pp : p ∈ exceptions ps := by rw [he];simp
      simp only [exceptions,List.mem_filter,decide_eq_true_eq] at pp
      have z := (counts 0).1
      rw [he,agg,agg,Int.add_zero] at z
      exact False.elim (singleForbidden h.side hn p (h.ok p pp.1) (h.areas p pp.1) pp.2 z
        (fun i => ⟨touching i ps,by
          have a := (counts i).2
          rw [he,agg,agg,Int.add_zero] at a
          exact a⟩))
#print axioms twoExceptions
end Poly.Edge
