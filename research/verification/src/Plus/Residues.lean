import Plus.Tests
namespace Contact
set_option maxHeartbeats 1600000
variable {n m : Nat} {xs : List Dart}
theorem cornerZero (h : C n xs) :
    total xs (fun e => correction (corner n e.dir e.b))=
    total xs (fun e => correction (corner n e.dir e.a)) := by
  have t := byLabels xs (fun e => corner n e.dir e.b) (fun e => corner n e.dir e.a)
    (fun _ => 1) (fun _ => 1) h correction
  simp only [Rat.mul_one] at t
  exact t

theorem pointSum {α : Type} (ys : List α) (p : α → Point) (f : Point → Rat) :
    total ys (fun x => f (p x))=total (ys.map p) f := by simp [total,Function.comp_def]

theorem endpointSum (z : (xs.map Dart.a).Perm (xs.map Dart.b)) (n : Nat) :
    total xs (fun e => localF n e.b .X)=total xs (fun e => localF n e.a .X) := by
  have e := perm z (fun p => localF n p .X)
  simp [total,Function.comp_def] at e ⊢
  exact e.symm

theorem aggregate (xs : List Dart) (n : Nat) (h : ∀ e∈xs, straight e) :
    total xs (fun e => residual n e.b e.dir-residual n e.a e.dir)=
      total xs (fun e => det e.a e.b) - 2*total xs (fun e => (label n e).2*inc e)
      -total xs (fun e => localF n e.b .X)+total xs (fun e => localF n e.a .X)
      -total xs (fun e => correction (corner n e.dir e.b))+
        total xs (fun e => correction (corner n e.dir e.a)) := by
  induction xs with
  | nil => simp only [nil];grind
  | cons e es ih =>
    simp only [List.forall_mem_cons] at h
    simp only [cons,ih h.2]
    have v := orient n e h.1
    unfold residual;grind

/-- Study 31. All edges are oriented counterclockwise on their own
polygon, including both copies of shared edges if both tiles are selected.
Closure is written as equality of the two multisets of endpoints. -/
theorem residues (h : ∀ e∈xs, straight e) (z : (xs.map Dart.a).Perm (xs.map Dart.b))
    (a : (n:Rat)*total xs (fun e => det e.a e.b)=6*m) (u : B n xs) (v : C n xs) :
    n∣6*m ∧ (11≤n → 0<m → m<n → 1<n.gcd m) := by
  have q : O n (total xs (fun e => residual n e.b e.dir-residual n e.a e.dir)) :=
    O.totalList (fun e _ => (integralResidual _ _ _).sub (integralResidual _ _ _))
  rw [aggregate xs n h,supportZero u,cornerZero v,endpointSum z] at q
  have p : O n (total xs (fun e => det e.a e.b)) := q.change (by grind)
  have d : n∣6*m := by
    have f := O.divides (k:=n) (a:=6*m) p (by rw [Rat.natCast_mul,Rat.natCast_ofNat,a])
      (by simp : n^1∣n)
    simpa using f
  refine ⟨d,?_⟩
  intro b _ _
  have f := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left n m) (by omega : 0<n)
  by_cases y : n.gcd m=1
  · have g : n.Coprime m := y
    have := Nat.le_of_dvd (by decide : 0<6) (g.dvd_of_dvd_mul_right d);omega
  omega
#print axioms residues
end Contact
