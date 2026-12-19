import Plus.StepLawCharacter
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1100000
variable {q : Nat} {a b : Int}

def reps (q : Nat) : List Int := (List.range q).map fun n : Nat => (n:Int)
def total (L : List Int) (f : Int → Int) := (L.map f).sum
def sigma (q : Nat) (f : Int → Int) := total (reps q) f

theorem repsMem : a∈reps q ↔ 0≤a ∧ a<q := by
  rw [reps,List.mem_map]
  constructor
  · rintro ⟨u,w,rfl⟩
    have := List.mem_range.mp w
    omega
  intro h;exact ⟨a.toNat,List.mem_range.mpr (by omega),by omega⟩

theorem repsLength (q : Nat) : (reps q).length=q := by simp [reps]

theorem uniqueReps (q : Nat) : (reps q).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (by intro a b u w;exact u (Int.ofNat_inj.mp w)) List.nodup_range

theorem repsEq (u : a∈reps q) (v : b∈reps q) (d : (q:Int)∣a-b) : a=b := by
  have := repsMem.mp u
  have := repsMem.mp v
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
  omega

theorem middle (l r : List Int) (x : Int) (f : Int → Int) :
    total (l++x::r) f=f x+total (l++r) f := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢;omega

theorem totalEq (f : Int → Int) (l r : List Int) (k : l.Nodup)
    (v : l.length=r.length) (u : ∀ x∈l,x∈r) : total l f=total r f := by
  induction l generalizing r with
  | nil =>
    have : r=[] := List.eq_nil_of_length_eq_zero v.symm
    rw [this]
  | cons x l ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (u _ List.mem_cons_self)
    obtain ⟨z,t⟩ := List.nodup_cons.mp k
    have p (y : Int) (e : y∈l) : y∈a++b := by
      have h := u y (List.mem_cons_of_mem _ e)
      have m : y≠x := fun s => z (s ▸ e)
      simpa [m] using h
    rw [middle,←ih _ t (by simp at v ⊢;omega) p]
    simp [total]

theorem rearrange (q : Nat) (g f : Int → Int) (v : ∀ x∈reps q,g x∈reps q)
    (k : ∀ x∈reps q,∀ y∈reps q,g x=g y → x=y) :
    sigma q (fun x => f (g x))=sigma q f := by
  have u : ((reps q).map g).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun hx hy ne e => ne (k _ hx _ hy e)) (uniqueReps q))
  have w := totalEq f _ (reps q) u (List.length_map g) (by
    intro x p
    obtain ⟨a,t,rfl⟩ := List.mem_map.mp p
    exact v a t)
  simpa only [sigma,total,List.map_map,Function.comp_def] using w

theorem linear (q : Nat) (f g : Int → Int) (c : Int) :
    sigma q (fun x => f x+c*g x)=sigma q f+c*sigma q g := by
  unfold sigma total
  induction reps q with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons];rw [ih];grind

theorem totals (q : Nat) (f g : Int → Int) (v : ∀ x, f x=g x) : sigma q f=sigma q g :=
  congrArg (sigma q) (funext v)

theorem nonnegative (q : Nat) (f : Int → Int) (v : ∀ x, 0≤f x) : 0≤sigma q f := by
  unfold sigma total
  induction reps q with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons];exact Int.add_nonneg (v _) ih
end Local05
