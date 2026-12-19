import Plus.Monic
open Poly
namespace Zig
set_option maxHeartbeats 1000000
variable {q : Nat} {a b : Int}
theorem remove (h : IsPrime q) (n : ¬(q:Int)∣a) (m : (q:Int)∣a*b) :
    (q:Int)∣b := by
  have f : ¬q∣a.natAbs := by intro e;apply n;exact Int.natAbs_dvd_natAbs.mp e
  have g := Int.natAbs_dvd_natAbs.mpr m
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at g
  exact Int.natAbs_dvd_natAbs.mp ((Junction.cop h f).dvd_of_dvd_mul_left g)

theorem noSq (h : IsPrime q) (n : ¬(q:Int)∣a) : ¬(q:Int)∣a^2 := by
  rw [show a^2=a*a by grind];exact fun d => n (remove h n d)

theorem cancelSq (h : IsPrime q) (n : ¬(q:Int)∣a) {i j : Nat} (s : i<q) (t : j<q)
    (d : (q:Int) ∣ (i-j)*(a^2)) : i=j := by
  rw [Int.mul_comm] at d
  have e := remove h (noSq h n) d
  by_cases u : (i:Int)-j=0
  · omega
  have r := Int.natAbs_dvd_natAbs.mpr e
  have := Nat.le_of_dvd (by omega : 0<((i:Int)-j).natAbs) r
  omega

theorem pigeon {f : Nat → Nat} (s : ∀ i, i<q → f i<q)
    (u : ∀ i j, i<q → j<q → f i=f j → i=j)
    {r : Nat} (l : r<q) (e : ∀ i, i<q → f i≠r) : False := by
  have inj (xs : List Nat) (nd : xs.Nodup) (b : ∀ i∈xs,i<q) : (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.nodup_cons] at nd
      simp only [List.map_cons,List.nodup_cons,List.mem_map]
      simp only [List.forall_mem_cons] at b
      refine ⟨?_,ih nd.2 b.2⟩
      rintro ⟨i,w,h⟩
      exact nd.1 (u i x (b.2 _ w) b.1 h ▸ w)
  have len (xs ys : List Nat) (d : xs.Nodup) (k : ∀ i∈xs, i∈ys) : xs.length≤ys.length := by
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨v,w,rfl⟩ := List.append_of_mem (k x List.mem_cons_self)
      have z := List.nodup_cons.mp d
      have cut : ∀ a∈xs, a∈v++w := by
        intro a ha
        have g := k a (List.mem_cons_of_mem _ ha)
        have ne : a≠x := by intro eq;subst a;exact z.1 ha
        simpa [ne] using g
      have := ih _ z.2 cut
      simp only [List.length_cons,List.length_append] at *
      omega
  have nd : (r::(List.range q).map f).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_,inj _ List.nodup_range (by simp)⟩
    simp only [List.mem_map,List.mem_range]
    rintro ⟨i,a,g⟩;exact e i a g
  have z := len _ (List.range q) nd (by
    intro i t
    simp only [List.mem_cons,List.mem_map,List.mem_range] at *
    rcases t with rfl|⟨j,a,rfl⟩
    · exact l
    exact s _ a)
  simp at z;omega
end Zig
