import Plus.StepLawRamification
import Plus.StepLawPole
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 2300000
variable {p : Nat} {a b c i j x y z : Int}

theorem pairTag (hp : IsPrime p) (lp : 11≤p) (u : a∈classes) (v : b∈classes)
    (l : ¬(p:Int)∣x) (r : ¬(p:Int)∣y) (k : (p:Int)∣a*x^2-b*y^2) :
    sign (p%24) a=sign (p%24) b := by
  have ok (d w : Int) (e : d∈classes) (m : ¬(p:Int)∣w) : ¬(p:Int)∣d*w^2 := by
    rw [show w^2=w*w by grind]
    exact unitMul hp (classUnit lp e) (unitMul hp m m)
  exact sameSign lp k (readSign hp lp (ok a x u l) u rfl) (readSign hp lp (ok b y v r) v rfl)

theorem liftPair (hp : IsPrime p) (lp : 11≤p) (u : a∈classes) (v : b∈classes)
    (h : sign (p%24) a=sign (p%24) b) : AllPowers p (b*p) (a*p) := by
  have w := classUnit lp u
  have z := classUnit lp v
  have e : ∃ x : Int, (p:Int)∣a-b*x^2 := by
    rw [scaleSq hp z,euler hp (unitLaws hp lp).1 (unitMul hp w z),Int.mul_pow]
    have l := multi (symbol hp lp u) (symbol hp lp v)
    rw [h] at l
    rcases absSign (p%24) b with s|s <;> rw [s] at l <;> exact l
  intro n
  obtain ⟨x,k⟩ := liftOdd hp (by omega) z w e n
  exact ⟨x,Zig.viaD (Int.dvd_mul_of_dvd_left (c:=(p:Int)) k) (by grind)⟩

theorem forceP (hp : IsPrime p) (lp : 11≤p) (k : Small i j) {t : Ticket} (h : t∈deck)
    (l : AtPole p (t.d p) (t.e p) (t.f p) i j ∨ Affine p (t.d p) (t.e p) (t.f p) i j) :
    testP (p%24) i j t=true := by
  have ⟨u,v,w,s⟩ := shape h
  unfold Small at k
  rcases l with ⟨a,b,c,g⟩|g
  · have r : t.slot=3 := by
      rcases (show t.slot=0 ∨ t.slot=1 ∨ t.slot=2 ∨ t.slot=3 by omega) with f|f|f|f
      · exact False.elim (classUnit lp v (by simpa [Ticket.e,attach,f] using b))
      · exact False.elim (classUnit lp u (by simpa [Ticket.d,attach,f] using a))
      · exact False.elim (classUnit lp u (by simpa [Ticket.d,attach,f] using a))
      exact f
    obtain ⟨r',x,y,z,⟨a',b',c'⟩,m,n⟩ := g 2
    simp only [Ticket.d,Ticket.e,Ticket.f,attach,r,or_true,if_true] at m n
    simp only [testP,r,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,
      show (3:Nat)≠2 by decide,if_false,Bool.and_eq_true,beq_iff_eq]
    exact ⟨pairTag hp lp u v a' b' (unscale lp m),pairTag hp lp u w a' c' (unscale lp n)⟩
  obtain ⟨X,x,y,z,m,n,o⟩ := g 1
  rw [Int.pow_one] at m n o
  rcases (show t.slot=0 ∨ t.slot=1 ∨ t.slot=2 ∨ t.slot=3 by omega) with r|r|r|r <;>
    simp [Ticket.d,Ticket.e,Ticket.f,attach,r,testP] at m n o ⊢
  · have e := vanishes (timesPrime p _) m
    exact ⟨(matchesClass hp lp (by unfold Tiny;omega) v).mp
      ⟨y,Zig.viaD (Int.dvd_sub n e) (by grind)⟩,
      (matchesClass hp lp (by unfold Tiny;omega) w).mp ⟨z,Zig.viaD (Int.dvd_sub o e) (by grind)⟩⟩
  · have e := vanishes (timesPrime p _) n
    exact ⟨(matchesClass hp lp (by unfold Tiny;omega) u).mp
      ⟨x,Zig.viaD (Int.dvd_sub m e) (by grind)⟩,
      (matchesClass hp lp (by unfold Tiny;omega) w).mp ⟨z,Zig.viaD (Int.dvd_sub o e) (by grind)⟩⟩
  · have e := vanishes (timesPrime p _) o
    exact ⟨(matchesClass hp lp (by unfold Tiny;omega) u).mp
      ⟨x,Zig.viaD (Int.dvd_sub m e) (by grind)⟩,
      (matchesClass hp lp (by unfold Tiny;omega) v).mp ⟨y,Zig.viaD (Int.dvd_sub n e) (by grind)⟩⟩
  have e := vanishes (timesPrime p _) m
  have f := vanishes (timesPrime p _) n
  exact False.elim (tinyUnit lp (a:=i) (by unfold Tiny;omega) (Zig.viaD (Int.dvd_sub f e) (by grind)))
end Local05
