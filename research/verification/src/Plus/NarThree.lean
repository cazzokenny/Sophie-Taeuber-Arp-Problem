import Plus.NarProduct
open Poly
namespace Narrow
set_option maxHeartbeats 1800000
variable {p : Nat} {n L Z j i k X Y : Int}

theorem offDiagonal (hp : IsPrime p) (lp : 11≤p) (h : L*Z=2*n^2)
    (e : L=p+9*j) : ¬3∣L ∧ ¬3∣12*k+Z-L := by
  have q := (prime23 hp lp).2
  have a : ¬3∣L := by omega
  refine ⟨a,?_⟩
  intro d
  obtain ⟨v,b⟩ := d
  have g : L^2-2*n^2=3*(L*(4*k-v)) := by grind
  have := sq3 L;have := sq3 n;omega

theorem triple (a : ¬3∣L) (d : 9∣L*Y) : 9∣Y := by
  have t := (mul3 L Y (by omega)).resolve_left a
  obtain ⟨s,r⟩ := t
  rw [r] at d
  have g : 3∣L*s := by rw [show L*(3*s)=3*(L*s) by grind] at d;omega
  have := (mul3 L s g).resolve_left a
  omega

theorem mixed (hp : IsPrime p) (lp : 11≤p) (h : L*Z=2*n^2)
    (e : L=p+9*j) (f : (3*X-Y)*(12*p*k+2*n^2-X-Y)=72*i*p*n^2)
    (o : (X=p*L ∧ Y=2*n^2-p*Z) ∨ (Y=p*L ∧ X=2*n^2-p*Z)) : False := by
  obtain ⟨a,b⟩ := offDiagonal (k:=k) hp lp h e
  have c := (prime23 hp lp).2
  have y : ¬3∣(p:Int)*L := fun z => ((mul3 _ _ z).resolve_left c |> a)
  have v : (3*X-Y)*(12*k+Z-L)=72*i*n^2 :=
    Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by rcases o with o|o <;> grind)
  have g : 9∣3*X-Y := triple b (by rw [Int.mul_comm,v];exact ⟨8*i*n^2,by grind⟩)
  rcases o with ⟨o,r⟩|⟨o,r⟩
  · have t : 9∣Y := triple a ⟨2*j*n^2,by
      rw [r,show L*(2*n^2-p*Z)=2*L*n^2-p*(L*Z) by grind,h,e];grind⟩
    omega
  omega
end Narrow
