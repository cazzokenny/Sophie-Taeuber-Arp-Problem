import Plus.NarSide
open Poly
namespace Narrow
set_option maxHeartbeats 2100000
variable {r : Row} {N s : Int} {ts : List Cell}

theorem scaleOf (h : r∈rows) (z : Refines r N ts) :
    ∃ s : Int, 0<s ∧ N=4*prime*r.k*s ∧ (ts.Nodup → (prime:Int)<2*r.k^2*s) := by
  obtain ⟨g,w,b,A,v,j⟩ := z
  obtain ⟨u,l,d⟩ := (primitive h).mp g
  obtain ⟨rfl,rfl,rfl⟩ := (atSide h d).mp v
  have q := datum h l
  obtain ⟨⟨c,t⟩,x⟩ := frameBound q j
  have k := q.kpos
  have b : 0<c := Int.lt_of_mul_lt_mul_left (a:=r.k) (by grind) (by omega)
  refine ⟨c,b,by grind,fun m => ?_⟩
  have y := x m
  rw [t] at y;grind

theorem stripsAt (h : r∈rows) (l : 0<s) (e : N=4*prime*r.k*s) :
    ∃ ts, Builds r N ts ∧ (ts.length:Int)=r.k := by
  have a := (checkedRow h).1
  have v := Int.mul_pos (show 0<r.k by omega) l
  have y : N=4*prime*(r.k*s) := by grind
  obtain ⟨ts,b,g⟩ := (datum h v).construct (s:=s) rfl
  exact ⟨ts,⟨(primitive h).mpr ⟨_,v,y⟩,_,_,_,(atSide h y).mpr ⟨rfl,rfl,rfl⟩,b⟩,g⟩

/-- Study 11 B on each of the eight inputs. This result does not
    assume or assert that the list exhausts all compatible cycles. -/
theorem eightScales (h : r∈rows) :
    ((∃ts, Refines r N ts) ↔ ∃ s : Int, 0<s ∧ N=4*prime*r.k*s) ∧
    ((∃ts, Refines r N ts) → 122266682512971371872≤N) := by
  have v : (∃ts, Refines r N ts) → ∃ s : Int, 0<s ∧ N=4*prime*r.k*s := by
    rintro ⟨ts,z⟩
    obtain ⟨s,l,u,_⟩ := scaleOf h z
    exact ⟨s,l,u⟩
  refine ⟨⟨v,?_⟩,?_⟩
  · rintro ⟨s,l,u⟩
    obtain ⟨ts,g,_⟩ := stripsAt h l u
    exact ⟨ts,g.realizes⟩
  intro z
  obtain ⟨s,l,y⟩ := v z
  have b := (checkedRow h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have q := Int.mul_le_mul_of_nonneg_left (show 1≤s by omega) (show 0≤4*prime*r.k by omega)
  rw [y];omega

/-- Study 11 C. Equality of the recorded axes already forces a congruent
    pair. Thus even this weaker distinctness test gives the numerical bound. -/
theorem theoremC (h : r∈rows) (z : Refines r N ts) (u : ts.Nodup) :
    17057310915913135760424≤r.lower ∧ r.lower≤N ∧
    ∃s : Int, r.skip<s ∧ N=4*prime*r.k*s := by
  obtain ⟨s,l,y,q⟩ := scaleOf h z
  have g := q u
  have b := (checkedRow h).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨a,_,e,f,t⟩ := b
  have v := (checkedRow h).1
  have j := Int.mul_pos (show 0<r.k by omega) (show 0<r.k by omega)
  have o : r.skip<s := Int.lt_of_mul_lt_mul_left (a:=2*r.k^2) (by omega) (by grind)
  have w := Int.mul_le_mul_of_nonneg_left (show r.skip+1≤s by omega)
    (show 0≤4*prime*r.k by omega)
  exact ⟨f,by rw [e,y];exact w,s,o,y⟩
end Narrow
