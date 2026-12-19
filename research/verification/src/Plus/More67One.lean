import Plus.More67Shapes
import Plus.More67Row254744
import Plus.More67Row289779
import Plus.More67Row716677
import Plus.More67Row833152
import Plus.More67Row1198076
import Plus.More67Row1575863
import Plus.More67Row1657303
import Plus.More67Row1692338
namespace More67
open Narrow Patch15 Strip Count15 Lattice15
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {d : Row}

theorem impossible (h : d∈rows) : ¬Possible prime d.k := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ofComplete (by decide) row254744
  · exact ofComplete (by decide) row289779
  · exact ofComplete (by decide) row716677
  · exact ofComplete (by decide) row833152
  · exact ofComplete (by decide) row1198076
  · exact ofComplete (by decide) row1575863
  · exact ofComplete (by decide) row1657303
  · exact ofComplete (by decide) row1692338

/-- The one-count criterion with no remaining sieve assumption. -/
theorem one (h : d∈rows) :
    (∀N w r A ts,OnGrid d N → Inputs d N w r A → AtMostOne A w r d.k ts → ¬ts.Nodup) ∧
    (OnGrid d (Strip.scale d) ∧ ∃w r A, Inputs d (Strip.scale d) w r A ∧ OnePair A w r d.k) :=
  oneBound h (impossible h)

theorem upper (h : d∈rows) {N w r A : Int} {ts : List Key}
    (g : OnGrid d N) (p : Inputs d N w r A) (t : AtMostOne A w r d.k ts) :
    shapes ts≤d.k-1 := by
  have s := loss ((one h).1 _ _ _ _ _ g p t)
  rw [t.1] at s;exact s

/-- A sharp maximum in the counted trace model. The lower endpoint is also
realized by a lattice cover, including a recursive cutting tree. -/
theorem maximum (h : d∈rows) :
    (∀m, Attains d m → m≤d.k-1) ∧ Attains d (d.k-1) ∧
    (OnGrid d (Strip.scale d) ∧ ∃w r A ps ts, Inputs d (Strip.scale d) w r A ∧
      Arm14.Cut (Lattice15.trap 0 0 w r) ps ∧ Poly.Covers (Lattice15.trap 0 0 w r) ps ∧
      (∀p∈ps,Sound A p) ∧ Free A (.trap w r) ts ∧ (ps.map label).Perm ts ∧
      (ps.length:Int)=d.k ∧ shapes (ps.map label)=d.k-1) := by
  refine ⟨?_,witness h⟩
  rintro m ⟨N,w,r,A,ts,g,p,t,rfl⟩
  exact upper h g p t

theorem lastWeight :
    ∃d∈rows,d.k=1692338 ∧ (∀m,Attains d m → m≤1692337) ∧ Attains d 1692337 := by
  let r := rows[7]'(by decide)
  have h : r∈rows := List.getElem_mem _
  have e : r.k=1692338 := by decide +kernel
  obtain ⟨x,y,_⟩ := maximum h
  rw [e] at x y
  exact ⟨r,h,e,x,y⟩
end More67
