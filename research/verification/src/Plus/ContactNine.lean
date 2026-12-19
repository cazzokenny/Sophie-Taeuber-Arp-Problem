import Plus.ContactData0
import Plus.ContactData1
import Plus.ContactData2
import Plus.ContactData3
import Plus.ContactData4
import Plus.ContactData5
import Plus.ContactData6
open Poly
namespace ContactOrder
set_option maxHeartbeats 12000000
set_option maxRecDepth 12288

theorem certified42 : ∀ c∈candidates, certified c := by
  have e : candidates =
    ((candidates.drop 0).take 6) ++
    ((candidates.drop 6).take 6) ++
    ((candidates.drop 12).take 6) ++
    ((candidates.drop 18).take 6) ++
    ((candidates.drop 24).take 6) ++
    ((candidates.drop 30).take 6) ++
    ((candidates.drop 36).take 6) := by rfl
  rw [e]
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨rowsSound checked0,rowsSound checked1⟩,rowsSound checked2⟩,
    rowsSound checked3⟩,rowsSound checked4⟩,rowsSound checked5⟩,rowsSound checked6⟩

def hasOrder (rs xs : List Box) :=
  ∃ ps, SameLayout xs ps ∧ respects rs ps
def listed (xs : List Box) :=
  ∃ c∈candidates, hasOrder (cl c) xs

variable {s : Int} {xs : List Box} {c : Candidate}

theorem candidateScale (h : Dissection s 9 xs) (m : c∈candidates)
    (u : hasOrder (cl c) xs) :
    c.side=504 ∧ ∃ k : Int, 0<k ∧ s=504*k ∧ SameLayout xs ((cl c).map (stretch k)) := by
  obtain ⟨ps,g,q⟩ := u
  obtain ⟨w,t⟩ := certified42 c m
  obtain ⟨k,a,b,d⟩ := recover (placed h g) t q
  have v := table_bound c m (noCopies h g t q)
  rw [v] at b
  exact ⟨v,k,a,b,by rwa [←d]⟩

theorem classify (h : Dissection s 9 xs) (u : listed xs) :
    ∃ k : Int,0<k ∧ s=504*k ∧ ∃ t∈layouts, SameLayout xs (t.map (stretch k)) := by
  obtain ⟨r,m,v⟩ := u
  obtain ⟨_,k,a,b,e⟩ := candidateScale h m v
  obtain ⟨ps,g,q⟩ := v
  obtain ⟨w,z⟩ := certified42 r m
  obtain ⟨_,t,y,l⟩ := table_classification _ m (noCopies h g z q)
  exact ⟨k,a,b,t,y,Screen.composition e (layoutStretch l k)⟩

private def coversBack (t : List Box) :=
  (candidates.filter survivor).any fun r =>
    [0,3].any fun j => decide (sortedBoxes (t.map (fun p => oriented p j))=sortedBoxes (cl r))

theorem back : ∀ t∈layouts,∃ r∈candidates,SameLayout t (cl r) := by
  have h : layouts.all coversBack=true := by decide +kernel
  intro t m
  obtain ⟨r,v,w⟩ := List.any_eq_true.mp (List.all_eq_true.mp h t m)
  obtain ⟨j,b,u⟩ := List.any_eq_true.mp w
  have a (l : List Box) : (sortedBoxes l).Perm l := order_perm _ _ _
  exact ⟨r,(List.mem_filter.mp v).1,j,by simp at b;omega,
    (a _).symm.trans ((List.Perm.of_eq (of_decide_eq_true u)).trans (a _))⟩

theorem respectsScale (rs : List Box) (k : Int) : respects rs (rs.map (stretch k)) := by
  intro i _ j _ d v
  rw [atStretch,atStretch,levelStretch,levelStretch,←Int.add_mul,v.1,Int.zero_mul];omega

/-- The exact meaning of contact-order coverage at any side length. -/
theorem listedIff (h : Dissection s 9 xs) :
    listed xs ↔ ∃ k : Int,0<k ∧ s=504*k ∧ ∃ t∈layouts, SameLayout xs (t.map (stretch k)) := by
  refine ⟨classify h,?_⟩
  rintro ⟨k,_,_,t,m,g⟩
  obtain ⟨r,a,v⟩ := back t m
  exact ⟨r,a,_,Screen.composition g (layoutStretch v k),respectsScale _ k⟩

/-- At or below the target side, the only outstanding implication is
coverage by the comparison patterns. -/
theorem atMost504 (h : Dissection s 9 xs) (b : s≤504) :
    listed xs ↔ s=504 ∧ ∃ t∈layouts,SameLayout xs t := by
  rw [listedIff h]
  have one : stretch 1=id := by funext p;simp [stretch]
  constructor
  · rintro ⟨k,a,v,t,m,l⟩
    have k1 : k=1 := by omega
    rw [k1,one,List.map_id] at l
    exact ⟨by omega,t,m,l⟩
  rintro ⟨f,t,m,l⟩
  exact ⟨1,by decide,by omega,t,m,by rwa [one,List.map_id]⟩

end ContactOrder
