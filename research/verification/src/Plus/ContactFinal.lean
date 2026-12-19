import Plus.ContactTrace0
import Plus.ContactTrace1
import Plus.ContactTrace2
import Plus.ContactTrace3
import Plus.ContactTrace4
import Plus.ContactTrace5
import Plus.ContactTrace6
import Plus.GridDen
open Poly HalfNet
namespace ContactOrder
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

def records : List Word := words0 ++ words1 ++ words2 ++ words3 ++ words4 ++ words5 ++ words6
theorem count : records.length=42 := by decide +kernel

theorem allRecords {w : Word} (m : w∈records) : ∃ c∈candidates,coversWord w (cl c)=true := by
  simp only [records,List.mem_append] at m
  rcases m with (((((m|m)|m)|m)|m)|m)|m
  · obtain ⟨c,u,h⟩ := traceSound traced0 m
    exact ⟨c,List.mem_of_mem_drop (List.mem_of_mem_take u),h⟩
  · obtain ⟨c,u,h⟩ := traceSound traced1 m
    exact ⟨c,List.mem_of_mem_drop (List.mem_of_mem_take u),h⟩
  · obtain ⟨c,u,h⟩ := traceSound traced2 m
    exact ⟨c,List.mem_of_mem_drop (List.mem_of_mem_take u),h⟩
  · obtain ⟨c,u,h⟩ := traceSound traced3 m
    exact ⟨c,List.mem_of_mem_drop (List.mem_of_mem_take u),h⟩
  · obtain ⟨c,u,h⟩ := traceSound traced4 m
    exact ⟨c,List.mem_of_mem_drop (List.mem_of_mem_take u),h⟩
  · obtain ⟨c,u,h⟩ := traceSound traced5 m
    exact ⟨c,List.mem_of_mem_drop (List.mem_of_mem_take u),h⟩
  · obtain ⟨c,u,h⟩ := traceSound traced6 m
    exact ⟨c,List.mem_of_mem_drop (List.mem_of_mem_take u),h⟩

def retained (xs : List Box) :=
  ∃ w∈records,∃ ps,SameLayout xs ps ∧ realizes w ps

theorem retainedOrder {xs : List Box} (u : retained xs) : listed xs := by
  obtain ⟨w,m,ps,l,v⟩ := u
  obtain ⟨c,z,t⟩ := allRecords m
  exact ⟨c,z,ps,l,wordSound t v⟩

/-- No bound on s, no free coordinate values and no assuming that
a dissection is a homothetic copy of a candidate. -/
theorem terminal {s : Int} {xs : List Box} (h : Dissection s 9 xs) (u : retained xs) :
    ∃ k : Int, 0<k ∧ s=504*k ∧ ∃ t∈layouts, SameLayout xs (t.map (stretch k)) :=
  classify h (retainedOrder u)

theorem terminal504 {s : Int} {xs : List Box} (h : Dissection s 9 xs)
    (b : s≤504) (u : retained xs) :
    s=504 ∧ ∃ t∈layouts,SameLayout xs t := (atMost504 h b).mp (retainedOrder u)

/-- A precise outstanding coverage requirement. -/
def Coverage := ∀ (s : Nat) (xs : List Box), Dissection s 9 xs → 3∣s → s≤504 →
    ¬containsY s xs → ¬containsChord s xs → retained xs

theorem fromCoverage (complete : Coverage) {s : Nat} {xs : List Box} (h : Dissection s 9 xs) :
    504≤s ∧ (s=504 → ∃ t∈layouts,SameLayout xs t) := by
  by_cases b : s≤504
  · obtain ⟨u,v⟩ := separator h (by decide) (by decide)
    obtain ⟨e,f⟩ := terminal504 h (by omega) (complete s xs h (Screen.side h) b u v)
    exact ⟨by omega,fun _ => f⟩
  exact ⟨by omega,fun e => False.elim (by omega)⟩

/-- In the other direction every recorded dart comes from a true contact
in the corresponding reference drawing. Check the index bounds too. -/
def faithful (w : Word) (rs : List Box) :=
  (w.flatMap darts).all fun a => decide
    (a.1<rs.length ∧ a.2.1<rs.length ∧ contact (atBox rs a.1) (atBox rs a.2.1) a.2.2)

def joined := records.zip candidates
def live := (joined.filter (fun a => survivor a.2)).map Prod.fst
def agrees (a : Word × Candidate) :=
  coversWord a.1 (cl a.2) && faithful a.1 (cl a.2)

set_option maxHeartbeats 200000000 in
theorem exactPairs : joined.all agrees=true := by decide +kernel

theorem aligned : joined.map Prod.fst=records ∧ joined.map Prod.snd=candidates := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 40000000 in
theorem liveCount : records.Nodup ∧ live.length=12 ∧ live.Nodup := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem comparisons {w : Word} {c : Candidate} (m : (w,c)∈joined) (ps : List Box) :
    realizes w ps ↔ respects (cl c) ps := by
  have q := List.all_eq_true.mp exactPairs (w,c) m
  rw [agrees,Bool.and_eq_true] at q
  obtain ⟨v,b⟩ := q
  refine ⟨wordSound v,?_⟩
  intro r i a
  obtain ⟨h,k,t⟩ := of_decide_eq_true (List.all_eq_true.mp b i a)
  exact r _ h _ k _ t

theorem retainedIff (xs : List Box) : retained xs ↔ listed xs := by
  refine ⟨retainedOrder,?_⟩
  rintro ⟨c,m,ps,g,u⟩
  rw [←aligned.2] at m
  obtain ⟨⟨w,q⟩,a,e⟩ := List.mem_map.mp m
  change q=c at e;subst q
  exact ⟨w,aligned.1 ▸ (List.mem_map_of_mem (f:=Prod.fst) a),ps,g,(comparisons a ps).mpr u⟩

/-- Among the recorded orders exactly twelve remain after discarding
orders which force a repeated shape. -/
theorem reduceOrders {s : Int} {xs : List Box} (h : Dissection s 9 xs) :
    retained xs ↔ ∃ w∈live, ∃ ps, SameLayout xs ps ∧ realizes w ps := by
  constructor
  · rintro ⟨w,m,ps,g,u⟩
    rw [←aligned.1] at m
    obtain ⟨⟨z,c⟩,a,e⟩ := List.mem_map.mp m
    change z=w at e;subst z
    have b : c∈candidates := by rw [←aligned.2];exact List.mem_map_of_mem (f:=Prod.snd) a
    obtain ⟨t,v⟩ := certified42 c b
    have n := noCopies h g v ((comparisons a ps).mp u)
    have k : witness (cl c) c.i c.j c.turn ≠ true := fun he => witness_sound he n
    have l : survivor c=true := by simp [survivor,k]
    exact ⟨w,List.mem_map.mpr ⟨(w,c),List.mem_filter.mpr ⟨a,l⟩,rfl⟩,ps,g,u⟩
  rintro ⟨w,m,v⟩
  obtain ⟨a,b,rfl⟩ := List.mem_map.mp m
  refine ⟨a.1,?_,v⟩
  rw [←aligned.1];exact List.mem_map_of_mem (List.mem_filter.mp b).1

theorem terminalIff {s : Int} {xs : List Box} (h : Dissection s 9 xs) :
    retained xs ↔ ∃ k : Int, 0<k ∧ s=504*k ∧ ∃ t∈layouts, SameLayout xs (t.map (stretch k)) :=
  (retainedIff xs).trans (listedIff h)

/-- Coverage is necessary as well as sufficient for the missing universal
lower bound and classification. The existence half is Poly.layouts504. -/
theorem coverageIff : Coverage ↔ ∀ (s : Nat) (xs : List Box), Dissection s 9 xs →
    504≤s ∧ (s=504 → ∃ t∈layouts,SameLayout xs t) := by
  refine ⟨fun f _ _ h => fromCoverage f h,?_⟩
  intro H s xs h _ b _ _
  obtain ⟨v,t⟩ := H _ _ h
  exact (retainedIff xs).mpr ((atMost504 h (by omega)).mpr ⟨by omega,t (by omega)⟩)

end ContactOrder
