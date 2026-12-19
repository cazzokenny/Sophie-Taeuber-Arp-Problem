import MinimumCheck
import Archive
open Linear78 Search74 System75 Rebuild77 Chart99
namespace Pack104
open Sparse97 hiding scale times
set_option maxHeartbeats 3200000
variable {s : Int} {r k : Nat} {P : Positions} {d : MapData} {L : List Form}
variable {B : DB}

/-- A database may use several proof formats. A matched entry only
has to exclude rational roots under its own strict test. -/
def Safe (B : DB) := ∀i e,B i=some e → Excludes e

theorem safer (g : Checked B) : Safe B := fun i e h => legacy (g i e h)

theorem excludeLeaf (cfg : Context s r k P d) (h : HoldsAll s (free s P d) L)
    {B : DB} (b : Safe B) {a : Leaf} (u : link B (P.map Prod.fst) k d L a=true) :
    False := by
  unfold link at u
  cases e : B a.key with
  | none => rw [e] at u;contradiction
  | some y =>
    rw [e] at u
    change fits _ _ _ _ _ _=true at u
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at u
    obtain ⟨⟨⟨p,t⟩,v⟩,z⟩ := u
    let x := point s (free s P d) y.ids
    have m : zeroAt x y.P := by
      rw [←v]
      intro f g
      obtain ⟨q,l,rfl⟩ := List.mem_map.mp g
      exact vanishes cfg p h (t q l)
    apply b _ y e x _ m
    intro g
    rw [g] at z
    cases l : (strict d (P.map Prod.fst))[a.pos]? with
    | none => rw [l] at z;contradiction
    | some f =>
      rw [l] at z
      have w : encode y.ids f=y.proof.H := of_decide_eq_true z
      rw [←w]
      exact positiveValue cfg.positive p (strictValid cfg _ (List.mem_of_getElem? l))

theorem excludeTree (cfg : Context s r k P d) (b : Safe B) (q : Tree) {L : List Form}
    (h : HoldsAll s (free s P d) L)
    (u : walk B (P.map Prod.fst) r k d q L=true) : False := by
  induction q generalizing L with
  | leaf a => exact excludeLeaf cfg h b u
  | cut w => exact eliminates cfg u
  | forced j p next ih =>
    rw [walk,Bool.and_eq_true] at u
    have e := sign cfg u.1
    exact ih (List.forall_mem_cons.mpr ⟨Int.le_of_lt e,h⟩) u.2
  | split j lo hi ih il =>
    rw [walk,Bool.and_eq_true] at u
    by_cases e : 0≤eval s (free s P d) (project d j)
    · exact il (List.forall_mem_cons.mpr ⟨e,h⟩) u.2
    apply ih _ u.1
    exact List.forall_mem_cons.mpr ⟨by rw [valTimes];omega,h⟩

theorem excludeTrace (z : 0<s) (b : Safe B) {X : Table} {q : Tree}
    (u : accepts B X r k d q=true) : ¬ Possible s r k X := by
  rintro ⟨P,rfl,_,a,g⟩
  obtain ⟨t,p⟩ := Bool.and_eq_true _ _ |>.mp a
  obtain ⟨v,f⟩ := Bool.and_eq_true _ _ |>.mp u
  have cfg : Context s r k P d := ⟨z,⟨t,g⟩,v,p⟩
  exact excludeTree cfg b q (seeds cfg) f

#print axioms excludeTrace
end Pack104
