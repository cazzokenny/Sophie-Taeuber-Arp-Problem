import Plus.StepLawSlots
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1400000
variable {p : Nat} {a d e f i j : Int} {t : Ticket}

theorem saved (k : Parameters p i j) (t : Ticket) :
    oddAt 2 (t.d p) (t.e p) (t.f p)=oddAt 2 t.a t.b t.c ∧
    oddAt 3 (t.d p) (t.e p) (t.f p)=oddAt 3 t.a t.b t.c := by
  obtain ⟨x,y⟩ := unitLaws k.prime k.large
  exact ⟨preserveParity two (by omega) t,preserveParity three (by omega) t⟩

theorem parametrize (k : Parameters p i j) (s : Soluble p i j d e f) :
    ∃ t∈winners (p%24) i j,triple p t=(d,e,f) := by
  have ⟨u,v,w⟩ := supported k s
  obtain ⟨a,ha,x⟩ := normalize k.prime s.fd u
  obtain ⟨b,hb,y⟩ := normalize k.prime s.fe v
  obtain ⟨c,hc,z⟩ := normalize k.prime s.ff w
  let t : Ticket := ⟨a,b,c,locate p d e⟩
  have r := s.prod p k.prime
  simp [parity] at r
  have T : t.slot∈[0,1,2,3] ∧ t.d p=d ∧ t.e p=e ∧ t.f p=f := slotLaw x y z r
  obtain ⟨m,A,B,C⟩ := T
  have ⟨g,h⟩ := signs k.large t
  have ⟨j₁,j₂⟩ := saved k t
  rw [A,B] at g
  rw [C] at h
  rw [A,B,C] at j₁ j₂
  have ct : 0<c := h.mp s.last
  have l : t∈deck := (deckIff t).mpr ⟨ha,hb,by
    change c∈[1,2,3,6]
    simp [classes] at hc;simp;omega,m,g.mp s.signs,j₁.symm.trans (s.prod _ two),j₂.symm.trans (s.prod _ three)⟩
  refine ⟨t,List.mem_filter.mpr ⟨l,(allPrimes k l).mpr ?_⟩,?_⟩
  · intro q hp;unfold At;rw [A,B,C];exact s.sol q hp
  unfold triple;rw [A,B,C]

theorem freeEntry (k : Parameters p i j) (u : a∈classes) (m n : Nat) :
    Free (attach a m n p) := by
  have ⟨v,w,_⟩ := attached k.prime k.large u m n
  intro q h
  by_cases g : q=2
  · subst q;exact v
  by_cases r : q=3
  · subst q;exact w
  by_cases x : q=p
  · subst q;exact cancelSq k.large u m n
  have l := h.1
  have b : 4<q := by
    by_cases e : q=4
    · subst q;exact False.elim (h.2 2 (by decide) (by decide) (by decide))
    omega
  exact fun j => survivingUnit h b k.prime x u m n (Int.dvd_trans (baseDiv (by decide : 0<2)) j)

theorem atSlot (l : 11≤p) (h : t∈deck) : oddAt p (t.d p) (t.e p) (t.f p)=1 := by
  have ⟨u,v,w,s⟩ := shape h
  simp only [oddAt,bit,Ticket.d,Ticket.e,Ticket.f,onSlot l u,onSlot l v,onSlot l w]
  rcases (show t.slot=0 ∨ t.slot=1 ∨ t.slot=2 ∨ t.slot=3 by omega) with r|r|r|r <;> rw [r] <;> decide
end Local05
