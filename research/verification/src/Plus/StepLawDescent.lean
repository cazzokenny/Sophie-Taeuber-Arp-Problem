import Plus.StepLawNormal
open Poly Gaps05 Curve05
namespace Local05
set_option maxHeartbeats 1400000
variable {p q : Nat} {d e f i j : Int} {t : Ticket}

theorem parityLaw (k : Parameters p i j) (u : t∈deck) (h : IsPrime q) :
    oddAt q (t.d p) (t.e p) (t.f p)=parity p q := by
  obtain ⟨_,_,_,_,_,s,r⟩ := (deckIff _).mp u
  by_cases a : q=2
  · subst q;exact (saved k t).1.trans s
  by_cases b : q=3
  · subst q;exact (saved k t).2.trans r
  by_cases c : q=p
  · subst q;simpa [parity] using atSlot k.large u
  have ql := h.1
  have big : 4<q := by
    by_cases y : q=4
    · subst q;exact False.elim (h.2 2 (by decide) (by decide) (by decide))
    omega
  have ⟨x,y,z,_⟩ := shape u
  simp [oddAt,bit,Ticket.d,Ticket.e,Ticket.f,parity,a,b,c,survivingUnit h big k.prime c x,
    survivingUnit h big k.prime c y,survivingUnit h big k.prime c z]

theorem valid (k : Parameters p i j) (u : t∈winners (p%24) i j) :
    Soluble p i j (t.d p) (t.e p) (t.f p) := by
  obtain ⟨d,e⟩ := List.mem_filter.mp u
  have ⟨x,y,z,_⟩ := shape d
  have ⟨_,_,w,_,v,_⟩ := (deckIff t).mp d
  refine ⟨freeEntry k x _ _,freeEntry k y _ _,freeEntry k z _ _,(signs k.large t).1.mpr v,
    (signs k.large t).2.mpr ?_,fun _ h => parityLaw k d h,(allPrimes k d).mp e⟩
  simp at w;omega

/-- The squarefree, locally soluble two-covering model, without a support bound. -/
def Descent (p : Nat) (i j : Int) :=
  { x : Int × Int × Int // Soluble p i j x.1 x.2.1 x.2.2 }

theorem descentOrder (k : Parameters p i j) : Order (Descent p i j) (size (p%24) i j) := by
  let L := winners (p%24) i j
  have d : (L.map (triple p)).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp_of_mem
      (fun g h ne e => ne (injective k.large (List.mem_filter.mp g).1 (List.mem_filter.mp h).1 e))
      (distinct (p:=p) (i:=i) (j:=j)))
  have e : size (p%24) i j=(L.map (triple p)).length := by
    rw [List.length_map];exact (sameTable k).symm
  rw [e]
  apply subtypeOrder d
  rintro ⟨a,b,c⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨t,w,h⟩
    exact h ▸ (show Soluble p i j (triple p t).1 (triple p t).2.1 (triple p t).2.2 from valid k w)
  exact fun h => parametrize k h

theorem descentExact (k : Parameters p i j) (n : Nat) :
    Order (Descent p i j) n ↔ n=size (p%24) i j :=
  ⟨fun g => g.unique (descentOrder k),fun e => e.symm ▸ descentOrder k⟩
#print axioms descentOrder
end Local05
