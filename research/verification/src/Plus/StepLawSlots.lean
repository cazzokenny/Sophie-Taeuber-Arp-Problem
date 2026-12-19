import Plus.StepLawStrip
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1400000
variable {p m n : Nat} {a b c d e f : Int} {s t : Ticket}

def locate (p : Nat) (d e : Int) : Nat :=
  if (p:Int)∣d then if (p:Int)∣e then 3 else 0 else if (p:Int)∣e then 1 else 2

theorem slotLaw (u : d=if (p:Int)∣d then a*p else a) (v : e=if (p:Int)∣e then b*p else b)
    (w : f=if (p:Int)∣f then c*p else c) (k : oddAt p d e f=1) :
    let t : Ticket := ⟨a,b,c,locate p d e⟩
    t.slot∈[0,1,2,3] ∧ t.d p=d ∧ t.e p=e ∧ t.f p=f := by
  unfold oddAt bit at k
  by_cases r : (p:Int)∣d <;> by_cases s : (p:Int)∣e <;> by_cases l : (p:Int)∣f <;>
    simp [locate,Ticket.d,Ticket.e,Ticket.f,attach,r,s,l] at k u v w ⊢ <;>
    exact ⟨u.symm,v.symm,w.symm⟩

theorem onSlot (l : 11≤p) (u : a∈classes) (m n : Nat) :
    ((p:Int)∣attach a m n p ↔ m=n ∨ m=3) := by
  unfold attach;split
  next k => exact iff_of_true (timesPrime _ _) k
  next k => exact iff_of_false (classUnit l u) k

theorem recoverSlot (l : 11≤p) (h : t∈deck) : locate p (t.d p) (t.e p)=t.slot := by
  have ⟨a,b,_,k⟩ := shape h
  unfold locate Ticket.d Ticket.e
  simp only [onSlot l a,onSlot l b]
  split <;> split <;> omega

theorem cancelAttach (l : 11≤p) (m n : Nat)
    (g : attach a m n p=attach b m n p) : a=b := by
  unfold attach at g
  split at g
  · exact Int.eq_of_mul_eq_mul_right (by omega : (p:Int)≠0) g
  exact g

def triple (p : Nat) (t : Ticket) := (t.d p,t.e p,t.f p)

theorem injective (l : 11≤p) (u : s∈deck) (v : t∈deck)
    (e : triple p s=triple p t) : s=t := by
  obtain ⟨a,b,c⟩ := (show s.d p=t.d p ∧ s.e p=t.e p ∧ s.f p=t.f p by
    simpa only [triple,Prod.mk.injEq] using e)
  have m : s.slot=t.slot := by rw [←recoverSlot l u,←recoverSlot l v,a,b]
  unfold Ticket.d at a;unfold Ticket.e at b;unfold Ticket.f at c
  rw [m] at a b c
  have A := cancelAttach l _ _ a
  have B := cancelAttach l _ _ b
  have C := cancelAttach l _ _ c
  cases s;cases t;simp_all only

theorem signs (l : 11≤p) (t : Ticket) :
    (0<t.d p*t.e p ↔ 0<t.a*t.b) ∧ (0<t.f p ↔ 0<t.c) := by
  have g (x : Int) : 0<x*p ↔ 0<x :=
    ⟨fun e => Int.pos_of_mul_pos_left e (by omega),fun e => Int.mul_pos e (by omega)⟩
  unfold Ticket.d Ticket.e Ticket.f attach
  constructor
  · split <;> split
    · rw [show t.a*p*(t.b*p)=t.a*t.b*p*p by grind,g,g]
    · rw [show t.a*p*t.b=t.a*t.b*p by grind,g]
    · rw [←Int.mul_assoc,g]
    rfl
  split
  · exact g _
  rfl
end Local05
