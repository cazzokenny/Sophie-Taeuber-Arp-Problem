import Plus.NarComplete
open Poly Poly.Cycle Narrow
namespace Cycle11
set_option maxHeartbeats 2200000

def spoke (s a b c : Int) (i : Nat) : Box :=
  turns ⟨s-b,s,max (-s) (a-b-s),b-c,a-b,min s (s+b-c)⟩ i

def fan (s : Int) (r : Row) : List Box :=
  [spoke s r.f r.a r.b 0,spoke s r.a r.b r.c 1,
   spoke s r.b r.c r.d 2,spoke s r.c r.d r.e 3,
   spoke s r.d r.e r.f 4,spoke s r.e r.f r.a 5,
   ⟨r.d-s,s-r.a,r.f-s,s-r.c,r.e-s,s-r.b⟩]

def proper (s : Int) (r : Row) :=
  r.triples.all (fun (a,b,c) => decide (0<b ∧ b<s ∧ 0<s+b-a-c))=true

def four : Row :=
  ⟨0,455961144148419,404669894951409,325723818742170,256127968173846,
   222849556790016,212560953519696,0,0⟩
def five : Row :=
  ⟨0,419521124737941,328733472626499,317886740678208,274879259933448,
   240250673555100,199868351756100,0,0⟩

theorem original :
    (proper (4*P) four ∧ fan (4*P) four=p4) ∧
    (proper (5*P) five ∧ fan (5*P) five=p5) := by
  unfold proper
  decide +kernel

theorem enlarge {s t : Int} {ps ws} (h : compatible s ps ws) (ht : 0<t) :
    compatible (s*t) (ps.map (stretch t)) ws := by
  obtain ⟨n,m,w,u,v⟩ := h
  refine ⟨by simpa using n,m,w,?_,?_⟩
  · rw [List.zip_map_left]
    intro z e
    obtain ⟨⟨p,k⟩,a,rfl⟩ := List.mem_map.mp e
    obtain ⟨i,j,q⟩ := u (p,k) a
    change P*p.area = 6*s*s*k at q
    refine ⟨scaleOK ht i,j,?_⟩
    change P*(stretch t p).area = 6*(s*t)*(s*t)*k
    rw [scaleArea,←Int.mul_assoc,Int.mul_comm P,Int.mul_assoc,q]
    grind
  have a : stretch t (hex s) = hex (s*t) := by
    simp only [stretch,hex,Box.mk.injEq];grind
  rw [←a]
  exact coversScale v t ht

/-- The constructive half of Theorem A at every allowed outer side. -/
theorem construct {N : Int} (h : 0<N) (g : 4*P∣N ∨ 5*P∣N) :
    ∃ (s t : Int) (r : Row) (ws : List Int), 0<s ∧ 0<t ∧ N=s*t ∧ proper s r ∧
      compatible N ((fan s r).map (stretch t)) ws := by
  rcases g with ⟨t,rfl⟩|⟨t,rfl⟩
  · have l := Int.lt_of_mul_lt_mul_left (a:=4*P) (b:=0) (c:=t) (by simpa using h) (by decide)
    refine ⟨4*P,t,four,w4,by decide,l,rfl,original.1.1,?_⟩
    rw [original.1.2]
    exact enlarge cycle4 l
  have l := Int.lt_of_mul_lt_mul_left (a:=5*P) (b:=0) (c:=t) (by simpa using h) (by decide)
  refine ⟨5*P,t,five,w5,by decide,l,rfl,original.2.1,?_⟩
  rw [original.2.2]
  exact enlarge cycle5 l
end Cycle11
