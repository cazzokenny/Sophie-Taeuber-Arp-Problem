import Turning

open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Dual69 Turn73

namespace Balance93
set_option maxHeartbeats 3200000
variable {s : Int} {ps : List Box} {p q : Box} {v w : V} {d : D}

/-- Parameterize each oriented side from zero to length minus one.
The cell A lies in the tile. The cell B is on the other side. -/
def point (p : Box) (d : D) (n : Nat) : V :=
  match d with
  | E => ⟨p.e-p.c+n,p.c⟩
  | N => ⟨p.b,p.c+n⟩
  | L => ⟨p.b-n,p.f-p.b+n⟩
  | W => ⟨p.f-p.d-n,p.d⟩
  | S => ⟨p.a,p.d-n⟩
  | R => ⟨p.a+n,p.e-p.a-n⟩

def parameter (p : Box) (v : V) : D → Int
  | E => v.x+p.c-p.e
  | N => v.y-p.c
  | L => p.b-v.x
  | W => p.f-p.d-v.x
  | S => p.d-v.y
  | R => v.x-p.a

def units (p : Box) (d : D) := (List.range (length p d).toNat).map (point p d)

theorem unitsNodup (p : Box) (d : D) : (units p d).Nodup := by
  unfold units List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro i j u h
  cases d <;> simp only [point,V.mk.injEq] at h <;> omega

theorem parameterize (h : sideAt p v d) :
    0≤parameter p v d ∧ parameter p v d<length p d ∧
    point p d (parameter p v d).toNat=v := by
  cases d <;> simp only [point,parameter,sideAt,A,B,nxt,rev,Box.has,length] at *
    <;> cases v <;> simp only [V.mk.injEq] at * <;> omega

theorem unitIff (ok : p.ok) : v∈units p d ↔ sideAt p v d := by
  rw [units,List.mem_map]
  constructor
  · rintro ⟨i,m,rfl⟩
    rw [List.mem_range] at m
    cases d <;> simp only [sideAt,A,B,nxt,rev,Box.has,length,point,Box.ok] at * <;> omega
  intro h
  obtain ⟨a,b,t⟩ := parameterize h
  exact ⟨_,List.mem_range.mpr (by omega),t⟩

theorem size (ok : p.ok) (d : D) : ((units p d).length:Int)=length p d := by
  have := Turn73.nonneg ok d
  rw [units,List.length_map,List.length_range];omega

theorem reversePoint (v : V) (d : D) : step (step v d) (rev d)=v := by
  cases v;cases d <;> simp [step,rev]

theorem inside (u : Under p (hex s)) (a : sideAt p v d) (b : H p d<s) :
    (hex s).has (B v d) := by
  have z := below u a.1
  cases d <;> simp only [H,sideAt,A,B,nxt,rev,Box.has,hex] at b z a ⊢ <;> omega

theorem seam (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps)
    (a : sideAt p v d) : q.has (B v d) ↔ step v d∈units q (rev d) := by
  rw [unitIff (g.ok _ n),sideAt,(atOther v d).1,(atOther v d).2]
  refine ⟨fun t => ⟨t,?_⟩,And.left⟩
  intro h
  have e := g.one m n a.1 h
  exact a.2 (e.symm ▸ t)

#print axioms unitIff
#print axioms seam
end Balance93
