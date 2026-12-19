import Plus.RowRuns
namespace Rows35
set_option maxHeartbeats 1400000

/-- A resolved branch is indexed by its occurrence, even if zero intervals
    give several vertices at the same geometric position. Each incident side
    follows the first segment and possibly some further segments. -/
structure Arm where
  id : Nat
  first : Nat
  before : List Nat
  after : List Nat
  quad : Bool
  next : Slot

def Arm.charged (u : Arm) := !(u.before.isEmpty && u.after.isEmpty)
def Arm.joint (u : Arm) : Joint :=
  ⟨if u.quad then some u.id else none, if u.charged then some u.id else none⟩

/-- One acute corner in the resolved half-plane. Blank positions
    include the zero intervals and the discarded quadrilateral marks. -/
inductive Corner : Slot → Slot → Bool → Prop where
  | prev {a b : Slot} (h : a.r=1) (k : b.l=0) : Corner a b false
  | next {a b : Slot} (h : a.r=0) (k : b.l=1) : Corner a b false
  | left {b : Slot} (k : b.l=0) : Corner .blank b true
  | right {a : Slot} (h : a.r=0) : Corner a .blank true

def Contact (a : Slot) (u : Arm) :=
  Corner a u.next u.quad ∧
  (a≠.blank → a.finish=u.first+u.before.sum) ∧
  (u.next≠.blank → u.next.start=u.first+u.after.sum)

theorem legal {a : Slot} {u : Arm} (k : Contact a u) : Legal a u.joint u.next := by
  obtain ⟨i,g,h⟩ := k
  constructor
  · unfold Arm.joint
    generalize u.next=b,u.quad=d at i ⊢
    cases i <;> simp_all only [Slot.r,Slot.l,if_true,if_false,Option.toList_some,
      Option.toList_none,List.length_cons,List.length_nil,Bool.false_eq_true] <;> omega
  · intro x y
    unfold Arm.joint
    generalize u.next=b,u.quad=d at i y ⊢
    cases i <;> simp_all
  intro x y w
  have z : u.before=[] ∧ u.after=[] := by
    simp [Arm.joint,Arm.charged] at w
    exact w
  rw [g x,h y,z.1,z.2]

structure Shore where
  first : Slot
  arms : List Arm

def Walk : Slot → List Arm → Prop
  | _,[] => True
  | a,u::us => Contact a u ∧ Walk u.next us

def Shore.bank (r : Shore) : Bank := ⟨r.first,r.arms.map fun u => (u.joint,u.next)⟩

theorem walk {a : Slot} {us : List Arm} (h : Walk a us) :
    Check a (us.map fun u => (u.joint,u.next)) := by
  induction us generalizing a with
  | nil => trivial
  | cons u us ih => exact ⟨legal h.1,ih h.2⟩

def charges (f : Arm → Bool) (us : List Arm) := (us.filter f).map Arm.id

theorem booked (r : Shore) :
    r.bank.drop=charges Arm.quad r.arms ∧ r.bank.stop=charges Arm.charged r.arms := by
  obtain ⟨a,us⟩ := r
  simp only [Bank.drop,Bank.stop,Shore.bank,charges]
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih.1,ih.2]
    cases b : u.quad <;> cases c : u.charged <;> simp [Arm.joint,b,c]

theorem bookings (rs : List Shore) :
    (rs.map Shore.bank).flatMap Bank.drop=charges Arm.quad (rs.flatMap Shore.arms) ∧
    (rs.map Shore.bank).flatMap Bank.stop=charges Arm.charged (rs.flatMap Shore.arms) := by
  induction rs with
  | nil => simp [charges]
  | cons r rs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,
      (booked r).1,(booked r).2,ih.1,ih.2]
    simp [charges]

def ends (ns : List (Nat × Nat)) := ns.flatMap fun u => [u.1,u.2]
theorem twice (ns : List (Nat × Nat)) : (ends ns).length=2*ns.length := by
  unfold ends;induction ns with
  | nil => simp
  | cons a ns ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons];simp;omega

theorem noDouble {us : List Arm} {f : Arm → Bool} {ns : List (Nat × Nat)}
    (d : (us.map Arm.id).Nodup) (k : ∀ u∈us, f u=true → u.id∈ends ns) :
    Once (2*ns.length) (charges f us) := by
  refine ⟨ends ns,twice ns,List.Nodup.sublist (List.filter_sublist.map _) d,?_⟩
  intro i a
  obtain ⟨u,b,rfl⟩ := List.mem_map.mp a
  exact k u (List.mem_filter.mp b).1 (List.mem_filter.mp b).2

/-- Raw incidence data with a pair of end vertices per selected internal run
    and a pair of acute vertices per quadrilateral. Unused labels may be padded. -/
structure Drawing where
  shores : List Shore
  runs : List (Nat × Nat)
  quads : List (Nat × Nat)

def Drawing.arms (z : Drawing) := z.shores.flatMap Shore.arms
def Drawing.banks (z : Drawing) := z.shores.map Shore.bank
def Drawing.five (z : Drawing) := z.banks.flatMap Bank.pieces

structure Resolved (z : Drawing) : Prop where
  number : z.shores.length=6+2*z.runs.length
  walk : ∀ r∈z.shores, Walk r.first r.arms
  unique : (z.arms.map Arm.id).Nodup
  corners : ∀ u∈z.arms, u.quad=true → u.id∈ends z.quads
  through : ∀ u∈z.arms, u.before≠[] ∨ u.after≠[] → u.id∈ends z.runs

theorem resolution {z : Drawing} (g : Resolved z) :
    Resolution z.quads.length z.runs.length z.banks := by
  refine ⟨by rw [Drawing.banks,List.length_map,g.number],?_,?_,?_⟩
  · intro s a
    obtain ⟨r,t,rfl⟩ := List.mem_map.mp a
    exact walk (g.walk r t)
  · rw [Drawing.banks,(bookings z.shores).1]
    exact noDouble g.unique g.corners
  rw [Drawing.banks,(bookings z.shores).2]
  apply noDouble g.unique
  intro u t h
  apply g.through u t
  by_cases b : u.before=[]
  · right;intro a;simp [Arm.charged,a,b] at h
  exact .inl b
end Rows35
