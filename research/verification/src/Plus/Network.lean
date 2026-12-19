import Plus.SeamSum
open Poly
namespace Contact
set_option maxHeartbeats 1200000
/-- A split-side description. Indices below k are the tiles and k itself
is the exterior. Every seam occurs once, with left and right incidence. -/
structure Plan (k : Nat) (es : List Seam) : Prop where
  edges : ∀ e∈es, e.l≤k ∧ e.r≤k ∧ e.l≠e.r ∧ e.a≠e.b ∧ line e.a e.b
  outer : ∀ e∈es, e.l=k ∨ e.r=k →
    (e.a.x=e.b.x ∧ (e.a.x=1 ∨ e.a.x= -1)) ∨
    (e.a.y=e.b.y ∧ (e.a.y=1 ∨ e.a.y= -1)) ∨
    (e.a.z=e.b.z ∧ (e.a.z=1 ∨ e.a.z= -1))
  circuits : ∀ i,i<k → (es.flatMap (starts i)).Perm (es.flatMap (ends i))
  uniform : ∀ i,i<k → (k:Rat)*area i es=6

def Selection (k : Nat) (xs : List Nat) := xs.Nodup ∧ ∀ i∈xs, i<k
def Closed (es : List Seam) (kept : Seam → Prop) (xs : List Nat) :=
  ∀ e∈es, kept e → (e.l∈xs ↔ e.r∈xs)
def connected (k : Nat) (es : List Seam) (kept : Seam → Prop) :=
  ∀ xs, Selection k xs → Closed es kept xs → xs.length=0 ∨ xs.length=k

def Point.scale (t : Nat) (a : Point) : Point := ⟨t*a.x,t*a.y⟩
noncomputable def charge (p t : Nat) (e : Seam) := cost p (e.a.scale t) (e.b.scale t)
variable {k p t : Nat} {es : List Seam} {xs : List Nat} {keep : Seam → Prop}
theorem Plan.row (g : Plan k es) (p t : Nat) (i : Nat) (b : i<k) :
    (k:Rat)*total es (atTile i (charge p t))=6*(t:Rat)^2 := by
  have f := cancel i es (fun e l => (g.edges e l).2.2.1) (fun a => F p (a.scale t))
  have w := perm (g.circuits i b) (fun a => F p (a.scale t))
  have r : total es (atTile i (charge p t)) =
    (t:Rat)^2*area i es+total (es.flatMap (starts i)) (fun a => F p (a.scale t))-
      total (es.flatMap (ends i)) (fun a => F p (a.scale t)) := by
    have a (e : Seam) :
        atTile i (charge p t) e=(t:Rat)^2*atTile i (fun d => det d.a d.b) e+
          (atTile i (fun d => det d.a d.b+F p (d.a.scale t)-F p (d.b.scale t)) e-
          atTile i (fun d => det d.a d.b) e) := by
      simp only [atTile,side,charge,cost,det,Point.scale]
      split <;> split <;> grind
    have b1 (ds : List Seam) :
        total ds (atTile i (charge p t))=(t:Rat)^2*area i ds+
        (total ds (atTile i (fun d => det d.a d.b+F p (d.a.scale t)-F p (d.b.scale t)))-area i ds) := by
      unfold area
      induction ds with
      | nil => simp only [nil];grind
      | cons e ds ih => simp only [cons,ih];have := a e;grind
    rw [b1,f];grind
  rw [r,w]
  have := congrArg (fun x : Rat => x*t^2) (g.uniform i b);dsimp only at this;grind

theorem Plan.integral (_g : Plan k es) (u : Selection k xs) (v : Closed es keep xs)
    (w : ∀ e∈es, ¬keep e → O p (charge p t e)) :
    O p (total xs (fun i => total es (atTile i (charge p t)))) := by
  rw [exchange xs es (fun i => atTile i (charge p t))]
  apply O.totalList
  intro e h
  simp only [atTile]
  rw [minus xs (fun i => side i e.l (charge p t e)) (fun i => side i e.r (charge p t e)),
    single u.1,single u.1]
  by_cases z : keep e
  · have u1 := v e h z;exact (O.zero _).change (by split <;> split <;> grind)
  have m := w e h z
  split <;> split
  · exact m.sub m
  · exact m.sub (O.zero _)
  · exact (O.zero _).sub m
  · exact (O.zero _).sub (O.zero _)

theorem Plan.divisor (g : Plan k es) (u : Selection k xs) (v : Closed es keep xs)
    (w : ∀ e∈es, ¬keep e → O p (charge p t e)) {m : Nat} (d : p^m∣k) :
    p^m∣6*t^2*xs.length := by
  apply O.divides (g.integral u v w) _ d
  clear v
  induction xs with
  | nil => simp [nil]
  | cons i xs ih =>
    have a := g.row p t i (u.2 _ List.mem_cons_self)
    have b := ih ⟨(List.nodup_cons.mp u.1).2,fun j l => u.2 j (List.mem_cons_of_mem _ l)⟩
    simp only [cons,List.length_cons,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_add,
      Rat.natCast_ofNat] at b ⊢;grind
end Contact
