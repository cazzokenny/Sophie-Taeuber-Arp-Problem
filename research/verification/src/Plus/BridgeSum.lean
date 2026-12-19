import Plus.Pole
open Poly
namespace Contact
set_option maxHeartbeats 1500000
def cross (xs : List Nat) (f : Seam → Rat) (e : Seam) :=
  (if e.l∈xs then f e else 0)-(if e.r∈xs then f e else 0)

variable {p : Nat} {es : List Seam} {xs : List Nat} {b : Seam}
theorem across (u : xs.Nodup) (f : Seam → Rat) :
    total xs (fun i => total es (atTile i f))=total es (cross xs f) := by
  rw [exchange xs es (fun i => atTile i f)]
  apply congrArg (total es)
  funext e
  unfold atTile cross
  rw [minus xs (fun i => side i e.l (f e)) (fun i => side i e.r (f e)),single u,single u]

theorem cutValue (g : Plan p es) (u : Selection p xs) :
    (p:Rat)*total es (cross xs (charge p 1))=6*xs.length := by
  rw [←across u.1]
  induction xs with
  | nil => simp [nil]
  | cons i xs ih =>
    have a := g.row p 1 i (u.2 _ List.mem_cons_self)
    have w := ih ⟨(List.nodup_cons.mp u.1).2,fun j l => u.2 j (List.mem_cons_of_mem _ l)⟩
    simp only [cons,List.length_cons,Rat.natCast_add] at *
    grind

theorem cutBalance (g : Plan p es) (u : Selection p xs) (f : Point → Rat) :
    total es (cross xs (fun e => f e.a-f e.b))=0 := by
  rw [←across u.1]
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h := g.circuits i (u.2 _ List.mem_cons_self)
    have v := perm h f
    have w := ih ⟨(List.nodup_cons.mp u.1).2,fun j l => u.2 j (List.mem_cons_of_mem _ l)⟩
    rw [cons,w]
    have a := cancel i es (fun e l => (g.edges e l).2.2.1) f
    have z (ds : List Seam) :
        total ds (atTile i (fun e => det e.a e.b+f e.a-f e.b))=area i ds+
           total ds (atTile i (fun e => f e.a-f e.b)) := by
      unfold area
      induction ds with
      | nil => simp only [nil];grind
      | cons e ds ht =>
        simp only [cons,ht]
        unfold atTile side
        split <;> split <;> grind
    rw [z,v] at a;grind

def singleCut (p : Nat) (xs : List Nat) (b : Seam) (es : List Seam) :=
  Selection p xs ∧ 0<xs.length ∧ xs.length<p ∧ b.l∈xs ∧ b.r∉xs ∧
  ∀ e∈es, ¬(e.l∈xs ↔ e.r∈xs) → low p e.a e.b

theorem oneCharge (e : Seam) (p : Nat) : charge p 1 e=cost p e.a e.b := by
  have h (a : Point) : a.scale 1=a := by cases a;simp only [Point.scale,Point.mk.injEq];grind
  unfold charge;rw [h,h]

theorem bridgeValue (hp : IsPrime p) (gt : 3<p) (g : Plan p (b::es)) (w : singleCut p xs b es) :
    Pole p (cost p b.a b.b) := by
  obtain ⟨u,l,r,h,k,t⟩ := w
  have a := cutValue g u
  rw [cons] at a
  have b1 : cross xs (charge p 1) b=cost p b.a b.b := by
    unfold cross;rw [if_pos h,if_neg k,oneCharge];grind
  rw [b1] at a
  have v : O p (total es (cross xs (charge p 1))) := by
    apply O.totalList
    intro e q
    unfold cross;rw [oneCharge]
    by_cases y : e.l∈xs ↔ e.r∈xs
    · exact (O.zero _).change (by split <;> split <;> grind)
    have z := costLow (t e q y)
    split <;> split
    · exact z.sub z
    · exact z.sub (O.zero _)
    · exact (O.zero _).sub z
    · exact (O.zero _).sub (O.zero _)
  constructor
  · intro z
    have d : p^1∣6*xs.length := O.divides (k:=p) (z.add v)
      (by rw [Rat.natCast_mul,Rat.natCast_ofNat,a]) (by simp)
    have := primeSize hp gt u (by simpa using d)
    omega
  · exact ((O.natural p (6*xs.length)).sub ((O.natural p p).mul v)).change
      (by rw [Rat.natCast_mul,Rat.natCast_ofNat];grind)
end Contact
