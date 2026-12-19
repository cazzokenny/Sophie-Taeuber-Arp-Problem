import Plus.BridgeSum
open Poly
namespace Contact
set_option maxHeartbeats 1500000
variable {p : Nat} {es : List Seam} {xs : List Nat} {b : Seam}

def flank (xs : List Nat) (es : List Seam) (a : Point) (e : Seam) :=
  e∈es ∧ ¬(e.l∈xs ↔ e.r∈xs) ∧ (a=e.a ∨ a=e.b)

theorem incident (g : Plan p (b::es)) (h : singleCut p xs b es)
    (a : Point) (j : a=b.a ∨ a=b.b) : ∃ e, flank xs es a e := by
  classical
  by_cases n : ∃ e, flank xs es a e
  · exact n
  let f (x : Point) : Rat := if x=a then 1 else 0
  have eq := cutBalance g h.1 f
  have z (e : Seam) (l : e∈es) : cross xs (fun t => f t.a-f t.b) e=0 := by
    have := fun v u => n ⟨e,l,v,u⟩
    unfold cross f
    by_cases k : e.l∈xs ↔ e.r∈xs
    · grind
    have ea : e.a≠a := fun r => this k (.inl r.symm)
    have eb : e.b≠a := fun r => this k (.inr r.symm)
    grind
  have rest : total es (cross xs (fun t => f t.a-f t.b))=0 := by
    clear h g eq n
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.forall_mem_cons] at z;rw [cons,z.1,ih z.2];grind
  rw [cons,rest] at eq
  have t := (g.edges b List.mem_cons_self).2.2.2.1
  obtain ⟨_,_,_,l,r,_⟩ := h
  unfold cross f at eq
  rw [if_pos l,if_neg r] at eq;grind

theorem flankLow {a : Point} {e : Seam} (u : singleCut p xs b es) (f : flank xs es a e)
    (c : ¬O p a.x) :
    (O p a.y ∧ e.a.y=e.b.y) ∨ (O p a.z ∧ e.a.z=e.b.z) := by
  obtain ⟨l,h,t⟩ := f
  have k := u.2.2.2.2.2 e l h
  unfold low at k;grind

theorem exclusive {a : Point} (c : ¬O p a.x) (y : O p a.y) (z : O p a.z) : False :=
  c ((z.sub y).change (by unfold Point.z;grind))

/-- Choose coordinates with the bridge vertical and take the cut
containing its left tile. No restrictions are imposed on boundary circuits. -/
theorem bridge (hp : IsPrime p) (gt : 3<p) (g : Plan p (b::es))
    (h : Selection p xs) (lo : 0<xs.length) (hi : xs.length<p)
    (l : b.l∈xs) (r : b.r∉xs) (cut : Closed es (deep p p 0) xs)
    (verticalLine : b.a.x=b.b.x) (nonint : ¬O p b.a.x) :
    (∃ e, flank xs es b.a e) ∧ (∃ e, flank xs es b.b e) ∧
    (∀ e f, flank xs es b.a e → flank xs es b.b f →
        (e.a.y=e.b.y ∧ f.a.y=f.b.y) ∨ (e.a.z=e.b.z ∧ f.a.z=f.b.z)) ∧
    Pole p (b.a.x*(b.b.y-b.a.y)) := by
  have w : singleCut p xs b es := by
    refine ⟨h,lo,hi,l,r,?_⟩
    intro e k y
    have j (a : Point) : a.scale (p^0)=a := by
      cases a;simp only [Point.scale,Point.mk.injEq,Nat.pow_zero];grind
    by_cases q : e.l<p ∧ e.r<p
    · by_cases a : low p e.a e.b
      · exact a
      exact False.elim (y (cut e k ⟨q.1,q.2,by dsimp only;rw [j,j];exact a⟩))
    have t := g.border p (p^0) e (List.mem_cons_of_mem _ k) q
    rwa [j,j] at t
  obtain ⟨e,v⟩ := incident g w b.a (.inl rfl)
  obtain ⟨f,u⟩ := incident g w b.b (.inr rfl)
  have c : ¬O p b.b.x := by rwa [←verticalLine]
  have a := flankLow w v nonint
  have d := flankLow w u c
  obtain ⟨same,pole⟩ := vertical hp gt verticalLine nonint (by grind) (by grind) (bridgeValue hp gt g w)
  refine ⟨⟨e,v⟩,⟨f,u⟩,?_,pole⟩
  intro e' f' l1 r1
  have m := flankLow w l1 nonint
  have n := flankLow w r1 c
  have := exclusive nonint;have := exclusive c;grind
#print axioms bridge
end Contact
