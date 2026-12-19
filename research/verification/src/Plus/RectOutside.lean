import Plus.RectWidths
open Contact Poly Peel
namespace Rect.Census
set_option maxHeartbeats 900000
variable {k q : Nat} {ts xs : List Box} {P : Box → Prop} {e : Box} {s z : Rat}

theorem tallyAll (ts : List Box) (u : tally ts P=ts.length) : ∀ e∈ts, P e := by
  classical
  induction ts with
  | nil => simp
  | cons a l ih =>
    have j : tally l P ≤ l.length := List.length_filter_le _ _
    unfold tally at j u
    rw [List.filter_cons,List.length_cons] at u
    split at u
    · rename_i h
      exact List.forall_mem_cons.mpr ⟨of_decide_eq_true h,ih (by exact Nat.succ.inj u)⟩
    · omega
theorem uniqueOut (u : tally ts P+1=ts.length) :
    ∃ e xs, ts.Perm (e::xs) ∧ ¬P e ∧ ∀ i∈xs,P i := by
  classical
  induction ts with
  | nil => simp at u
  | cons a l ih =>
    unfold tally at u;rw [List.filter_cons,List.length_cons] at u
    split at u
    · rename_i h
      rw [List.length_cons] at u
      obtain ⟨e,xs,p,z,t⟩ := ih (Nat.succ.inj u)
      exact ⟨e,a::xs,(List.Perm.cons a p).trans (List.Perm.swap e a _),z,
        List.forall_mem_cons.mpr ⟨of_decide_eq_true h,t⟩⟩
    · rename_i h
      exact ⟨a,l,.refl _,by simpa using h,tallyAll _ (Nat.succ.inj u)⟩

theorem remove (p : ts.Perm (e::xs)) (h : ¬P e) : tally ts P=tally xs P := by
  classical
  unfold tally
  rw [(p.filter _).length_eq,List.filter_cons,if_neg (by simpa using h)]

def across (q : Nat) (s : Rat) (e : Box) := full q 0 s e.flip
theorem edgeX (q : Nat) (s z : Rat) (m : ¬small q z s)
    (p : ts.Perm (e::xs)) (a : ∀ i∈xs,full q 0 s i) (g : Rat → Rat) :
    total ts (weight (spike z) g)=weight (spike z) g e := by
  rw [perm p,cons,sumZero xs _ (by
    intro t ht
    have l := (membership _ _ _).mp (a _ ht).1
    have r := (membership _ _ _).mp (a _ ht).2
    unfold weight spike;grind)]
  grind
theorem edgeY (q : Nat) (s z : Rat) (m : ¬small q z s)
    (p : ts.Perm (e::xs)) (a : ∀ i∈xs,across q s i) (g : Rat → Rat) :
    total ts (weight g (spike z))=weight g (spike z) e := by
  rw [perm p,cons,sumZero xs _ (by
    intro t ht
    have l : small q t.b s := (membership _ _ _).mp (a _ ht).1
    have r : small q t.t s := (membership _ _ _).mp (a _ ht).2
    unfold weight spike;grind)]
  grind

/-- Two endpoint tests identify the directed interval, including its location. -/
theorem moment {l r a b v : Rat} (h : a<b) (k : l<r)
    (f : ∀ g : Rat → Rat, (g r-g l)*v=g b-g a) : v=1 ∧ l=a ∧ r=b := by
  have t := f (spike b)
  have w := f (spike a)
  have g := f id
  unfold spike at t w
  have pos : 0<v := by
    by_cases s : 0<v
    · exact s
    have := Rat.mul_nonneg (show 0≤r-l by grind) (show 0≤ -v by grind)
    grind
  grind

theorem bySide (h : e.ok) {l r : Rat} (w : l<r)
    (f : ∀ g, weight (spike z) g e=g r-g l) : e.r=z ∧ e.b=l ∧ e.t=r := by
  have a := moment (v:=spike z e.r-spike z e.l) w h.2.2.2.2.1 (by
    intro g;rw [Rat.mul_comm];exact f g)
  unfold spike at a;grind
#print axioms bySide
end Rect.Census
