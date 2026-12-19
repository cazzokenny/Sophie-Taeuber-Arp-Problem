import Plus.RectLeaf
open Contact Poly Peel
namespace Rect
set_option maxHeartbeats 180000
variable {q n : Nat} {a s b : Rat} {ts : List Box} {e d : Box}
def separate (ts : List Box) :=
  ts.Pairwise (fun e d => e.w≠d.w ∨ e.h≠d.h)
theorem separate.flip (h : separate ts) : separate (ts.map Box.flip) := by
  rw [separate,List.pairwise_map]
  apply List.Pairwise.imp _ h
  intro a b k;exact k.symm

theorem coveringLevel (q : Nat) (a s : Rat) (out : ¬O q s⁻¹) :
    ∃ c, inside q a s c ∧ ∀ x, inside q a s x → (x=0 ∨ x=1) → x=c := by
  by_cases v : inside q a s 0
  · have h := excludes out v; exact ⟨0,v,by intro x hx;grind⟩
  by_cases t : inside q a s 1
  · exact ⟨1,t,by intro x hx;grind⟩
  exact ⟨a,inside.center _ _ _,by intro x hx;grind⟩

private theorem notFirst (i j k l c : Rat) (_a : i<j) (b : k<l)
    (u : i=k ∨ i=l ∨ i=c) (v : k=i ∨ k=j ∨ k=c) (w : l=i ∨ l=j ∨ l=c) : ¬ i<k := by
  intro ik
  have il : i<l := by clear u v w;grind
  have ci : i=c := u.elim (fun e => False.elim ((Rat.ne_of_lt ik) e))
    (fun r => r.resolve_left (Rat.ne_of_lt il))
  subst c
  have kj : k=j := (v.resolve_left (Ne.symm (Rat.ne_of_lt ik))).resolve_right (Ne.symm (Rat.ne_of_lt ik))
  have lj : l=j := (w.resolve_left (Ne.symm (Rat.ne_of_lt il))).resolve_right (Ne.symm (Rat.ne_of_lt il))
  exact Rat.ne_of_lt b (kj.trans lj.symm)

theorem double (p : IsPrime q) (sq : Square n ts) (out : ¬O q s⁻¹)
    (h : kept q a s ts=[e,d]) : e.l=d.l ∧ e.r=d.r := by
  have w := keep.mp (show e∈kept q a s ts by rw [h];simp)
  have u := keep.mp (show d∈kept q a s ts by rw [h];simp)
  have le : e.l<e.r := (sq.correct e w.1).2.1
  have ld : d.l<d.r := (sq.correct d u.1).2.1
  obtain ⟨c,_,b⟩ := coveringLevel q a s out
  have outer (i j : Box) (z : kept q a s ts=[i,j] ∨ kept q a s ts=[j,i])
      (hi : full q a s i) (x : Rat) (hx : x=i.l ∨ x=i.r) :
      x=j.l ∨ x=j.r ∨ x=c := by
    have f := b x (by rcases hx with rfl|rfl;exact hi.1;exact hi.2)
    by_cases k : x=0 ∨ x=1
    · exact .inr (.inr (f k))
    by_cases r : x=j.l ∨ x=j.r
    · exact r.elim Or.inl (fun y => Or.inr (.inl y))
    exact False.elim (noLeaf (e:=i) (d:=j) (x:=x) p sq (fun u => k (.inl u)) (fun u => k (.inr u)) z hx (fun u => r (.inl u)) (fun u => r (.inr u)))
  have a1 := outer e d (.inl h) w.2 e.l (.inl rfl)
  have a2 := outer e d (.inl h) w.2 e.r (.inr rfl)
  have b1 := outer d e (.inr h) u.2 d.l (.inl rfl)
  have b2 := outer d e (.inr h) u.2 d.r (.inr rfl)
  have g := notFirst _ _ _ _ _ le ld a1 b1 b2
  have f := notFirst _ _ _ _ _ ld le b1 a1 a2
  have k : e.l=d.l := by clear outer b w u h sq out p a1 a2 b1 b2;grind
  have g1 := a2.resolve_left (by rw [← k];exact Ne.symm (Rat.ne_of_lt le))
  have f1 := b2.resolve_left (by rw [k];exact Ne.symm (Rat.ne_of_lt ld))
  refine ⟨k,?_⟩
  exact g1.elim id (fun m => f1.elim Eq.symm (fun n => m.trans n.symm))

theorem omitTwo (p : IsPrime q) (sq : Square n ts) (out : ¬O q s⁻¹)
    (h : separate ts) : count q a s ts≠2 := by
  intro e
  unfold count at e
  have u : separate (kept q a s ts) := List.Pairwise.filter _ h
  generalize b : kept q a s ts=ys at u e
  match ys with
  | [t,d] =>
    have y := sq.unit t (keep.mp (show t∈kept q a s ts by simp [b])).1
    have z := sq.unit d (keep.mp (show d∈kept q a s ts by simp [b])).1
    obtain ⟨l,r⟩ := double p sq out b
    have ew : t.w=d.w := by unfold Box.w;rw [l,r]
    have eh : t.h=d.h := by
      calc
        _ = t.h*(n*d.w*d.h) := by rw [z];grind
        _ = d.h*(n*t.w*t.h) := by rw [ew];grind
        _ = _ := by rw [y];grind
    have bad := (List.pairwise_cons.mp u).1 d (by simp)
    exact bad.elim (fun a => a ew) (fun a => a eh)
  | [] => simp at e
  | [_] => simp at e
  | _::_::_::_ => simp only [List.length_cons] at e;omega
#print axioms omitTwo
end Rect
