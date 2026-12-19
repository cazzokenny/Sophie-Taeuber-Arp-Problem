import Plus.NetGates
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}
variable {F : Gates} {i j : Int}
def drop (q : Box) : Box := ⟨q.a,q.b,q.c-1,q.d,q.e,q.f⟩
def base (q : Box) (i : Int) := q.e-q.c≤i ∧ i<q.b
def mid (q : Box) (v : V) := v.y=q.c ∧ q.e-q.c<v.x ∧ v.x<q.b

theorem meeting (k : Window F p q) (a : mid q v) :
    (F v E ∨ F v W) → ∀ d, F v d := by
  have m := k.ok
  have b : F v N := k.pass _ _ (by simp only [mid,both,A,B,nxt,rev,Box.has,Box.ok] at *;omega)
  have c : F v L := k.pass _ _ (by simp only [mid,both,A,B,nxt,rev,Box.has,Box.ok] at *;omega)
  rintro (d|d)
  · exact k.loc.fill v E d b c
  exact k.loc.fill v N b c d

theorem backWest (k : Local F) (v : V) : F v W ↔ F ⟨v.x-1,v.y⟩ E := by
  refine ⟨k.back v W,fun a => ?_⟩
  have f := k.back _ _ a
  simpa [step,rev] using f

theorem propagate (k : Window F p q) (a : base q i) (b : base q j)
    (g : F ⟨i,q.c⟩ E) : F ⟨j,q.c⟩ E := by
  unfold base at a b
  suffices ∀ n : Nat, i≤j+n → j≤i+n → F ⟨j,q.c⟩ E by
    exact this ((i-j).natAbs) (by omega) (by omega)
  intro n
  induction n generalizing j with
  | zero => intro h t;rw [show j=i by omega];exact g
  | succ n ih =>
    intro l r
    by_cases h : i=j
    · rw [←h];exact g
    by_cases t : i<j
    · have w := ih (j:=j-1) (by omega) (by omega) (by omega)
      exact meeting k (v:=⟨j,q.c⟩) ⟨rfl,by simp only;omega,by simp only;omega⟩
        (.inr ((backWest k.loc _).mpr w)) E
    have w := ih (j:=j+1) (by omega) (by omega) (by omega)
    have h := meeting k (v:=⟨j+1,q.c⟩) ⟨rfl,by simp only;omega,by simp only;omega⟩ (.inl w) W
    rw [backWest k.loc] at h
    simpa using h

theorem aroundBase (k : Window F p q) (a : base q i) (g : F ⟨i,q.c⟩ E)
    (l : mid q v) : ∀ j,F v j := by
  apply meeting k l
  obtain ⟨e,u,t⟩ := l
  rw [show v=⟨v.x,q.c⟩ by cases v;simp_all]
  exact .inl (propagate k a ⟨by omega,t⟩ g)

/-- Every new internal edge is on the old side, or touches its relative interior. -/
theorem adding (ok : q.ok) (innew : both (drop q) v d) (old : ¬both q v d) :
    mid q v ∨ mid q (step v d) ∨
    (d=E ∧ v.y=q.c ∧ base q v.x) ∨ (d=W ∧ v.y=q.c ∧ base q (v.x-1)) := by
  cases d <;> simp [both,A,B,Box.has,drop,nxt,rev,Box.ok,step,mid,base] at * <;> omega

theorem back {F : Gates} (k : Local F) (h : F (step v d) (rev d)) : F v d := by
  have t := k.back _ _ h
  rw [show step (step v d) (rev d)=v by cases v;cases d <;> simp [step,rev] <;> omega,
    show rev (rev d)=d by cases d <;> rfl] at t
  exact t

theorem wider (k : Window F p q) (f : F v E) (s : q.has (A v E)) (t : ¬q.has (B v E)) :
    Extend F p q := by
  have o := k.ok;have u := k.sub;have b := k.cap _ _ f
  have y : v.y=q.c := by simp only [Box.has,B,A,nxt,rev] at s t;omega
  have a : base q v.x := by simp only [base,Box.has,A] at *;omega
  have g : F ⟨v.x,q.c⟩ E := by rw [←y];exact f
  refine ⟨drop q,?_,?_,?_,?_,?_⟩
  · simp only [drop,Box.ok,base] at *;omega
  · simp only [drop,both,B,A,nxt,rev,Under,Box.has] at *;omega
  · simp [Under,drop];omega
  · simp only [drop,size];omega
  intro w d h
  by_cases m : both q w d
  · exact k.pass _ _ m
  rcases adding o h m with l|l|⟨rfl,z,e⟩|⟨rfl,z,e⟩
  · exact aroundBase k a g l d
  · exact back k.loc (aroundBase k a g l _)
  · have r := propagate k a e g
    rwa [←z] at r
  rw [backWest k.loc,z]
  exact propagate k a e g

theorem more (k : Window F p q) (f : F v d) (s : q.has (A v d)) (t : ¬q.has (B v d)) :
    Extend F p q := by
  have lift : ∀ {G : Gates} {r b : Box} {w : V} {j : D}, Window G r b →
      G w j → b.has (A w j) → ¬b.has (B w j) →
      rotate G (spin w) (nxt j) ∧ (turn b).has (A (spin w) (nxt j)) ∧
        ¬(turn b).has (B (spin w) (nxt j)) := by
    intro G r b w j _ a c e
    exact ⟨by rw [rotate,undoSpin,pn];exact a,(rotated _ _ _).1.mp c,mt (rotated _ _ _).2.mpr e⟩
  obtain ⟨f1,s1,t1⟩ := lift k f s t
  obtain ⟨f2,s2,t2⟩ := lift k.rot f1 s1 t1
  obtain ⟨f3,s3,t3⟩ := lift k.rot.rot f2 s2 t2
  obtain ⟨f4,s4,t4⟩ := lift k.rot.rot.rot f3 s3 t3
  obtain ⟨f5,s5,t5⟩ := lift k.rot.rot.rot.rot f4 s4 t4
  cases d with
  | E => exact wider k f s t
  | R => exact unwind (wider k.rot f1 s1 t1)
  | S => exact unwind (unwind (wider k.rot.rot f2 s2 t2))
  | W => exact unwind (unwind (unwind (wider k.rot.rot.rot f3 s3 t3)))
  | L => exact unwind (unwind (unwind (unwind (wider k.rot.rot.rot.rot f4 s4 t4))))
  | N => exact unwind (unwind (unwind (unwind (unwind (wider k.rot.rot.rot.rot.rot f5 s5 t5)))))
end Net45
