import Plus.FiveNear
namespace Five
set_option maxHeartbeats 2000000

/-- Eventual control on the rational unit interval as the residual tends to zero. -/
def Near (p : Co) (A : Rat → Prop) :=
  ∃ δ : Rat, 0<δ ∧ ∀ x,UnitI x → -δ<val x p → val x p<δ → A x

def Small (p : Co) (f : Rat → Rat) :=
  ∀ ε : Rat, 0<ε → Near p (fun t => f t<ε)

variable {p : Co} {f g : Rat → Rat} {A B : Rat → Prop}

theorem Near.map (h : Near p A) (l : ∀ t,UnitI t → A t → B t) : Near p B := by
  obtain ⟨d,a,b⟩ := h
  exact ⟨d,a,fun x u v w => l x u (b x u v w)⟩

theorem Near.both (h : Near p A) (k : Near p B) : Near p (fun x => A x ∧ B x) := by
  obtain ⟨d,a,b⟩ := h
  obtain ⟨e,c,r⟩ := k
  refine ⟨min d e,by grind,?_⟩
  intro x u v w
  exact ⟨b x u (by grind) (by grind),r x u (by grind) (by grind)⟩

theorem Small.less (h : Small p g) (a : ∀ t,UnitI t → f t≤g t) : Small p f := by
  intro ε e
  exact (h ε e).map (fun t u z => by have := a t u;grind)

theorem Small.add (a : Small p f) (b : Small p g) : Small p (fun t => f t + g t) := by
  intro ε e
  obtain ⟨r,q,w⟩ := tiny e (show (0:Rat)<2 by decide)
  apply ((a r q).both (b r q)).map
  intro t _ h;dsimp only;grind

theorem Small.mulBound (a : Small p f) (b : Bound g) (n : ∀ t,UnitI t → 0≤g t) :
    Small p (fun t => f t*g t) := by
  obtain ⟨M,m,w⟩ := b
  intro ε e
  obtain ⟨r,q,l⟩ := tiny e m
  apply (a r q).map
  intro t u h
  have y := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h) (n t u)
  have z := Rat.mul_le_mul_of_nonneg_left (w t u).2 (Rat.le_of_lt q)
  dsimp only at *; grind

theorem Small.scaled {a : Rat} (u : Small p f) (h : 0<a) :
    Small p (fun t => a*f t) := by
  intro ε e
  obtain ⟨r,q,l⟩ := tiny e h
  apply (u r q).map
  intro t _ z;have := Rat.mul_lt_mul_of_pos_left z h;dsimp only;grind

theorem Small.divide {a : Rat} (h : 0<a) (u : Small p (fun t => a*f t)) : Small p f := by
  intro ε e
  exact (u (a*ε) (Rat.mul_pos h e)).map (fun _ _ l => Rat.lt_of_mul_lt_mul_left l (Rat.le_of_lt h))

theorem residual (p q : Co) : Small p (fun x => val x p*val x q) := by
  obtain ⟨M,m,f⟩ := bounded q
  intro ε e
  obtain ⟨r,a,b⟩ := tiny e m
  refine ⟨r,a,?_⟩
  intro x k l u
  obtain ⟨i,j⟩ := f x k
  by_cases h : 0≤val x p
  · have := Rat.mul_le_mul_of_nonneg_left j h
    have := Rat.mul_lt_mul_of_pos_right u m; grind
  have := Rat.mul_le_mul_of_nonneg_left i (show 0≤ -val x p by grind)
  have := Rat.mul_lt_mul_of_pos_right (show -val x p<r by grind) m
  grind

theorem smallError (p q : Co) {X : Rat} (x : 0<X) :
    Small p (fun t => X^2 * (val t p*val t q)) :=
  (residual p q).scaled (by have := Rat.mul_pos x x;grind)

/-- The gap for a single cell is asymptotically nonnegative, in the
sense that its negative has arbitrarily small upper bounds. -/
theorem deficit {D W : Rat → Rat} {X : Rat} {q : Co}
    (x : 0<X) (w : ∀ t,UnitI t → 1≤W t)
    (k : ∀ t,UnitI t → X^2*(val t p*val t q)≤2*X*W t*D t) :
    Small p (fun t => -D t) := by
  have norm : Small p (fun t => -(X^2*(val t p*val t q))) := by
    have g := smallError p (q.map (fun z => -z)) x
    have n : ∀ t (l : Co), val t (l.map (fun z => -z))= -val t l := by
      intro t l;induction l with
      | nil => simp [val];grind
      | cons a l ih => simp only [List.map_cons,val,ih,Rat.intCast_neg];grind
    exact g.less (by intro t _;rw [n];grind)
  intro ε e
  have z : 0<2*X := by grind
  apply (norm (2*X*ε) (Rat.mul_pos z e)).map
  intro t a l
  have h := k t a
  have u := w t a
  have b := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt z)
  have c : 0<2*X*W t := by grind
  by_cases y : -D t<ε
  · exact y
  have i := Rat.mul_le_mul_of_nonneg_left (show D t≤ -ε by grind) (Rat.le_of_lt c)
  have := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt e)
  dsimp only at *;grind

theorem smallFive {a b c d e : Rat → Rat}
    (ha : Small p (fun t => -a t)) (hb : Small p (fun t => -b t))
    (hc : Small p (fun t => -c t)) (hd : Small p (fun t => -d t))
    (he : Small p (fun t => -e t))
    (s : ∀ t,UnitI t → a t+b t+c t+d t+e t≤0) :
    Small p a ∧ Small p b ∧ Small p c ∧ Small p d ∧ Small p e := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (((hb.add hc).add hd).add he).less;intro t u;have := s t u;grind
  · apply (((ha.add hc).add hd).add he).less;intro t u;have := s t u;grind
  · apply (((ha.add hb).add hd).add he).less;intro t u;have := s t u;grind
  · apply (((ha.add hb).add hc).add he).less;intro t u;have := s t u;grind
  · apply (((ha.add hb).add hc).add hd).less;intro t u;have := s t u;grind
end Five
