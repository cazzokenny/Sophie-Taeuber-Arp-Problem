import Plus.Keys
namespace Peel
theorem apart.extend {a b c} (ab : apart a b) (ac : apart a c) : apart a (b++c) := by
  intro t u v
  exact (List.mem_append.mp v).elim (ab t u) (ac t u)
theorem apart.last {a x y} (h : x ∉ a) (k : y ∉ a) : apart a [x,y] := by
  intro t u v
  simp at v
  rcases v with rfl|rfl <;> contradiction
theorem glue {a b} (x : List.Nodup a) (y : List.Nodup b) (p : apart a b) : List.Nodup (a++b) := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_append]
  refine ⟨List.nodup_iff_pairwise_ne.mp x,List.nodup_iff_pairwise_ne.mp y,?_⟩
  rintro t ht v hv rfl
  exact p _ ht hv
namespace Frame
variable (f : Frame) {n k : Nat}
def T := f.H-f.D 0
def roster (k : Nat) := block f.A 1 k ++ (block f.B 1 k ++ (block f.D f.p (k+1) ++
  [shape f.H f.T f.p, shape 1 1 0]))
theorem rosterLen (k : Nat) : (f.roster k).length=3*k+6 := by simp [roster,block];omega
structure Good (k : Nat) : Prop where
  mass : (k:Rat)+2=f.N^2
  arm : ∀ i, i≤k → 1<f.A i ∧ 1<f.B i
  tip : ∀ i, i≤k+1 → f.p<f.D i ∧ f.D i<f.H
theorem good (hn : 2≤n) (ex : n≠3) (hk : k+2=n*n) : (standard n hn).Good k := by
  refine ⟨?_,fun i h => (fit hn ex i).1 (by omega),fun i h => (fit hn ex i).2 (by omega)⟩
  have t := congrArg (fun j : Nat => (j:Rat)) hk
  dsimp only at t
  rw [cast2,Rat.natCast_mul] at t
  change (k:Rat)+2=(n:Rat)^2;grind
theorem boundA (a : f.Good k) {i : Nat} (h : i≤k) : (i:Rat)<f.r := by
  have := a.mass;have := f.rad;have := Rat.natCast_le_natCast.mpr h;grind
theorem boundD (a : f.Good k) {i : Nat} (h : i≤k+1) : (i:Rat)<f.s := by
  have := a.mass;have := f.radD;have := Rat.mul_pos f.ppos f.ppos
  have t := Rat.natCast_le_natCast.mpr h;rw [cast1] at t;grind
theorem arms (a : f.Good k) (g : f.N=(n:Rat)) :
    Group f f.A 1 k ∧ Group f f.B 1 k ∧ Group f f.D f.p (k+1) := by
  have pp := f.ppos
  refine ⟨⟨by grind,fun i h => by have := a.arm i h;grind,?_,
    fun _ _ hi hj => f.nodupA g (f.boundA a hi) (f.boundA a hj)⟩,
    ⟨by grind,fun i h => by have := a.arm i h;grind,?_,
    fun _ _ hi hj => f.nodupB g (f.boundA a hi) (f.boundA a hj)⟩,
    ⟨pp,fun i h => by have := a.tip i h;grind,?_,
    fun _ _ hi hj => f.nodupD g (f.boundD a hi) (f.boundD a hj)⟩⟩
  · intro i h
    have u := f.tags g i (f.boundA a h)
    by_cases e : i%2=0
    · exact .inl ⟨(a.arm i h).1,(u.1 e).1⟩
    exact f.allowB (u.2 (by omega)).1
  · intro i h
    have u := f.tags g i (f.boundA a h)
    by_cases e : i%2=0
    · exact f.allowB (u.1 e).2
    exact .inl ⟨(a.arm i h).2,(u.2 (by omega)).2⟩
  · intro i h
    have u := f.dtags g i (f.boundD a h)
    by_cases e : i%2=0
    · exact f.allowD (u.1 e)
    exact f.allowB (u.2 (by omega))

theorem noCopies (a : f.Good k) (g : f.N=(n:Rat)) : (f.roster k).Nodup := by
  obtain ⟨x,y,z⟩ := f.arms a g
  have ab := x.sep y g (fun _ _ i j => f.avoidAB g (f.boundA a i) (f.boundA a j))
  have ad := x.sep z g (fun _ _ i j => f.avoidAD g (f.boundA a i) (f.boundD a j))
  have bd := y.sep z g (fun _ _ i j => f.avoidBD g (f.boundA a i) (f.boundD a j))
  have pp := f.ppos
  have u : (1:Rat)≠f.p := by have := f.psmall;grind
  have endp : [shape f.H f.T f.p, shape 1 1 0].Nodup := by
    simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil]
    exact ⟨fun e => by have := (shape_eq e).1;grind,by simp⟩
  have eD := apart.last (z.outer (x:=f.H) (y:=f.T) pp (.inr ⟨(a.tip _ (by omega)).2,
    (a.tip _ (by omega)).2⟩)) (z.unit g)
  have eA := apart.last (x.outer (x:=f.H) (y:=f.T) pp (.inl u)) (x.unit g)
  have eB := apart.last (y.outer (x:=f.H) (y:=f.T) pp (.inl u)) (y.unit g)
  exact glue (x.unique g) (glue (y.unique g) (glue (z.unique g) endp eD)
    (bd.extend eB)) (ab.extend (ad.extend eA))
#print axioms noCopies
end Frame
end Peel
