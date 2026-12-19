import Plus.Step68Codes
import Plus.Step68Peel
import Plus.Step68Lift
namespace Chain68
open Count68
set_option maxHeartbeats 1400000
variable {T : Type} [BEq T] [LawfulBEq T] {c n r a b : Nat} {A : Rat}

theorem addBound (l k : List T) : card (l++k)≤card l+card k := by
  have t : card (l++k)≤card (l.eraseDups++k.eraseDups) := by
    apply incl
    intro i m
    rw [List.mem_append,(unique l).2.1,(unique k).2.1]
    exact List.mem_append.mp m
  have v := bound (l.eraseDups++k.eraseDups)
  rw [List.length_append] at v
  exact Nat.le_trans t v

theorem many (f : List (List T)) (h : ∀ x∈f, card x≤c) : card f.flatten≤f.length*c := by
  induction f with
  | nil => simp [card]
  | cons k f ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatten_cons,List.length_cons,Nat.succ_mul]
    have := addBound k f.flatten;have := ih h.2;omega

structure Incidence (xs : List T) (n r : Nat) (one two : List (List T)) (rest : List T) : Prop where
  chains : n≤3*r
  lone : one.length≤n
  pairs : two.length≤3*n
  high : rest.length≤2*n
  cover : ∀ x∈xs, x∈one.flatten ∨ x∈two.flatten ∨ x∈rest

theorem byChains {xs rest : List T} {one two : List (List T)}
    (d : Incidence xs n r one two rest)
    (p : ∀ t∈one, card t≤a) (q : ∀ t∈two, card t≤b) :
    card xs≤3*(a+3*b+2)*r := by
  have t : card xs≤card (one.flatten++(two.flatten++rest)) :=
    incl fun x h => by simp only [List.mem_append];exact d.cover x h
  have v := addBound one.flatten (two.flatten++rest)
  have w := addBound two.flatten rest
  have x := Nat.le_trans (many _ p) (Nat.mul_le_mul_right a d.lone)
  have y := Nat.le_trans (many _ q) (Nat.mul_le_mul_right b d.pairs)
  have z := Nat.le_trans (bound _) d.high
  have f := Nat.mul_le_mul_right (a+3*b+2) d.chains
  have g : card xs≤n*(a+3*b+2) := by
    rw [show n*(a+3*b+2)=n*a+3*n*b+2*n by grind];omega
  exact Nat.le_trans g (by rw [show 3*(a+3*b+2)*r=3*r*(a+3*b+2) by grind];exact f)

def limited (d : Nat) (A : Rat) (flat : Bool) (xs : List Shape) :=
  ∃ l, 0∈l ∧ (∀ i∈l, 0≤i) ∧ l.length≤d ∧ ∀ x∈xs, palette l A flat x

theorem countShapes {xs rest : List Shape} {one two : List (List Shape)} {flat : Bool}
    (d : Incidence xs n r one two rest)
    (p : ∀ t∈one, limited 4 A flat t) (q : ∀ t∈two, limited 13 A flat t) :
    card xs≤(if flat then 1563 else 7455)*r := by
  have x : ∀ t∈one, card t≤(codes 4 flat).length := by
    intro t h;obtain ⟨_,z,l,k,f⟩ := p t h
    exact paletteBound z l k f
  have y : ∀ t∈two, card t≤(codes 13 flat).length := by
    intro t h;obtain ⟨_,z,l,k,f⟩ := q t h
    exact paletteBound z l k f
  have w := byChains d x y
  obtain ⟨i,j,k,l⟩ := counts
  cases flat
  · rw [i,k] at w;exact w
  rw [j,l] at w;exact w

theorem rank69 {xs rest : List Rat} {one two : List (List Rat)}
    (d : Incidence xs n r one two rest)
    (p : ∀ t∈one, card t≤3) (q : ∀ t∈two, card t≤6) : card xs≤69*r :=
  byChains d p q

theorem deficit {xs : List Shape} {m : List Rat} {T : Nat}
    (h : ∀ s∈xs, s.v-s.u=0 ∨ s.v-s.u∈m)
    (w : ∀ c∈0::m, card (xs.filter fun s => decide (s.v-s.u=c))≤T)
    (b : card m≤69*r) : xs.length≤loss xs+(69*r+1)*T := by
  let vs := 0::m.eraseDups
  let f := fun c => xs.filter fun s => decide (s.v-s.u=c)
  have t : card xs≤card (vs.map f).flatten := by
    apply incl;intro s e
    have k : s.v-s.u∈vs := by unfold vs;rw [List.mem_cons,(unique m).2.1];exact h s e
    apply List.mem_flatten.mpr
    exact ⟨_,List.mem_map.mpr ⟨_,k,rfl⟩,List.mem_filter.mpr ⟨e,by simp⟩⟩
  have u : ∀ t∈vs.map f, card t≤T := by
    intro t j
    obtain ⟨c,x,rfl⟩ := List.mem_map.mp j
    apply w
    unfold vs at x
    rw [List.mem_cons,(unique m).2.1] at x
    exact List.mem_cons.mpr x
  have g := Nat.le_trans t (many _ u)
  rw [List.length_map] at g
  have q : vs.length≤69*r+1 := Nat.succ_le_succ b
  have := Nat.le_trans g (Nat.mul_le_mul_right T q)
  unfold loss;omega
end Chain68
