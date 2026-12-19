import Plus.Step68Response
namespace Chain68
open Count68
set_option maxHeartbeats 1600000
variable {X C : Type} {r n : Nat} {A : Rat} {flat : Bool}

def vectors (a b : C → Int) (cs : List Coeff) :=
  cs.map fun o j => o.1*a j+o.2*b j

namespace System
variable (S : System X C)

theorem matchesLinear {a b : C → Int} {i j : Int} {x : X} {cs : List Coeff}
    (h : ∀ k∈S.base, S.M x k=i*a k+j*b k) (inList : (i,j)∈cs ∨ (-i,-j)∈cs) :
    S.matchesAt (vectors a b cs) (S.val x) := by
  refine ⟨x,rfl,?_⟩
  rcases inList with l|l
  · refine ⟨_,List.mem_map.mpr ⟨_,l,rfl⟩,1,.inl rfl,?_⟩
    intro k t;simp [h k t]
  refine ⟨_,List.mem_map.mpr ⟨_,l,rfl⟩,-1,.inr rfl,?_⟩
  intro k t;dsimp only;rw [h k t];grind

def observed (cs : List Coeff) (s : List Rat) :=
  ∃ a b, ∀ x∈s, S.matchesAt (vectors a b cs) x

theorem measurements {xs : List Rat} {cs : List Coeff} (k : S.observed cs xs) :
    card xs≤cs.length := by
  obtain ⟨a,b,h⟩ := k
  have w : card xs≤card ((vectors a b cs).map S.choose) :=
    incl fun i m => S.represented (h i m)
  apply Nat.le_trans w
  have t := bound ((vectors a b cs).map S.choose)
  simp only [List.length_map,vectors] at t;exact t

theorem magnitudes {m rest : List Rat} {one two : List (List Rat)}
    (d : Incidence m n r one two rest)
    (p : ∀ t∈one, S.observed solo t) (q : ∀ t∈two, S.observed both t) :
    card m≤69*r :=
  rank69 d (fun t j => S.measurements (p t j)) (fun t j => S.measurements (q t j))

theorem noHeight {xs rest : List Shape} {one two : List (List Shape)}
    (d : Incidence xs n r one two rest)
    (p : ∀ t∈one, ∃ a b, ∀ s∈t, S.onTile A flat (vectors a b solo) s)
    (q : ∀ t∈two, ∃ a b, ∀ s∈t, S.onTile A flat (vectors a b joined) s) :
    card xs≤(if flat then 1563 else 7455)*r := by
  apply countShapes (A:=A) d
  · intro t h
    obtain ⟨a,b,z⟩ := p t h
    have g := S.few z
    rw [vectors,List.length_map] at g;exact g
  intro t h
  obtain ⟨a,b,z⟩ := q t h
  have g := S.few z
  rw [vectors,List.length_map] at g;exact g

theorem combined {xs : List Shape} {m rest : List Rat} {one two : List (List Rat)}
    {T y b t p : Nat} (d : Incidence m n r one two rest)
    (j : ∀ t∈one, S.observed solo t) (k : ∀ t∈two, S.observed both t)
    (h : ∀ s∈xs, s.v-s.u=0 ∨ s.v-s.u∈m)
    (w : ∀ c∈0::m, card (xs.filter fun s => decide (s.v-s.u=c))≤T)
    (e : Peel y b) (l : b≤t) (u : y+t+2=2*p) (a : t≤2*xs.length) :
    xs.length≤loss xs+(69*r+1)*T ∧ 12*p≤(2*(loss xs+(69*r+1)*T)+3)^2+3 := by
  have i := deficit h w (S.magnitudes d j k)
  have z := (acute e l u a).2
  have g := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 i) 3) 2
  omega
end System
end Chain68
