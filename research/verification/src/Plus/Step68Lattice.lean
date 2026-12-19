import Plus.Step68Minor
namespace Height68
set_option maxHeartbeats 1700000
variable {I : Type} {M d n p N D a b c : Nat} {τ : Int} {op : (I → Int) → I → Int}
  {P R : Coefs I}

def integral (M : Nat) (x : Rat) := ∃ j : Int, (M:Rat)*x=j
def linear (l : List (Int × Rat)) := (l.map fun x => (x.1:Rat)*x.2).sum

theorem linearIntegral {l : List (Int × Rat)} (h : ∀ x∈l, integral M x.2) :
    integral M (linear l) := by
  induction l with
  | nil => exact ⟨0,by simp [linear]⟩
  | cons z l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨m,r⟩ := h.1
    obtain ⟨n,t⟩ := ih h.2
    refine ⟨z.1*m+n,?_⟩
    simp only [linear,List.map_cons,List.sum_cons,Rat.intCast_add,Rat.intCast_mul] at *
    grind

def reconstruct (C M : Nat) (t : Rat) :=
  ∃ l, (C:Rat)*t=linear l ∧ ∀ x∈l, integral M x.2

theorem scale {C : Nat} {t : Rat} (e : reconstruct C M t) : integral (C*M) t := by
  obtain ⟨l,h,p⟩ := e
  obtain ⟨r,f⟩ := linearIntegral p
  exact ⟨r,by rw [Rat.natCast_mul,←f,←h];grind⟩

def size (p : Nat) := 3*p+4
def bound (p N : Nat) :=
  let J := scaleBound (size p)
  2*J*(2*rowBound p (2*size p*J))^N

theorem height {coords : List Rat} (u : (M:Int)∣τ-1) (z : op (fun _ => 0)=fun _ => 0)
    (h : ∀ v, multiple M v → multiple M (op v)) (f : bounded n P)
    (e : ∀ j i, iterate op τ P d j i+M*R j i=0) (i : I) (ne : P 0 i≠0)
    (pm : 0<M) (pd : 0<D) (det : D^2≤6^size p)
    (side : b≤p*(2*size p*scaleBound (size p)))
    (dev : c≤7*(p*(2*size p*scaleBound (size p)))^2)
    (ex : Expansion (max (p*(2*D)+b) (2*(2*D)^2+c)) N a)
    (norm : (P 0 i).natAbs≤2^N*a)
    (geom : ∀ t∈coords, reconstruct (2*D) M t) :
    ∃ L, 0<L ∧ L≤bound p N ∧ ∀ t∈coords, integral L t := by
  have q := leading u z h f e i
  have g := cramer det
  have j : 0<scaleBound (size p) := by omega
  have v : 0<size p := by unfold size;omega
  have y : 2*D≤2*size p*scaleBound (size p) := by
    have := Nat.mul_le_mul_right (scaleBound (size p)) (show 2≤2*size p by omega)
    omega
  have r := rowEstimate (show 0<2*size p*scaleBound (size p) by omega) y side dev
  have k := normBound ex norm q ne r
  exact ⟨2*D*M,Nat.mul_pos (by omega) pm,Nat.mul_le_mul (Nat.mul_le_mul_left 2 g) k,
    fun t w => scale (geom _ w)⟩
end Height68
