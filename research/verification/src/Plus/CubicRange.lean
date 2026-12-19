import Plus.CubicPascal
namespace Three
set_option maxHeartbeats 2200000

def W (n : Nat) := 2*(n:Rat)*(L n)^2
def V (n : Nat) := (2*(n:Rat)+1)*(L n)^2
theorem sq (a : Rat) : 0≤a^2 := by
  by_cases e : 0≤a
  · have := Rat.mul_nonneg e e;grind
  have := Rat.mul_nonneg (show 0≤ -a by grind) (show 0≤ -a by grind);grind

theorem squeeze (n : Nat) : W n≤W (n+1) ∧ V (n+1)≤V n := by
  have t := congrArg (fun x : Rat => x^2) (advance n)
  have s := sq (L n)
  have u := sq (L (n+1))
  have p : 0≤(n:Rat) := Rat.natCast_nonneg
  dsimp only at t
  have w : (W (n+1)-W n)*(2*n+2)=L n^2 := by
    unfold W;simp only [Rat.natCast_add,Rat.natCast_ofNat];grind
  have v : (V n-V (n+1))*(2*n+1)=L (n+1)^2 := by
    unfold V;simp only [Rat.natCast_add,Rat.natCast_ofNat];grind
  constructor
  · by_cases g : W n≤W (n+1)
    · exact g
    have := Rat.mul_pos (show 0<W n-W (n+1) by grind) (show 0<(2:Rat)*n+2 by grind)
    grind
  by_cases g : V (n+1)≤V n
  · exact g
  have := Rat.mul_pos (show 0<V (n+1)-V n by grind) (show 0<(2:Rat)*n+1 by grind)
  grind

theorem cluster (n : Nat) (lo : 3≤n) : 75≤32*W n ∧ 64*V n≤175 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=2
    · subst n;decide +kernel
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨u,v⟩ := squeeze n
    grind

def D (m : Nat) := L (m/2)
theorem range (m : Nat) (lo : 6≤m) :
    75≤32*m*(D m)^2 ∧ 64*m*(D m)^2≤175 := by
  have ⟨u,v⟩ := cluster (m/2) (by omega)
  have t := Rat.natCast_le_natCast.mpr (show 2*(m/2)≤m by omega)
  have g := Rat.natCast_le_natCast.mpr (show m≤2*(m/2)+1 by omega)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at t g
  unfold W at u;unfold V at v
  have l := Rat.mul_nonneg (show 0≤(m:Rat)-2*(↑(m/2:Nat):Rat) by grind) (sq (L (m/2)))
  have h := Rat.mul_nonneg (show 0≤2*(↑(m/2:Nat):Rat)+1-m by grind) (sq (L (m/2)))
  unfold D;grind
#print axioms range
end Three
