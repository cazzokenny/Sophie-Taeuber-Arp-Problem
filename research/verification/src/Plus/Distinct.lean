import Plus.Parity
namespace Peel
theorem later {R x : Rat} (hx : 0<x) {i j : Nat} (ij : i≤j)
    (same : i%2=j%2) (hi : (j:Rat)<R) : seq R x j ≤ seq R x i := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : i=j
    · rw [e];exact Rat.le_refl
    obtain ⟨k,rfl⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
    rw [cast2] at hi
    have a := decreasing hx k hi
    have b := ih k (by omega) (by omega) (by omega) (by grind)
    grind

theorem strictLater {R x : Rat} (hx : 0<x) {i j : Nat} (ij : i<j)
    (same : i%2=j%2) (hi : (j:Rat)<R) : seq R x j < seq R x i := by
  obtain ⟨k,rfl⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
  rw [cast2] at hi
  have a := decreasing hx k hi
  have b := later hx (i:=i) (j:=k) (R:=R) (by omega) (by omega) (by grind)
  grind

theorem comp {x y R S : Rat} {a b : Nat} (hx : 0<x) (hy : 0<y)
    (start : seq S y b < seq R x a) (align : S-b ≤ R-a)
    {i j : Nat} (ha : a≤i) (p : i%2=a%2) (q : j%2=b%2)
    (d : i+b≤j+a) (hi : (j:Rat)<S) : seq S y j < seq R x i := by
  let k := (i-a)/2
  have eq : a+2*k=i := by dsimp [k];omega
  have f : b+2*k≤j := by omega
  have upper := Rat.natCast_le_natCast.mpr f
  have u := interlace R S x y a b hx hy start align k (by grind)
  rw [eq] at u
  have z := later hy f (by omega) hi
  grind

namespace Frame
set_option maxHeartbeats 1000000
variable (f : Frame) {n : Nat}

theorem evenBlock (v : Rat) (h : Odd v) (g : f.N=(n:Rat)) (k : Int) (o : k%2=0) :
    ¬Odd ((k:Rat)*f.N*f.N*v) := by
  have a := oddEven h (k*n*n) (by rw [Int.mul_emod,Int.mul_emod k,o];simp)
  simp only [Rat.intCast_mul,Rat.intCast_natCast,←g] at a
  exact a

theorem ab {x} (g : f.N=(n:Rat)) (h : f.TypeA x) (j : f.TypeB x) : False := by
  obtain ⟨v,hv,rfl⟩ := h
  apply f.evenBlock _ hv g 2 rfl
  rw [show (↑(2:Int):Rat)*f.N*f.N*v=2*f.N*(f.N*v) by simp;grind]
  exact j
theorem ad {x} (g : f.N=(n:Rat)) (h : f.TypeA x) (j : f.TypeD x) : False := by
  obtain ⟨v,hv,rfl⟩ := h
  apply f.evenBlock _ hv g 4 rfl
  rw [show (↑(4:Int):Rat)*f.N*f.N*v=4*f.N*(f.N*v) by simp;grind]
  exact j
theorem bd {x} (h : f.TypeB x) (j : f.TypeD x) : False := by
  apply oddEven h 2 rfl
  rw [show (↑(2:Int):Rat)*(2*f.N*x)=4*f.N*x by simp;grind]
  exact j

theorem nodupA (g : f.N=(n:Rat)) {i j : Nat} (hi : (i:Rat)<f.r) (hj : (j:Rat)<f.r)
    (h : f.A i=f.A j) : i=j := by
  have s : i%2=j%2 := by
    have a := f.tags g i hi;have b := f.tags g j hj
    by_cases he : i%2=j%2
    · exact he
    by_cases e : i%2=0
    · exact False.elim (f.ab g (a.1 e).1 (by rw [h];exact (b.2 (by omega)).1))
    · exact False.elim (f.ab g (b.1 (by omega)).1 (by rw [←h];exact (a.2 (by omega)).1))
  by_cases u : i<j
  · have := strictLater f.Npos u s hj; unfold A at h;grind
  by_cases v : j<i
  · have := strictLater f.Npos v s.symm hi;unfold A at h;grind
  omega

theorem nodupB (g : f.N=(n:Rat)) {i j : Nat} (hi : (i:Rat)<f.r) (hj : (j:Rat)<f.r)
    (h : f.B i=f.B j) : i=j := by
  have s : i%2=j%2 := by
    have a := f.tags g i hi;have b := f.tags g j hj
    by_cases he : i%2=j%2
    · exact he
    by_cases e : i%2=0
    · exact False.elim (f.ab g (b.2 (by omega)).2 (by rw [←h];exact (a.1 e).2))
    · exact False.elim (f.ab g (a.2 (by omega)).2 (by rw [h];exact (b.1 (by omega)).2))
  by_cases u : i<j
  · have := strictLater f.wpos u s hj;unfold B at h;grind
  by_cases v : j<i
  · have := strictLater f.wpos v s.symm hi;unfold B at h;grind
  omega

theorem nodupD (g : f.N=(n:Rat)) {i j : Nat} (hi : (i:Rat)<f.s) (hj : (j:Rat)<f.s)
    (h : f.D i=f.D j) : i=j := by
  have s : i%2=j%2 := by
    have a := f.dtags g i hi;have b := f.dtags g j hj
    by_cases he : i%2=j%2
    · exact he
    by_cases e : i%2=0
    · exact False.elim (f.bd (b.2 (by omega)) (by rw [←h];exact a.1 e))
    · exact False.elim (f.bd (a.2 (by omega)) (by rw [h];exact b.1 (by omega)))
  by_cases u : i<j
  · have := strictLater f.dp u s hj;unfold D at h;grind
  by_cases v : j<i
  · have := strictLater f.dp v s.symm hi;unfold D at h;grind
  omega

theorem avoidAB (g : f.N=(n:Rat)) {i j : Nat} (hi : (i:Rat)<f.r) (hj : (j:Rat)<f.r) :
    f.A i≠f.B j := by
  intro hit
  have a := f.tags g i hi; have b := f.tags g j hj
  obtain ⟨l0,l1,l2,l3,l4⟩ := f.baseCross
  have mid : f.A 1<f.B 0 := by grind
  by_cases e : i%2=0
  · by_cases z : j%2=0
    · exact f.ab g (a.1 e).1 (by rw [hit];exact (b.1 z).2)
    by_cases h : i<j
    · have v : f.B j < f.A i := comp f.Npos f.wpos l0 (by grind) (by omega) (by omega) (by omega) (by omega) hj
      grind
    · have v : f.A i < f.B j := comp f.wpos f.Npos l1 (by grind) (by omega) (by omega) (by omega) (by omega) hi
      grind
  · by_cases z : j%2=1
    · exact f.ab g (b.2 z).2 (by rw [←hit];exact (a.2 (by omega)).1)
    by_cases h : i<j
    · have v : f.B j < f.A i := comp f.Npos f.wpos l4 (by grind) (by omega) (by omega) (by omega) (by omega) hj
      grind
    · have v : f.A i < f.B j := comp f.wpos f.Npos mid (by grind) (by omega) (by omega) (by omega) (by omega) hi
      grind

theorem avoidBD (g : f.N=(n:Rat)) {i j : Nat} (hi : (i:Rat)<f.r) (hj : (j:Rat)<f.s) :
    f.B i ≠ f.D j := by
  intro hit
  have a := f.tags g i hi; have b := f.dtags g j hj
  by_cases z : j%2=0
  · have t : f.TypeD (f.B i) := by rw [hit];exact b.1 z
    by_cases e : i%2=0
    · exact f.bd (a.1 e).2 t
    · exact f.ad g (a.2 (by omega)).2 t
  by_cases e : i%2=1
  · exact f.ab g (a.2 e).2 (by rw [hit];exact b.2 (by omega))
  obtain ⟨_,_,l2,l3,l4⟩ := f.baseCross
  have u := f.gap
  by_cases h : i<j
  · have v : f.D j < f.B i := comp f.wpos f.dp l2 (by grind) (by omega) (by omega) (by omega) (by omega) hj
    grind
  · have start : f.B 2 < f.D 1 := by grind
    have v : f.B i < f.D j := comp f.dp f.wpos start (by grind) (by omega) (by omega) (by omega) (by omega) hi
    grind

theorem avoidAD (g : f.N=(n:Rat)) {i j : Nat} (hi : (i:Rat)<f.r) (hj : (j:Rat)<f.s) :
    f.A i ≠ f.D j := by
  intro hit
  have a := f.tags g i hi; have b := f.dtags g j hj
  by_cases z : j%2=0
  · have t : f.TypeD (f.A i) := by rw [hit];exact b.1 z
    by_cases e : i%2=0
    · exact f.ad g (a.1 e).1 t
    · exact f.bd (a.2 (by omega)).1 t
  by_cases e : i%2=0
  · exact f.ab g (a.1 e).1 (by rw [hit];exact b.2 (by omega))
  obtain ⟨_,_,l2,l3,l4⟩ := f.baseCross
  have u := f.gap
  by_cases h : i<j
  · have r := f.sp
    have cross : f.D 3 < f.B 2 := comp f.wpos f.dp l2 (by grind) (by decide) (by decide) (by decide) (by decide) (by grind)
    have start : f.D 3<f.A 1 := by grind
    have v : f.D j<f.A i := comp f.Npos f.dp start (by grind) (by omega) (by omega) (by omega) (by omega) hj
    grind
  · have v : f.A i<f.D j := comp f.dp f.Npos l3 (by grind) (by omega) (by omega) (by omega) (by omega) hi
    grind
#print axioms avoidAB
#print axioms avoidAD
#print axioms avoidBD
end Frame
end Peel
