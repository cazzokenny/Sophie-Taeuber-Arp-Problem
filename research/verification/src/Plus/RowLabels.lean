import Plus.RowDivisors
open Poly Shapes10
namespace Rows35
set_option maxHeartbeats 1600000
variable {p L e D M r u i j n : Nat} {x y : Piece}

/-- Choose the shorter of the two completed sides. On its own
    it lies in an interval of ratio strictly less than p. -/
theorem shortRange (big : 11≤p) (t : Fits p L x) : x.lo<L ∧ L<p*x.lo := by
  obtain ⟨c,l,h,f⟩ := bounds t
  have a := t.area
  rw [←f] at a
  have z := t.pos
  have pp : 0<p := by omega
  have ll : 0<L := by omega
  have k : p*x.c^2<p*(x.lo*x.hi) := by
    rw [Nat.pow_two]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_le c (by omega) (by omega)) pp
  rw [Nat.mul_assoc 2] at a
  constructor
  · by_cases b : L≤x.lo
    · have w := Nat.mul_le_mul big (Nat.mul_le_mul b (Nat.le_trans b l))
      rw [←Nat.pow_two] at w
      omega
    omega
  by_cases b : p*x.lo≤L
  · have w := Nat.mul_le_mul b h
    rw [Nat.mul_assoc p,Nat.mul_left_comm L 2,←Nat.pow_two] at w
    have := Nat.pow_pos ll (n:=2)
    omega
  omega

theorem uniqueShort (big : 11≤p) (t : Fits p L x) (v : Fits p L y)
    (a : x.lo=p^i*r) (b : y.lo=p^j*r) : x.lo=y.lo := by
  have s := shortRange big t
  have k := shortRange big v
  have mono {d f : Nat} (w : d<f) : p*(p^d*r)≤p^f*r := by
    have m := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by omega : 0<p)
      (show d+1≤f by omega))
    rw [Nat.pow_succ,Nat.mul_comm _ p,Nat.mul_assoc] at m;exact m
  rw [a] at s ⊢;rw [b] at k ⊢
  rcases Nat.lt_trichotomy i j with w|w|w
  · have := mono w;omega
  · rw [w]
  have := mono w;omega

theorem sameFrame (hp : IsPrime p) (t : Fits p L x) (v : Fits p L y)
    (c : x.c=y.c) (b : x.lo=y.lo) : Cong (shape x) (shape y) := by
  obtain ⟨a,_,_,f⟩ := bounds t
  obtain ⟨_,_,_,g⟩ := bounds v
  have s := t.area;have k := v.area
  rw [←f,c] at s;rw [←g,←b] at k
  have pp : 0<p := Nat.lt_trans Nat.zero_lt_one hp.1
  have r := Nat.eq_of_mul_eq_mul_left (by omega : 0<x.lo)
    (Nat.eq_of_mul_eq_mul_left (by omega : 0<2*p) (s.trans k.symm))
  unfold Piece.lo at b;unfold Piece.hi at r
  have h : x.b=y.b ∧ x.h=y.h ∨ x.b=y.h ∧ x.h=y.b := by omega
  rcases h with ⟨i,j⟩|⟨i,j⟩
  · unfold shape;rw [c,i,j];exact .refl _
  have z : mirror (shape x)=shape y := by
    simp [shape,mirror,Frame,i,j,c,Int.add_comm]
  rw [←z];exact .mirror _

abbrev Code (p M D n : Nat) := Fin n × Fin (V (H p M D))

def Label (p M e D : Nat) (x : Piece) (l : Code p M D n) :=
  Half p e D x (l.1.val+1) ∧ ∃ j r, x.lo=p^j*r ∧
    Index (target p M D (l.1.val+1)) r l.2.val

theorem label (hp : IsPrime p) (f : Fits p (p^e*M) x)
    (k : 0<u) (h : Half p e D x u) (b : u≤n) :
    ∃ l : Code p M D n, Label p M e D x l := by
  have l := (bounds f).1
  obtain ⟨i,r,a,nd⟩ := powerExists hp (by omega : 0<x.lo)
  obtain ⟨s,t,d⟩ := divisorTag hp f h nd ⟨p^i,by rw [a,Nat.mul_comm]⟩
  obtain ⟨z,w⟩ := indexExists s t d
  refine ⟨(⟨u-1,by omega⟩,z),?_⟩
  unfold Label
  simp only [Nat.sub_add_cancel k]
  exact ⟨h,i,r,a,w⟩

theorem identify (hp : IsPrime p) (big : 11≤p) (f : Fits p L x) (g : Fits p L y)
    {l : Code p M D n} (a : Label p M e D x l) (b : Label p M e D y l) :
    Cong (shape x) (shape y) := by
  obtain ⟨s,i,r,h,q⟩ := a
  obtain ⟨t,j,w,k,v⟩ := b
  have := indexUnique q v
  subst w
  exact sameFrame hp f g (halfUnique hp s t) (uniqueShort big f g h k)

def Distinct (xs : List Piece) := xs.Pairwise (fun a b => ¬ Cong (shape a) (shape b))

theorem countLabels (hp : IsPrime p) (big : 11≤p) {xs : List Piece}
    (d : Distinct xs) (f : ∀ x∈xs, Fits p (p^e*M) x ∧ ∃ u, 0<u ∧ Half p e D x u ∧ u≤n) :
    xs.length≤n*V (H p M D) := by
  refine byLabels ((Band.finite n).times (Band.finite (V (H p M D))))
    (fun a l => Fits p (p^e*M) a ∧ Label p M e D a l)
    (fun _ _ _ h g => identify hp big h.1 g.1 h.2 g.2) ?_ d
  intro t z
  obtain ⟨a,u,w,k,b⟩ := f t z
  obtain ⟨l,hl⟩ := label hp a w k b
  exact ⟨l,a,hl⟩
end Rows35
