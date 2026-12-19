import Plus.Prime
/-! A sharp construction for Study 19. The two arms use equal strips.
The remaining region has clipped end strips and a rectangular middle. -/
namespace Poly.Edge
def OK (S n : Int) (p : Box) := p.ok ∧ n*p.area=6*S^2
def rows (r : Int → Int → Box) (a w : Int) : Nat → List Box
  | 0 => []
  | k+1 => r (a+k*w) (a+(k+1)*w)::rows r a w k

def ParBlock (s n : Int) (k : Nat) (ps : List Box) :=
  ps.length=k ∧ (∀ p ∈ ps, OK s n p) ∧ exceptions ps=[]

theorem stack (s n a b w : Int) (hw : 0 < w) (r : Int → Int → Box)
    (on : Cell → Prop) [DecidablePred on] (z : Cell → Int)
    (legal : ∀ i j, a≤i → j≤b → j=i+w →
      OK s n (r i j) ∧ para (r i j) ∧
      ∀ t, (r i j).has t ↔ on t ∧ i≤z t ∧ z t<j)
    (k : Nat) (limit : a+k*w≤b) :
    ParBlock s n k (rows r a w k) ∧
    ∀ t, mass t (rows r a w k) = if on t ∧ a≤z t ∧ z t<a+k*w then 1 else 0 := by
  induction k with
  | zero =>
    simp [ParBlock,rows,exceptions,mass]
  | succ k ih =>
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at limit
    obtain ⟨⟨len,all,none⟩,massEq⟩ := ih (by omega)
    have low := Int.mul_nonneg (show (0:Int)≤k by omega) (Int.le_of_lt hw)
    obtain ⟨ok,par,e⟩ := legal (a+k*w) (a+(k+1)*w) (by omega)
      (by rw [Int.add_mul,Int.one_mul];omega) (by rw [Int.add_mul,Int.one_mul];omega)
    rw [rows]
    constructor
    · unfold ParBlock
      refine ⟨by simp only [List.length_cons,len], List.forall_mem_cons.mpr ⟨ok,all⟩,?_⟩
      unfold exceptions at *
      rw [List.filter_cons_of_neg (by simp [par]),none]
    · intro t
      rw [mass,massEq]
      simp only [Box.ind,Int.natCast_succ,Int.add_mul,Int.one_mul]
      grind

def U (s i j : Int) : Box := ⟨i-s,j,0,s,i,j⟩
def V (s i j : Int) : Box := ⟨i,j,-s,0,i-s,j⟩
def Middle (s c i j : Int) : Box := ⟨-s,c,i-c,j+s,i,j⟩
def Top (s c t : Int) : Box := ⟨-s,c,-t,s,c-t,c⟩
def Bot (s c t : Int) : Box := ⟨-s,c,-s,t,-s,-s+t⟩

structure Setup (s n c t w h : Int) (m k : Nat) : Prop where
  hc : 0<c
  ht : c<t
  hs : t<s
  hw : 0<w
  hh : 0<h
  arms : c+m*w=s
  gap : -s+t+k*h=c-t
  arm : n*(2*s*w)=6*s^2
  mid : n*(2*(s+c)*h)=6*s^2
  caps : n*(2*(s+c)*t-c^2)=6*s^2

theorem arms {s n c t w h m k} (d : Setup s n c t w h m k) :
    (ParBlock s n m (rows (U s) c w m) ∧
      ∀ q, mass q (rows (U s) c w m) = if (0≤q.y ∧ q.y<s) ∧ c≤q.z ∧ q.z<s then 1 else 0) ∧
    (ParBlock s n m (rows (V s) c w m) ∧
      ∀ q, mass q (rows (V s) c w m) = if (-s≤q.y ∧ q.y<0) ∧ c≤q.x ∧ q.x<s then 1 else 0) := by
  have a := d.arm
  have b := d.arms
  have c1 := d.hc
  have t1 := d.ht
  have s1 := d.hs
  have h1 := d.hw
  constructor
  · have v := stack s n c s w h1 (U s) (fun q => 0≤q.y ∧ q.y<s) Cell.z
    suffices ok : ∀ i j, c≤i → j≤s → j=i+w →
        OK s n (U s i j) ∧ para (U s i j) ∧ ∀ q, (U s i j).has q ↔ (0≤q.y ∧ q.y<s) ∧ i≤q.z ∧ q.z<j by
      simpa only [b] using v ok m (Int.le_of_eq b)
    intro i j l r e
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simp only [Box.ok,U];omega
    · subst j;simp only [Box.area,U];grind
    · simp only [para,X,Y,Z,U];omega
    · intro q;have := q.low; have := q.high; simp only [Box.has,U];omega
  · have v := stack s n c s w h1 (V s) (fun q => -s≤q.y ∧ q.y<0) Cell.x
    suffices ok : ∀ i j, c≤i → j≤s → j=i+w →
        OK s n (V s i j) ∧ para (V s i j) ∧ ∀ q, (V s i j).has q ↔ (-s≤q.y ∧ q.y<0) ∧ i≤q.x ∧ q.x<j by
      simpa only [b] using v ok m (Int.le_of_eq b)
    intro i j l r e
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simp only [Box.ok,V];omega
    · subst j;simp only [Box.area,V];grind
    · simp only [para,X,Y,Z,V];omega
    · intro q;have := q.low; have := q.high; simp only [Box.has,V];omega

theorem middle {s n c t w h m k} (d : Setup s n c t w h m k) :
    ParBlock s n k (rows (Middle s c) (-s+t) h k) ∧
    ∀ q, mass q (rows (Middle s c) (-s+t) h k) =
      if (-s≤q.x ∧ q.x<c) ∧ -s+t≤q.z ∧ q.z<c-t then 1 else 0 := by
  have z := d.gap
  have v := stack s n (-s+t) (c-t) h d.hh (Middle s c) (fun q => -s≤q.x ∧ q.x<c) Cell.z
  suffices ok : ∀ i j, -s+t≤i → j≤c-t → j=i+h →
      OK s n (Middle s c i j) ∧ para (Middle s c i j) ∧
      ∀ q, (Middle s c i j).has q ↔ (-s≤q.x ∧ q.x<c) ∧ i≤q.z ∧ q.z<j by
    simpa only [z] using v ok k (Int.le_of_eq z)
  intro i j l r e
  have a := d.mid;have b := d.hc;have c1 := d.ht; have s1 := d.hs;have g := d.hh
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp only [Box.ok,Middle];omega
  · subst j;simp only [Box.area,Middle];grind
  · simp only [para,X,Y,Z,Middle];omega
  · intro q;have := q.low; have := q.high; simp only [Box.has,Middle];omega
end Poly.Edge
