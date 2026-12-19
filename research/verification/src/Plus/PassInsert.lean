import Plus.PassMatch
open Poly Poly.Edge Contact Fork
open Two20
open Rail20
namespace Path20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w : Int} {ps : List Box} {q C D : Box}

variable (H : Data p s k ps C D)
include H

/-- Reference coordinate at middle rank i, measured relative to i.
The parameter a is the start of the physical interval and b its rank. -/
def offset (k a b i : Int) := if i<b then 0 else if i<b+k then a-b else -k

omit H in
theorem readGate {F G : Int → Int} (h : Gate s k a F G)
    (u : ∀ t j,Slot s G t j → Reg p s (j-t)) (v : Slot s F i x) :
    Reg p s (x-i-offset k a (F a) i) := by
  have f := h.bounds;have g := h.pos;have m := v.valid h.big
  have r := h.left;have w := h.right
  unfold offset
  split
  next b =>
    obtain ⟨j,c⟩ := h.small.existsSlot m.1 (by omega) (by omega)
    have a := h.survives c;rw [skip,if_pos b] at a
    rw [h.big.unique v a,Int.sub_zero];exact u i j c
  next b =>
    split
    next d =>
      have e := h.big.unique v (h.removed (by omega) d)
      rw [show x-i-(a-F a)=0 by omega];exact (regularSides p s (by omega)).1
    next d =>
      obtain ⟨j,c⟩ := h.small.existsSlot (i:=i-k) (by omega) (by omega) (by omega)
      have z := h.survives c
      rw [skip,if_neg (by omega),show i-k+k=i by omega] at z
      have e := h.big.unique v z
      rw [show x-i- -k=j-(i-k) by omega];exact u _ _ c

omit H in
theorem negated (a : Reg p s k) : Reg p s (-k) :=
  (O.neg a).change (by rw [Rat.intCast_neg];grind)

omit H in
theorem onlyAdjacent (d : 0<k) (u : ¬Reg p s k) (m : 0≤a) (v : a<b) (r : b≤s)
    (f : ∀ i,0≤i → i<s+k → Reg p s (offset k x a i-offset k z b i)) :
    a+k=b := by
  have j := f (a+k) (by omega) (by omega)
  rw [offset,if_neg (by omega),if_neg (by omega)] at j
  by_cases e : a+k<b
  · rw [offset,if_pos e,Int.sub_zero] at j;exact False.elim (u (negative j))
  by_cases l : a+k=b
  · exact l
  have n := f a m (by omega)
  have w := f b (by omega) (by omega)
  rw [offset,if_neg (by omega),if_pos (by omega),offset,if_pos v,Int.sub_zero] at n
  rw [offset,if_neg (by omega),if_pos (by omega),offset,if_neg (by omega),if_pos (by omega)] at w
  rw [offset,if_neg (by omega),if_pos (by omega)] at j
  apply False.elim;apply u
  rw [show k=(x-a-(z-b))-(x-a)-(-k-(z-b)) by omega]
  exact diff (diff w n) j

def beforeC (ps : List Box) (s : Int) (C : Box) := low ps s C.d C.a
def beforeD (ps : List Box) (s k : Int) (D : Box) := high ps s D.c (D.b-k)

theorem inserting (d : C.d<D.c) :
    beforeC ps s C=beforeD ps s k D ∨ beforeC ps s C+k=beforeD ps s k D ∨
    beforeD ps s k D+k=beforeC ps s C := by
  have h := bounds H;have u := H.cap.pos
  obtain ⟨o,v,_⟩ := regular H
  obtain ⟨f,g⟩ := thresholds H (by omega)
  obtain ⟨a,w⟩ := nearTop H (a:=D.c) (by omega) (by omega) (by omega) (by omega) v
  obtain ⟨b,t⟩ := nearBase H (a:=C.d) (by omega) (by omega) (by omega) (by omega) o
  obtain ⟨c,l⟩ := between H (by omega) d (by omega) (by intro n i j;omega) o v
  obtain ⟨p1,p2,p3⟩ := f.bounds;obtain ⟨q1,q2,q3⟩ := g.bounds
  have j (i : Int) (r : 0≤i) (m : i<s+k) :
      Reg p s (offset k C.a (high ps s C.d C.a) i-offset k (D.b-k) (low ps s D.c (D.b-k)) i) := by
    obtain ⟨x,z,e,n,_,_,y⟩ := l i r (by omega)
    have u := readGate f (p:=p) (fun i x e => (t _ _ e).2.2) e
    have v := readGate g (p:=p) (fun i x e => by
      rw [show x-i= -(i-x) by omega];exact negated (w _ _ e).2.2) n
    let o1 := offset k C.a (high ps s C.d C.a) i
    let o2 := offset k (D.b-k) (low ps s D.c (D.b-k)) i
    change Reg p s (o1-o2)
    rw [show o1-o2=(z-i-o2)-(x-i-o1)-(z-x) by omega]
    exact diff (diff v u) y
  unfold beforeC beforeD
  have ca := f.eq C.a f.left (by have := f.right;omega)
  have da := g.eq (D.b-k) g.left (by have := g.right;omega)
  unfold clip at ca da
  by_cases m : high ps s C.d C.a<low ps s D.c (D.b-k)
  · have := onlyAdjacent u (pole H) p1 m (by omega) j;omega
  by_cases n : low ps s D.c (D.b-k)<high ps s C.d C.a
  · have := onlyAdjacent (x:=D.b-k) (z:=C.a) u (pole H) q1 n (by omega) (by
      intro i v e
      have z := negated (j i v e)
      rw [Int.neg_sub] at z;exact z)
    omega
  omega
end Path20
