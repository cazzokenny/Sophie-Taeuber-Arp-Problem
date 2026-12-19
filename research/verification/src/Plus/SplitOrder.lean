import Plus.SplitTwin
import Plus.SplitArms
open Contact Rect
namespace Split20
set_option maxHeartbeats 2500000
variable {x y z a b c S t w h : Rat} {xs ys : List Box} {n m : Nat}
open Two20
variable {p q k : Nat}

variable {i : choices m}

/-- Bounding spans of the completed central pieces, without deciding
in advance which side will be matched to which. -/
def unequal (e d : Box) := ¬Mate20.samePair e.w e.h d.w d.h

theorem fromColumns (l : xs.Pairwise (fun e d => e.w≠d.w ∨ e.h≠d.h))
    (r : ys.Pairwise (fun e d => e.w≠d.w ∨ e.h≠d.h))
    (f : ∀ e d,e∈xs → d∈ys → e.w≠d.w) :
    (join S xs ys).Pairwise (fun e d => e.w≠d.w ∨ e.h≠d.h) := by
  rw [join,List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨l.imp ?_,r.imp ?_,?_⟩
  · intro e d h;simp only [reflectY,Box.w,Box.h] at *;grind
  · intro e d h;simp only [reflectX,Box.w,Box.h] at *;grind
  intro e u d v
  obtain ⟨e1,v1,rfl⟩ := List.mem_map.mp u
  obtain ⟨d1,w1,rfl⟩ := List.mem_map.mp v
  have := f _ _ v1 w1
  left;simp only [reflectY,reflectX,Box.w] at *;grind

theorem poles (r : p=3*m+2) (l : 3≤m) (o : m%2=1) (hq : Poly.IsPrime (p+2))
    (H : Built p i xs ys) :
    ∀ e∈join (side p) xs ys,¬O (p+2) e.w ∧ tiny (p+2) e.h := by
  have u := ranges o i
  intro e h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨e1,v1,rfl⟩ := List.mem_map.mp h
    have z := (H.first.orient r l hq (by omega)).1 (firstPole r l hq (by omega) (by omega)) e1 v1
    exact ⟨z.1,z.2.change (by simp only [reflectY,Box.h];grind)⟩
  obtain ⟨d1,w1,rfl⟩ := List.mem_map.mp h
  have z := (H.second.orient r l hq (by omega)).1 (firstPole r l hq (by omega) (by omega)) d1 w1
  exact ⟨fun g => z.1 (g.change (by simp only [reflectX,Box.w];grind)),z.2⟩

theorem distinctMiddle (r : p=3*m+2) (l : 3≤m) (o : m%2=1) (hq : Poly.IsPrime (p+2))
    (H : Built p i xs ys) : (join (side p) xs ys).Pairwise unequal := by
  have g := fromColumns (S:=side p) (H.first.distinct (by decide)) (H.second.distinct (by decide))
    (across r l o H)
  apply List.Pairwise.imp_of_mem _ g
  intro e d he hd v h
  rcases h with u|u
  · exact False.elim (by grind)
  exact (poles r l o hq H _ he).1 ((poles r l o hq H _ hd).2.reg.change u.1.symm)

def physical (p m : Nat) (e : Box) : Rat × Rat := ((3*m:Nat)*e.w,(p:Rat)*e.h)

theorem armRegular (r : p=3*m+2) (hq : Poly.IsPrime (p+2)) (z : Square m xs) (e : Box) (u : e∈xs) :
    O (p+2) (physical p m e).1 ∧ O (p+2) (physical p m e).2 :=
  ⟨(O.natural _ _).mul (z.flip.punit (List.mem_map_of_mem u) hq (by omega)).1,
   (O.natural _ _).mul (z.punit u hq (by omega)).1⟩

theorem noCross (r : p=3*m+2) (l : 3≤m) (o : m%2=1) (hq : Poly.IsPrime (p+2))
    (H : Built p i xs ys) {ts : List Box} (z : Square m ts) :
    ∀ e∈join (side p) xs ys,∀ d∈ts,
      ¬Mate20.samePair e.w e.h (physical p m d).1 (physical p m d).2 := by
  intro e u d v h
  have w := (poles r l o hq H _ u).1
  have t := armRegular r hq z d v
  rcases h with h|h
  · exact w (t.1.change h.1.symm)
  exact w (t.2.change h.1.symm)
end Split20
