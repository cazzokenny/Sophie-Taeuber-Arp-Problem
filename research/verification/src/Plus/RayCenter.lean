import Plus.RaySeparator
open Poly Junction Peel Few
namespace HalfNet
open D
set_option maxHeartbeats 2200000
variable {s : Int} {k : Nat} {ps : List Box} {v w : V} {p : Box} {d : D}

theorem hexMesh (h : Dissection s k ps) (l : k≤4) : Mesh s true ps := by
  have g := whole h
  refine ⟨by rw [h.count];omega,h.side,h.valid,?_,?_,?_,?_⟩
  · intro p m
    exact coordinates (h.valid p m) (subset g m)
  · intro p x q y n
    have a : ∀ t,p.has t → ¬q.has t := by
      intro t u w
      have := either x y n u w
      rw [h.covers] at this;unfold Box.ind at this;grind
    have := Few.separate (h.valid _ x) (h.valid _ y) a
    unfold Few.Before at this;unfold split;omega
  · intro t a
    apply draw;rw [h.covers];unfold Box.ind;rw [if_pos (show (hex s).has t from a)];decide
  intro sz p m u e
  have f := g.areas p m
  unfold weight at f
  rw [show k=4 by have := h.count;omega,e] at f
  norm_cast at f
  have z := Int.mul_pos h.side h.side
  by_cases x : 0<u
  · exact Few.notSquare h.side x (by grind)
  by_cases y : u=0
  · subst u;grind
  exact Few.notSquare h.side (show 0< -u by omega) (by grind)

def origin : V := ⟨0,0⟩
theorem aroundOrigin (b : Mesh s true ps) (x : p∈ps) (a : p.has (A origin E))
    (none : ∀ d, ¬ray ps origin d) :
    p.a<0 ∧ 0<p.b ∧ p.c<0 ∧ 0<p.d ∧ p.e<0 ∧ 0<p.f := by
  have propagate (d : D) (m : p.has (A origin d)) : p.has (A origin (nxt d)) := by
    obtain ⟨q,l,h,t⟩ := notRay (none (nxt d))
    rw [adjacent] at t
    rwa [unique b x l m t]
  have e := propagate E a
  have t := propagate N e
  have w := propagate D.L t
  simp only [A,origin,nxt,Box.has] at a e t w;omega

theorem innerEdge (b : Mesh s true ps) (x : p∈ps)
    (a : p.a<0 ∧ 0<p.b ∧ p.c<0 ∧ 0<p.d ∧ p.e<0 ∧ 0<p.f)
    (f : p≠hex s) : ∃ v d,deep s true v ∧ ray ps v d := by
  let r := min (min (-p.a) p.b) (min (min (-p.c) p.d) (min (-p.e) p.f))
  have h := b.inside p x
  simp only [withinWin] at h
  have le : 0<r ∧ -s< -r ∧ r<s ∧ p.a≤ -r ∧ r≤p.b ∧ p.c≤ -r ∧ r≤p.d ∧
      p.e≤ -r ∧ r≤p.f := by
    have : p.a≠ -s ∨ p.b≠s ∨ p.c≠ -s ∨ p.d≠s ∨ p.e≠ -s ∨ p.f≠s := by
      cases p;unfold hex at f;simp only [ne_eq,Box.mk.injEq] at *;grind
    unfold r;omega
  have casesR : r=p.b ∨ -r=p.a ∨ r=p.d ∨ -r=p.c ∨ r=p.f ∨ -r=p.e := by
    unfold r;omega
  rcases casesR with z|z|z|z|z|z
  · exact ⟨⟨r,-r⟩,N,by simp only [deep,V.z];omega,seam b x (by left;simp only [A,B,nxt,rev,Box.has];omega)⟩
  · exact ⟨⟨-r,r⟩,S,by simp only [deep,V.z];omega,seam b x (by left;simp only [A,B,nxt,rev,Box.has];omega)⟩
  · exact ⟨⟨-r,r⟩,E,by simp only [deep,V.z];omega,seam b x (by right;simp only [A,B,nxt,rev,Box.has];omega)⟩
  · exact ⟨⟨r,-r⟩,W,by simp only [deep,V.z];omega,seam b x (by right;simp only [A,B,nxt,rev,Box.has];omega)⟩
  · exact ⟨⟨r,0⟩,D.L,by simp only [deep,V.z];omega,seam b x (by left;simp only [A,B,nxt,rev,Box.has];omega)⟩
  exact ⟨⟨-r,0⟩,D.R,by simp only [deep,V.z];omega,seam b x (by left;simp only [A,B,nxt,rev,Box.has];omega)⟩

theorem internalRay (h : Dissection s k ps) (l : k≤4) :
    ∃ v d, deep s true v ∧ ray ps v d := by
  have b := hexMesh h l
  have a : deep s true origin := by have := h.side;simp only [deep,origin,V.z];omega
  by_cases y : ∃ d,ray ps origin d
  · obtain ⟨d,m⟩ := y;exact ⟨_,_,a,m⟩
  obtain ⟨p,u,w⟩ := b.cover _ (inWinBoth a E).1
  apply innerEdge b u (aroundOrigin b u w (fun d t => y ⟨d,t⟩))
  intro e
  have m := (whole h).areas p u
  rw [e] at m
  simp only [weight,hex,Box.area] at m
  have := Int.mul_pos h.side h.side
  have : (k:Int)=1 := Int.eq_of_mul_eq_mul_right (show 6*s^2≠0 by grind) (by grind)
  have := h.nontrivial;omega
end HalfNet
