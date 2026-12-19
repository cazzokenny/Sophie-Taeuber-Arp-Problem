import Plus.Roster
open Poly
namespace Peel
set_option maxHeartbeats 3000000
variable {d s p t : Int} {as bs cs ds es : List Key}
theorem unionFive {a b c u v w : Box}
    (xa : Layout d a as) (xb : Layout d b bs) (xc : Layout d c cs)
    (xu : Layout d u ds) (xv : Layout d v es)
    (h : ∀ q, a.ind q + (b.ind q + (c.ind q + (u.ind q + v.ind q)))=w.ind q) :
    Layout d w (as ++ (bs ++ (cs ++ (ds ++ es)))) := by
  obtain ⟨A,hA,oA,tA⟩ := xa
  obtain ⟨B,hB,oB,tB⟩ := xb
  obtain ⟨C,hC,oC,tC⟩ := xc
  obtain ⟨D,hD,oD,tD⟩ := xu
  obtain ⟨E,hE,oE,tE⟩ := xv
  refine ⟨A++(B++(C++(D++E))),?_,?_,?_⟩
  · intro q
    simp only [Edge.massJoin,hA q,hB q,hC q,hD q,hE q,h]
  · simp only [List.forall_mem_append];exact ⟨oA,oB,oC,oD,oE⟩
  · simp only [List.map_append,tA,tB,tC,tD,tE]

theorem regions (hd : 0<d) (hp : 0<p) (ht : p<t) (ts : t<s) (hdp : p<s-d)
    (q : Cell) :
    (Box.mk (p-s) (s-d) 0 s p s).ind q +
      ((Box.mk p s (-s) 0 (p-s) (s-d)).ind q +
      ((Box.mk (-s) p (-s) (s+p-t) (-s) (p-t)).ind q +
      ((Box.mk (-s) p (-t) s (p-t) p).ind q +
      (Box.mk (s-d) s (-d) d (s-d) s).ind q))) = (hex s).ind q := by
  have := q.low;have := q.high
  simp only [Box.ind,Box.has,hex]
  by_cases 0≤q.y <;> grind (splits:=100)

theorem assemble (hd : 0<d) (hp : 0<p) (ht : p<t) (ts : t<s) (hdp : p<s-d)
    (a : Layout d (tile s (s-p) d) as) (b : Layout d (tile (s-p) s d) bs)
    (u : Layout d (tile (s+p-t) (s+p) p) ds) (c : Layout d (tile (s+p) t p) cs)
    (e : Layout d (tile d d 0) es) :
    Layout d (hex s) (as ++ (bs ++ (ds ++ (cs ++ es)))) := by
  have ha := a.flip.rot.flip.shift (p-s) s
  have hb := b.shift p (-s)
  have hu := u.flip.rot.rot.flip.shift (-s) (s+p-t)
  have hc := c.flip.rot.shift p (-t)
  have he := e.rot.rot.flip.shift (s-d) d
  rw [show move (mirror (turn (mirror (tile s (s-p) d)))) (p-s) s =
    ⟨p-s,s-d,0,s,p,s⟩ by simp only [move,mirror,turn,tile,Box.mk.injEq];omega] at ha
  rw [show move (tile (s-p) s d) p (-s)=⟨p,s,-s,0,p-s,s-d⟩ by
    simp only [move,tile,Box.mk.injEq];omega] at hb
  rw [show move (mirror (turn (turn (mirror (tile (s+p-t) (s+p) p))))) (-s) (s+p-t)=
    ⟨-s,p,-s,s+p-t,-s,p-t⟩ by simp only [move,mirror,turn,tile,Box.mk.injEq];omega] at hu
  rw [show move (turn (mirror (tile (s+p) t p))) p (-t)=
    ⟨-s,p,-t,s,p-t,p⟩ by simp only [move,mirror,turn,tile,Box.mk.injEq];omega] at hc
  rw [show move (mirror (turn (turn (tile d d 0)))) (s-d) d=⟨s-d,s,-d,d,s-d,s⟩ by
    simp only [move,mirror,turn,tile,Box.mk.injEq];omega] at he
  exact unionFive ha hb hu hc he (regions hd hp ht ts hdp)
#print axioms assemble
end Peel
