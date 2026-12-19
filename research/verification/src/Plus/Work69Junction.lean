import Plus.Work69Inside
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem uniqueEntry (u : sideAt p v d) (t : sideAt p v i) : d=i := by
  cases d <;> cases i <;> first | rfl | (exfalso;simp only [sideAt,Box.has,A,B,nxt,rev] at u t;omega)

theorem entry (a : p.ok) (u : touch p v) (w : ¬Deep p v) : ∃d,sideAt p v d := by
  apply Classical.byContradiction;intro h
  have f (d : D) : ¬sideAt p v d := fun y => h ⟨d,y⟩
  have h1 := f E;have h2 := f N;have h3 := f L;have h4 := f W;have h5 := f S;have h6 := f R
  simp only [sideAt,touch,Deep,Box.ok,Box.has,V.z,A,B,nxt,rev] at a u w h1 h2 h3 h4 h5 h6
  omega

theorem takeSide (a : Atlas (hex s) ps [c]) (h : v∈c.nodes) (m : p∈ps) :
    tot dirs (fun d => tag (sideAt p v d)) = tag (touch p v) := by
  rw [once ds _ (fun _ _ _ _ => uniqueEntry)]
  apply congrArg tag;apply propext
  constructor
  · rintro ⟨d,_,f⟩;exact atEnd d f.1
  intro u
  have w : ¬Deep p v := by
    intro f
    obtain ⟨d,_,_,t,_⟩ := (a.placed _ List.mem_cons_self).reduced _ h
    exact (a.part List.mem_cons_self t).2 ⟨_,m,allGates f d⟩
  obtain ⟨d,f⟩ := entry (a.ok _ m) u w
  exact ⟨d,allD _,f⟩

theorem oneSide (a : Atlas (hex s) ps [c]) (h : v∈c.nodes) (d : D) :
    tot ps (fun p => tag (sideAt p v d))=tag (c.wall v d) := by
  have g := a.toDivision
  rw [once g.nodup _ (fun _ i _ j b e => g.one i j b.1 e.1)]
  apply congrArg tag;apply propext
  have z := allGates ((a.placed _ List.mem_cons_self).core v h) d
  constructor
  · rintro ⟨p,m,f⟩
    apply ray a
    refine ⟨z,?_⟩
    rintro ⟨q,n,t⟩
    have b := g.one m n f.1 t.1
    exact f.2 (b.symm ▸ t.2)
  intro u
  obtain ⟨p,m,f⟩ := g.get z.1
  exact ⟨p,m,f,fun b => (a.part List.mem_cons_self u).2 ⟨_,m,f,b⟩⟩

noncomputable def valence (ps : List Box) (v : V) :=
  tot ps (fun p => tag (touch p v))

theorem sectors (a : Atlas (hex s) ps [c]) (h : v∈c.nodes) :
    valence ps v=c.deg v ∧ 3≤valence ps v ∧ valence ps v≤6 := by
  have g := a.placed _ List.mem_cons_self
  have y : valence ps v=c.deg v := by
    rw [valence,changeTot (fun p m => (takeSide a h m).symm),swapTot,
      changeTot (fun d _ => oneSide a h d),Net45.degree g h]
  rw [y]
  refine ⟨rfl,leastDegree g h,?_⟩
  rw [Net45.degree g h]
  exact Int.le_trans (minTot (k:=fun _ => 1) (fun d _ => (boundsTag _).2))
    (by rw [oneTot];decide)
#print axioms sectors

end Dual69
