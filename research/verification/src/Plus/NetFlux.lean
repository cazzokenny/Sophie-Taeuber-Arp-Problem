import Plus.NetKeep
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s : Edge} {c : Graph}
theorem edgeUp (a : s.valid) (v : V) :
    tag (s.onRay v N) + tag (s.onRay v E) + tag (s.onRay v R) =
    tag (s.a=v) + tag (s.mid v) := by
  have k : s.a=v → ¬s.mid v := fun h f => away f.1 h
  rw [←tagOr k]
  have l := a.1
  unfold Up at l
  unfold Edge.onRay Edge.port
  rcases l with h|h|h <;> simp [h,rev,eq_comm (a:=v) (b:=s.a),show tag False=0 by simp [tag]]

theorem Placed.site (g : Placed p c) (v : V) :
    tag (active p c.wall v)=tag (v∈c.nodes) + tot c.edges (fun s => tag (s.mid v)) := by
  have j : ∀s∈c.edges,∀r∈c.edges,s.mid v → r.mid v → s=r :=
    fun _ m r n k h => g.separate _ m _ n _ r.dir k (.inr ⟨h,.inl rfl⟩)
  rw [once g.ne _ j,←tagOr (by rintro m ⟨_,n,f⟩;exact (g.openSeg _ n _ f).2 m)]
  apply congrArg tag;apply propext
  constructor
  · rintro ⟨f,_,s,n,(⟨rfl,_⟩|⟨rfl,_⟩)|⟨k,_⟩⟩
    · exact .inl ((g.ends _ n).1.mp f)
    · exact .inl ((g.ends _ n).2.mp f)
    exact .inr ⟨_,n,k⟩
  rintro (m|⟨s,n,h⟩)
  · obtain ⟨_,_,_,w,_⟩ := g.reduced _ m;exact ⟨g.core _ m,_,w⟩
  exact ⟨(g.openSeg _ n _ h).1,s.dir,s,n,.inr ⟨h,.inl rfl⟩⟩

theorem Placed.point (g : Placed p c) (v : V) :
    flux p c.wall v=tot c.edges (fun s => tag (s.a=v))-tag (v∈c.nodes) := by
  have j (d : D) : tag (c.wall v d)=tot c.edges (fun s => tag (s.onRay v d)) :=
    (once g.ne _ (fun _ m _ n => g.simple _ m _ n _ _)).symm
  have e := changeTot (l:=c.edges) (fun s m => edgeUp (g.ok s m) v)
  rw [addTot,addTot,addTot] at e
  rw [flux,j,j,j,g.site];omega

def Graph.supports (c : Graph) := c.nodes ++ c.edges.map Edge.a
def Graph.covered (c : Graph) (l : List V) := ∀v∈c.supports,v∈l
def Graph.cost (c : Graph) : Int := (c.edges.length:Int) - c.nodes.length
theorem Placed.summed (g : Placed p c) {l : List V} (n : l.Nodup) (h : c.covered l) :
    tot l (flux p c.wall)=c.cost := by
  have e : ∀s∈c.edges,s.a∈l := fun s m => h _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,m,rfl⟩))
  have u : ∀v∈c.nodes,v∈l := fun v m => h _ (List.mem_append_left _ m)
  rw [changeTot (f:=flux p c.wall) (fun v _ => g.point v),subTot,deltaSum n Edge.a e]
  have b := deltaSum n (fun v : V => v) u
  have k : tot l (fun v => tag (v∈c.nodes))=c.nodes.length := by
    rw [←b];apply changeTot;intro v _
    rw [once g.nv _ (by grind)];simp
  rw [k];rfl

variable {ps : List Box} {cs : List Graph}
theorem integrate (g : Division p ps) (l : List V) (n : l.Nodup)
    (h : ∀v∈low p :: ps.map low,v∈l) :
    (ps.length:Int)=1+tot l (flux p (cuts p ps)) := by
  have x := changeTot (l:=l) (fun v _ => balance g v)
  rw [deltaSum n low (fun q m => h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,m,rfl⟩))),
    addTot,delta n,yes (h _ List.mem_cons_self)] at x
  exact x

theorem componentCount (g : Division p ps) (b : Placed p c) (w : cuts p ps=c.wall) :
    (ps.length:Int)=1+c.cost := by
  obtain ⟨l,n,h⟩ := support ((low p :: ps.map low) ++ c.supports)
  rw [integrate g l n (fun v m => h _ (List.mem_append_left _ m)),w,
      b.summed n (fun v m => h _ (List.mem_append_right _ m))]

theorem regionCount (a : Atlas p ps cs) :
    (ps.length:Int)=1+tot cs Graph.cost := by
  obtain ⟨l,n,h⟩ := support ((low p :: ps.map low) ++ cs.flatMap Graph.supports)
  rw [integrate a.toDivision l n (fun v m => h _ (List.mem_append_left _ m)),
      changeTot (f:=flux p (cuts p ps)) (fun v _ => a.splitFlux v),swapTot]
  congr 1
  apply changeTot
  intro c m
  exact (a.placed _ m).summed n (fun v k => h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,m,k⟩)))

end Net45
