import Plus.WeaveSites
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Weave
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}

theorem origin (a : Node s ps v) : v∈(graph s ps v).nodes := graphNodes.mpr ⟨a,same _⟩

theorem belongs (g : Division (hex s) ps) (a : x∈(graph s ps v).nodes)
    (h : MaxEdge s ps e) (t : e.onRay x d) : e∈(graph s ps v).edges := by
  have m := graphNodes.mp a
  refine (graphEdges g).mpr ⟨h,?_⟩
  rcases atNode h m.1 t with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact .inl m
  exact .inr m

theorem actual (g : Division (hex s) ps) (h : (graph s ps v).wall x d) :
    cuts (hex s) ps x d := by
  obtain ⟨e,i,t⟩ := h
  exact ((graphEdges g).mp i).1.cut g t

theorem allRays (g : Division (hex s) ps) (a : x∈(graph s ps v).nodes)
    (f : cuts (hex s) ps x d) : (graph s ps v).wall x d := by
  obtain ⟨e,h,t⟩ := coverRay g f
  exact ⟨e,belongs g a h t,t⟩

theorem connected (g : Division (hex s) ps) (v : V) : (graph s ps v).connected := by
  intro U l r
  obtain ⟨a,m,i⟩ := l
  obtain ⟨b,n,j⟩ := r
  apply Classical.byContradiction;intro no
  have cross (e : Net45.Edge) (t : e∈(graph s ps v).edges)
      (x y : V) (p : Member s ps v x) (q : Member s ps v y) (h : e.ties x y) (z : U x) : U y :=
    Classical.byContradiction (fun y0 => no ⟨x,graphNodes.mpr p,y,graphNodes.mpr q,z,y0,fromTie h t⟩)
  have k : Stable s ps (fun x => Member s ps v x ∧ U x) := by
    intro e h l r
    constructor
    · rintro ⟨p,u⟩
      have t : Attached s ps v e := ⟨h,.inl p⟩
      have q := t.ends.2.mp r
      exact ⟨q,cross e ((graphEdges g).mpr t) _ _ p q (.inl ⟨rfl,rfl⟩) u⟩
    rintro ⟨p,u⟩
    have t : Attached s ps v e := ⟨h,.inr p⟩
    have q := t.ends.1.mp l
    exact ⟨q,cross e ((graphEdges g).mpr t) _ _ p q (.inr ⟨rfl,rfl⟩) u⟩
  have p := graphNodes.mp m
  have f := p.2.sym.next (graphNodes.mp n).2
  exact j ((f _ k).mp ⟨p,i⟩).2

theorem place (g : Division (hex s) ps) (a : Node s ps v) :
    Placed (hex s) (graph s ps v) := by
  have good (e : Net45.Edge) (m : e∈(graph s ps v).edges) := ((graphEdges g).mp m).1
  refine ⟨collectNodup _ _,collectNodup _ _,fun _ m => (graphNodes.mp m).1.1,
    fun _ m => (good _ m).valid,?_,?_,?_,?_,?_,?_,?_,connected g v⟩
  · intro e m
    rw [graphNodes,graphNodes]
    exact ((graphEdges g).mp m).ends
  · intro e m
    rw [graphNodes,graphNodes]
    exact ((graphEdges g).mp m).2
  · intro e m x h
    have j := (good _ m).mid h
    exact ⟨Classical.byContradiction (fun l => j (.inl l)),
      fun n => j (.inr (graphNodes.mp n).1.2)⟩
  · intro e m r n _ _ i j;exact sameRay g (good _ m) (good _ n) i j
  · intro e m r n _ _ i j;exact sameInner g (good _ m) (good _ n) i j
  · intro x m
    obtain ⟨i,j,k,p,q,r,f,t,u⟩ := (graphNodes.mp m).1.2
    exact ⟨i,j,k,allRays g m p,allRays g m q,allRays g m r,f,t,u⟩
  exact List.ne_nil_of_mem (origin a)

theorem commonRay (g : Division (hex s) ps) (a : (graph s ps v).wall x d)
    (b : (graph s ps w).wall x d) : Same s ps v w := by
  obtain ⟨e,m,t⟩ := a
  obtain ⟨r,n,l⟩ := b
  have p := (graphEdges g).mp m
  have q := (graphEdges g).mp n
  have h := sameRay g p.1 q.1 t l
  subst r;exact p.agree q

theorem commonSite (g : Division (hex s) ps) (u : Deep (hex s) x)
    (a : (graph s ps v).wall x d) (b : (graph s ps w).wall x i) : Same s ps v w := by
  obtain ⟨e,m,t⟩ := a
  obtain ⟨r,n,l⟩ := b
  have p := (graphEdges g).mp m
  have q := (graphEdges g).mp n
  rcases t with t|⟨t,_⟩
  · have f := p.port u t
    exact f.2.next (q.port u (atNode q.1 f.1 l)).2.sym
  have h := sameInner g p.1 q.1 t l
  subst r;exact p.agree q

#print axioms place
#print axioms commonSite

end Weave
