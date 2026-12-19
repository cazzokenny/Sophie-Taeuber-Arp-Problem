import Plus.NetFaces
import Plus.RayRegion
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}
variable {ps qs : List Box} {F : Gates}

structure Division (p : Box) (ps : List Box) : Prop where
  valid : p.ok
  ok : ∀ q∈ps,q.ok
  cover : Covers p ps

def gate (ps : List Box) : Gates := fun v d => ∃ q∈ps,both q v d
def Joins (ps qs : List Box) := ∀ q∈ps,∃ h∈qs,Under q h
def Deep (p : Box) (v : V) := p.a<v.x ∧ v.x<p.b ∧ p.c<v.y ∧ v.y<p.d ∧ p.e<v.z ∧ v.z<p.f

theorem Division.sub (g : Division p ps) (m : q∈ps) : Under q p := by
  apply Junction.coordinates (g.ok _ m)
  intro t a
  have x := within m a
  rw [g.cover] at x;unfold Box.ind at x;grind

theorem Division.get (g : Division p ps) (b : p.has t) : ∃ q∈ps, q.has t := by
  apply draw;rw [g.cover,Box.ind,if_pos b];decide

theorem Division.one (g : Division p ps) (m : q∈ps) (n : h∈ps) (a : q.has t) (b : h.has t) : q=h := by
  by_cases f : q=h
  · exact f
  have x := either m n f a b
  rw [g.cover] at x;unfold Box.ind at x;grind

theorem Division.nodup (g : Division p ps) : ps.Nodup := by
  have k : ∀ t,mass t ps≤1 := by intro t;rw [g.cover];unfold Box.ind;grind
  have f := g.ok
  clear g
  induction ps with
  | nil => simp
  | cons q qs ih =>
    rw [List.forall_mem_cons] at f
    have x := k (pin q)
    rw [mass,Box.ind,if_pos (pinned f.1)] at x
    apply List.nodup_cons.mpr
    refine ⟨fun m => ?_,ih (fun t => ?_) f.2⟩
    · have := within m (pinned f.1);omega
    have t' := k t;rw [mass] at t';unfold Box.ind at t';grind

theorem deep3 (a : both p v d) (b : both p v (nxt d)) (c : both p v (nxt (nxt d))) : Deep p v := by
  cases d <;> simp only [both,Deep,Box.has,A,B,V.z,nxt,rev] at * <;> omega

theorem allGates (f : Deep p v) (d : D) : both p v d := by
  cases d <;> simp only [both,Deep,Box.has,A,B,V.z,nxt,rev] at * <;> omega

theorem Division.cap (g : Division p ps) (a : gate ps v d) : both p v d := by
  obtain ⟨_,m,b,c⟩ := a
  exact ⟨below (g.sub m) b,below (g.sub m) c⟩

theorem Division.localGate (g : Division p ps) : Local (gate ps) := by
  constructor
  · rintro v d ⟨q,m,w⟩
    refine ⟨q,m,?_⟩
    rw [both,(atOther v d).1,(atOther v d).2]
    exact w.symm
  rintro v d ⟨q,m,a⟩ ⟨r,n,b⟩ ⟨s,o,c⟩ j
  have y := c.2;have z := b.2
  rw [adjacent] at y z
  have := g.one n o b.1 y
  subst s
  have := g.one m n a.1 z
  subst r
  exact ⟨q,m,allGates (deep3 a b c) j⟩

theorem Division.closed (g : Division p ps) (m : q∈ps) : Shut (gate ps) q := by
  rintro v d ⟨r,n,t,w⟩ x
  have := g.one m n x t
  subst r;exact w

theorem finiteMap {α β : Type} {r : α → β → Prop} {as : List α}
    (h : ∀ a∈as,∃ b,r a b) :
    ∃ bs : List β, bs.Nodup ∧ (∀ a∈as,∃ b∈bs,r a b) ∧ ∀ b∈bs,∃ a∈as,r a b := by
  classical
  induction as with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨b,d⟩ := h.1
    obtain ⟨bs,n,f,k⟩ := ih h.2
    by_cases z : b∈bs
    · refine ⟨bs,n,List.forall_mem_cons.mpr ⟨⟨b,z,d⟩,f⟩,?_⟩
      intro c m
      obtain ⟨u,t,g⟩ := k _ m
      exact ⟨u,List.mem_cons_of_mem _ t,g⟩
    refine ⟨b::bs,List.nodup_cons.mpr ⟨z,n⟩,?_,?_⟩
    · rw [List.forall_mem_cons]
      refine ⟨⟨_,List.mem_cons_self,d⟩,?_⟩
      intro c m
      obtain ⟨u,t,g⟩ := f _ m
      exact ⟨u,List.mem_cons_of_mem _ t,g⟩
    rw [List.forall_mem_cons]
    refine ⟨⟨_,List.mem_cons_self,d⟩,?_⟩
    intro c m
    obtain ⟨u,t,g⟩ := k _ m
    exact ⟨u,List.mem_cons_of_mem _ t,g⟩

theorem facesMass (a : qs.Nodup) (b : ∀ q∈qs,Face F p q) (t : Cell) :
    mass t qs≤1 := by
  induction qs with
  | nil => simp [mass]
  | cons q l ih =>
    rw [List.nodup_cons] at a
    rw [List.forall_mem_cons] at b
    have w := ih a.2 b.2
    by_cases k : q.has t
    · have z : mass t l≤0 := by
        by_cases h : 0<mass t l
        · obtain ⟨r,m,c⟩ := draw h
          have := disjoint b.1 (b.2 _ m) c k
          subst r;exact (a.1 m).elim
        omega
      rw [mass,Box.ind,if_pos k];omega
    rw [mass,Box.ind,if_neg k];omega

/-- Open additional contacts subject to the local six-ray condition.
    The resulting cells group into tight convex strip polygons. -/
theorem coarsen (g : Division p ps) (l : Local F)
    (k : ∀ v d, F v d → both p v d) (keep : ∀ v d,gate ps v d → F v d) :
    ∃ qs, Division p qs ∧ Joins ps qs ∧ gate qs=F := by
  have x : ∀ q∈ps, ∃ r,Face F p r ∧ Under q r := by
    intro q m
    have t := pinned (g.ok _ m)
    obtain ⟨r,h,u⟩ := enclosing l k (below (g.sub m) t)
    exact ⟨r,h,contain l (g.ok _ m) (fun v d a => keep v d ⟨q,m,a⟩) h.2 t u⟩
  obtain ⟨qs,n,a,b⟩ := finiteMap x
  have y : ∀ q∈qs,Face F p q := by
    intro q m;obtain ⟨_,_,w,_⟩ := b _ m;exact w
  have j : Joins ps qs := by
    intro q m;obtain ⟨r,u,_,v⟩ := a _ m;exact ⟨r,u,v⟩
  have z : ∀ t,p.has t → ∃ q∈qs,q.has t := by
    intro t h
    obtain ⟨u,i,w⟩ := g.get h
    obtain ⟨v,o,e⟩ := j u i
    exact ⟨v,o,below e w⟩
  refine ⟨qs,⟨g.valid,fun q m => (y q m).1.ok,?_⟩,j,?_⟩
  · intro t
    have w := facesMass n y t
    by_cases i : p.has t
    · obtain ⟨_,u,v⟩ := z t i
      have := within u v;rw [Box.ind,if_pos i];omega
    have := massPos qs t
    rw [Box.ind,if_neg i]
    by_cases h : 0<mass t qs
    · obtain ⟨_,u,v⟩ := draw h
      exact False.elim (i (below (y _ u).1.sub v))
    omega
  funext v d;apply propext
  constructor
  · rintro ⟨_,m,h⟩;exact (y _ m).1.pass _ _ h
  intro e
  obtain ⟨q,m,h⟩ := z _ (k v d e).1
  exact ⟨q,m,h,(y q m).2 _ _ e h⟩
end Net45
