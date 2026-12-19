import Plus.WeaveEnds
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Weave
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}

/-- Only deep endpoints can join segments. -/
def Stable (s : Int) (ps : List Box) (U : V → Prop) :=
  ∀e,MaxEdge s ps e → Deep (hex s) e.a → Deep (hex s) e.b → (U e.a ↔ U e.b)

def Same (s : Int) (ps : List Box) (v w : V) :=
  ∀U,Stable s ps U → (U v ↔ U w)

theorem same (v : V) : Same s ps v v := fun _ _ => Iff.rfl

theorem Same.sym (h : Same s ps v w) : Same s ps w v :=
  fun _ m => (h _ m).symm

theorem Same.next (h : Same s ps v w) (f : Same s ps w x) : Same s ps v x :=
  fun _ m => (h _ m).trans (f _ m)

def Member (s : Int) (ps : List Box) (v x : V) := Node s ps x ∧ Same s ps v x
def Attached (s : Int) (ps : List Box) (v : V) (e : Net45.Edge) :=
  MaxEdge s ps e ∧ (Member s ps v e.a ∨ Member s ps v e.b)

theorem tie (a : MaxEdge s ps e) (l : Deep (hex s) e.a) (r : Deep (hex s) e.b) :
    Same s ps e.a e.b := fun _ m => m e a l r

theorem Attached.ends (a : Attached s ps v e) :
    (Deep (hex s) e.a ↔ Member s ps v e.a) ∧ (Deep (hex s) e.b ↔ Member s ps v e.b) := by
  refine ⟨⟨fun l => ?_,fun m => m.1.1⟩,⟨fun r => ?_,fun m => m.1.1⟩⟩
  · rcases a.2 with h|h
    · exact h
    exact ⟨⟨l,a.1.2.2.resolve_left (fun k => k l)⟩,h.2.next (tie a.1 l h.1.1).sym⟩
  rcases a.2 with h|h
  · exact ⟨⟨r,a.1.2.1.2.resolve_left (fun k => k r)⟩,h.2.next (tie a.1 h.1.1 r)⟩
  exact h

theorem Attached.port (a : Attached s ps v e) (h : Deep (hex s) x)
    (k : e.port x d) : Member s ps v x := by
  rcases k with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact a.ends.1.mp h
  exact a.ends.2.mp h

theorem Attached.agree (a : Attached s ps v e) (b : Attached s ps w e) : Same s ps v w := by
  rcases b.2 with l|r
  · exact (a.ends.1.mp l.1.1).2.next l.2.sym
  exact (a.ends.2.mp r.1.1).2.next r.2.sym

theorem Same.members (h : Same s ps v w) : Member s ps v = Member s ps w := by
  funext x;apply propext
  exact ⟨fun t => ⟨t.1,h.sym.next t.2⟩,fun t => ⟨t.1,h.next t.2⟩⟩

theorem Same.edges (h : Same s ps v w) : Attached s ps v = Attached s ps w := by
  funext e;unfold Attached;rw [h.members]

/-- The finite rectangle is only used as a domain of enumeration. -/
def axis (s : Int) := (List.range ((2*s).toNat+1)).map (fun i : Nat => (i:Int)-s)
def sites (s : Int) : List V :=
  (axis s).flatMap (fun x => (axis s).map (fun y => ⟨x,y⟩))
def candidates (s : Int) : List Net45.Edge := (sites s).flatMap (fun v =>
  (sites s).flatMap (fun w => dirs.map (fun d => ⟨v,w,d⟩)))

theorem axisMem {i : Int} (l : -s≤i) (h : i≤s) : i∈axis s :=
  List.mem_map.mpr ⟨(i+s).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem siteMem (a : touch (hex s) v) : v∈sites s := by
  simp only [touch,hex] at a
  exact List.mem_flatMap.mpr ⟨v.x,axisMem (by omega) (by omega),
    List.mem_map.mpr ⟨v.y,axisMem (by omega) (by omega),rfl⟩⟩

theorem nodeMem (a : Node s ps v) : v∈sites s := by
  apply siteMem;have := a.1;simp only [touch,hex,Deep] at *;omega

theorem edgeMem (g : Division (hex s) ps) (a : MaxEdge s ps e) : e∈candidates s := by
  obtain ⟨l,r⟩ := edgeTouch g a
  exact List.mem_flatMap.mpr ⟨e.a,siteMem l,List.mem_flatMap.mpr ⟨e.b,siteMem r,
    List.mem_map.mpr ⟨e.dir,allD e.dir,rfl⟩⟩⟩

variable {α : Type}
open Classical in
noncomputable def collect (l : List α) (P : α → Prop) :=
  (Classical.choose (support l)).filter (fun a => decide (P a ∧ a∈l))

theorem collectNodup (l : List α) (P : α → Prop) : (collect l P).Nodup := by
  classical
  exact (Classical.choose_spec (support l)).1.filter _

theorem collected {P : α → Prop} {l : List α} (h : ∀a,P a → a∈l) (x : α) :
    x∈collect l P ↔ P x := by
  classical
  simp only [collect,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun t => t.2.1,fun t => ⟨(Classical.choose_spec (support l)).2 x (h x t),t,h x t⟩⟩

noncomputable def graph (s : Int) (ps : List Box) (v : V) : Graph :=
  ⟨collect (sites s) (Member s ps v),collect (candidates s) (Attached s ps v)⟩
theorem graphNodes : x∈(graph s ps v).nodes ↔ Member s ps v x :=
  collected (fun _ h => nodeMem h.1) _

theorem graphEdges (g : Division (hex s) ps) :
    e∈(graph s ps v).edges ↔ Attached s ps v e :=
  collected (fun _ h => edgeMem g h.1) _

theorem Same.graphEq (h : Same s ps v w) : graph s ps v=graph s ps w := by
  unfold graph;rw [h.members,h.edges]

end Weave
