import Plus.Balance
namespace Poly.Edge
def swapZ (p : Box) : Box := ⟨p.e,p.f,-p.d,-p.c,p.a,p.b⟩
def axes (a : Nat) (p : Box) : Box := if a=0 then p else if a=1 then mirror p else swapZ p
def change (a : Nat) (t : Cell) : Cell :=
  if a=0 then t else if a=1 then
    ⟨t.y,t.x,t.z,by have := t.low;omega,by have := t.high;omega⟩
  else ⟨t.z,-t.y-1,t.x,by have := t.high;omega,by have := t.low;omega⟩

theorem transform (a : Nat) (p : Box) (t : Cell) :
    (axes a p).ind t = p.ind (change a t) := by
  unfold axes change
  split
  · rfl
  split <;> simp only [Box.ind,Box.has,mirror,swapZ] <;> grind
theorem preserve (a : Nat) (p : Box) (h : p.ok) : (axes a p).ok := by
  unfold axes;split
  · exact h
  split <;> simp only [Box.ok,mirror,swapZ] at * <;> omega
def M (a : Nat) (p : Box) := J id (axes a p)
def lengthDiff (p : Box) := J (fun _ => 1) p

theorem moments {s : Int} {ps} (hs : 0<s) (ok : ∀ p ∈ ps, p.ok) (cov : Covers (hex s) ps)
    (a : Nat) : agg (M a) ps = 2*s^2 ∧ agg lengthDiff ps = 0 := by
  have h (a) (w) : agg (fun p => J w (axes a p)) ps = J w (hex s) := by
    have cv : Covers (axes a (hex s)) (ps.map (axes a)) := by
      intro t
      have mt (l : List Box) : mass t (l.map (axes a)) = mass (change a t) l := by
        induction l with
        | nil => rfl
        | cons p l ih => simp only [List.map_cons,mass,transform,ih]
      rw [mt,transform,cov]
    have hh : axes a (hex s) = hex s := by
      unfold axes;split
      · rfl
      split <;> simp [hex,mirror,swapZ]
    rw [hh] at cv
    have trans : agg (fun p => J w (axes a p)) ps = agg (J w) (ps.map (axes a)) := by
      clear cv ok cov
      induction ps with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons,agg,ih]
    rw [trans]
    apply valuation (by simp only [hex,Box.ok];omega) _ cv
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact preserve a q (ok q hq)
  constructor
  · unfold M;rw [h];dsimp only [J,id,hex];grind
  · have l := h 0 (fun _ => 1)
    change agg lengthDiff ps = _ at l
    rw [l];dsimp only [J,hex];grind

/-- A parallelogram spans the sum of the other two widths in one direction. -/
def para (p : Box) := X p + Y p = Z p ∨ X p + Z p = Y p ∨ Y p + Z p = X p
instance (p : Box) : Decidable (para p) := by unfold para; infer_instance
def exceptions (ps : List Box) := ps.filter (fun p => decide (¬para p))

theorem parValues (a : Nat) (p : Box) (hp : p.ok) (h : para p) :
    lengthDiff p=0 ∧ (M a p=0 ∨ 2*M a p=p.area) := by
  have hh : (p.e=p.a+p.c ∧ p.f=p.b+p.d) ∨
      (p.e=p.b+p.c ∧ p.f=p.a+p.d) ∨ (p.e=p.a+p.d ∧ p.f=p.b+p.c) := by
    simp only [para,X,Y,Z,Box.ok] at *;omega
  constructor
  · simp only [lengthDiff,J,Int.one_mul];omega
  · unfold M axes
    rcases hh with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> split <;>
      try split
    all_goals simp only [J,mirror,swapZ,id,Box.area,u,v] <;> grind

def touching (a : Nat) : List Box → Int
  | [] => 0
  | p::ps => (if para p ∧ M a p ≠ 0 then 1 else 0) + touching a ps

theorem removePar (a : Nat) (ps : List Box) (n s : Int)
    (ok : ∀ p ∈ ps, p.ok) (areas : ∀ p ∈ ps, n*p.area=6*s^2) :
    agg lengthDiff ps=agg lengthDiff (exceptions ps) ∧
    n * agg (M a) ps = n * agg (M a) (exceptions ps) + touching a ps * (3*s^2) := by
  induction ps with
  | nil => simp [agg,exceptions,touching]
  | cons p l ih =>
    rw [List.forall_mem_cons] at ok areas
    obtain ⟨e,u⟩ := ih ok.2 areas.2
    by_cases h : para p
    · have t : exceptions (p::l)=exceptions l := by simp [exceptions,h]
      obtain ⟨v,hh⟩ := parValues a p ok.1 h
      rw [t,agg,agg,touching,v,e]
      by_cases g : M a p=0
      · simp [g,u]
      · rw [if_pos ⟨h,g⟩]
        have q := areas.1
        rw [← hh.resolve_left g] at q
        grind
    · have t : exceptions (p::l)=p::exceptions l := by simp [exceptions,h]
      rw [t,agg,agg,agg,agg,touching,e,if_neg (fun g => h g.1)]
      grind

structure EqualGrid (s : Int) (n : Nat) (ps : List Box) : Prop where
  side : 0<s
  count : ps.length=n
  ok : ∀ p ∈ ps, p.ok
  areas : ∀ p ∈ ps, (n:Int)*p.area=6*s^2
  cover : Covers (hex s) ps

theorem threeCounts {s n ps} (h : EqualGrid s n ps) (a : Nat) :
    agg lengthDiff (exceptions ps)=0 ∧
    (n:Int)*(2*s^2-agg (M a) (exceptions ps)) = touching a ps*(3*s^2) := by
  obtain ⟨e,w⟩ := moments h.side h.ok h.cover a
  obtain ⟨v,g⟩ := removePar a ps n s h.ok h.areas
  rw [e] at g
  exact ⟨v.symm.trans w,by grind⟩
#print axioms threeCounts
end Poly.Edge
