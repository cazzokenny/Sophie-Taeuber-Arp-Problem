import Plus.SmallDouble
import Plus.RayGrid
open Poly Junction Peel Few
namespace HalfNet
set_option maxHeartbeats 1600000
variable {s : Int} {k m : Nat} {ps qs : List Box} {p q r : Box}

theorem massPos (ps : List Box) (t : Cell) : 0≤mass t ps := by
  induction ps <;> simp only [mass,Box.ind] <;> grind

theorem draw {t : Cell} (g : 0<mass t ps) : ∃ p∈ps,p.has t := by
  induction ps with
  | nil => simp [mass] at g
  | cons p ps ih =>
    by_cases a : p.has t
    · exact ⟨p,by simp,a⟩
    have := ih (by simp only [mass,Box.ind,if_neg a] at g;omega)
    obtain ⟨q,w,e⟩ := this
    exact ⟨q,by simp [w],e⟩

theorem within {t : Cell} (w : p∈ps) (e : p.has t) : 0<mass t ps := by
  induction ps with
  | nil => simp at w
  | cons a l ih =>
    have := massPos l t
    simp only [List.mem_cons] at w
    simp only [mass,Box.ind];grind

theorem either {t : Cell} (h : p∈ps) (u : q∈ps) (d : p≠q)
    (l : p.has t) (g : q.has t) : 2≤mass t ps := by
  induction ps with
  | nil => simp at h
  | cons a s ih =>
    have A : a=p → q∈s := by simp only [List.mem_cons] at h u;grind
    have B : a=q → p∈s := by simp only [List.mem_cons] at h u;grind
    have b : a=p → 0<mass t s := fun e => within (A e) g
    have c : a=q → 0<mass t s := fun e => within (B e) l
    simp only [List.mem_cons] at h u
    simp only [mass,Box.ind];grind

theorem subset (g : Part s k r ps) (w : p∈ps) :
    ∀ t, p.has t → r.has t := by
  intro t l
  have e := within w l;rw [g.cover] at e;unfold Box.ind at e;grind

theorem noncongruent (g : Part s k r ps) (w : p∈ps) (u : q∈ps) (d : p≠q) :
    ¬Cong p q := by
  let R : Box → Box → Prop := fun a b => a=b ∨ ¬Cong a b
  have x : ps.Pairwise R := g.unique.imp (fun e => .inr e)
  have y : ps.Pairwise (_root_.flip R) := g.unique.imp (fun e => .inr (fun a => e a.symm))
  exact (List.Pairwise.forall_of_forall_of_flip (R:=R) (fun _ _ => .inl rfl) x y w u).resolve_left d

def closed (ps : List Box) (r : Box) := ∀ p∈ps, ∀ t u, p.has t → p.has u → r.has t → r.has u
theorem subregion (g : Part s k r ps) (a : q.ok)
    (e : ∀ t,q.has t → r.has t) (c : closed ps q) :
    ∃ l, l.Sublist ps ∧ Part s k q l := by
  classical
  let F := fun p : Box => decide (∃ t,p.has t ∧ q.has t)
  have M (t : Cell) (l : List Box) (u : ∀ p∈l,p∈ps) :
      mass t (l.filter F)=if q.has t then mass t l else 0 := by
    induction l with
    | nil => simp [mass]
    | cons p l ih =>
      have h := ih (by intro a y;exact u a (by simp [y]))
      have b : p.has t → q.has t → F p=true := fun y z => decide_eq_true ⟨t,y,z⟩
      have i : p.has t → F p=true → q.has t := by
        intro w v
        obtain ⟨x,x1,x2⟩ := of_decide_eq_true v
        exact c p (u p (by simp)) x t x1 w x2
      rw [List.filter_cons];split <;> simp only [mass,h,Box.ind] <;> grind
  refine ⟨ps.filter F,List.filter_sublist,a,?_,?_,?_,g.unique.sublist List.filter_sublist⟩
  · exact fun p h => g.ok p (List.mem_filter.mp h).1
  · exact fun p h => g.areas p (List.mem_filter.mp h).1
  intro t
  rw [M t ps (fun _ v => v),g.cover]
  unfold Box.ind;have := e t;grind

theorem moved {f : Box → Box} (a : Action f) (g : Part s k r ps) :
    Part s k (f r) (ps.map f) := by
  refine ⟨a.ok _ g.valid,?_,?_,?_,?_⟩
  · intro q h;obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    exact a.ok _ (g.ok _ m)
  · intro q h;obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    unfold weight;rw [←(a.iso p).sameArea];exact g.areas _ m
  · intro t;obtain ⟨u,e⟩ := a.cell t
    have M (l : List Box) : mass t (l.map f)=mass u l := by
      induction l with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons,mass,Box.ind,e,ih]
    rw [M,g.cover];simp only [Box.ind,e]
  exact g.unique.map f (fun x y n h => n ((a.iso x).trans (h.trans (a.iso y).symm)))

theorem act {f h : Box → Box} (a : Action f) (b : Action h) :
    Action (fun p => h (f p)) := by
  refine ⟨fun p => (a.iso p).trans (b.iso _),fun p w => b.ok _ (a.ok p w),?_⟩
  intro t;obtain ⟨u,g⟩ := b.cell t;obtain ⟨v,e⟩ := a.cell u
  exact ⟨v,fun p => (g _).trans (e p)⟩
#print axioms subregion
end HalfNet
