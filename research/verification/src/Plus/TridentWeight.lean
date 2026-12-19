import Plus.RaySeparator
import Plus.TridentTheorem
open Poly Poly.Edge HalfNet
namespace Trident
set_option maxHeartbeats 1500000
variable {s : Int} {p : Nat} {ps : List Box} {r q : Box}

theorem inFrame (g : EqualGrid s p ps) (m : q∈ps) {t : Cell} (e : q.has t) : (hex s).has t := by
  have h := within m e
  rw [g.cover] at h;unfold Box.ind at h;grind

/-- A closed union of grid tiles has a proper weight whenever the
region is a nonempty proper tight box. Repeated shapes are allowed. -/
theorem regionWeight (g : EqualGrid s p ps) (a : r.ok) (n : r≠hex s)
    (e : ∀ t,r.has t → (hex s).has t) (c : closed ps r) :
    ∃ i,0<i ∧ i<p ∧ Junction.weight s p i r := by
  classical
  let F := fun q : Box => decide (∃ t,q.has t ∧ r.has t)
  have M (t : Cell) (l : List Box) (u : ∀ q∈l,q∈ps) :
      mass t (l.filter F)=if r.has t then mass t l else 0 := by
    induction l with
    | nil => simp [mass]
    | cons q l ih =>
      have h := ih (by intro b y;exact u b (by simp [y]))
      have b : q.has t → r.has t → F q=true := fun y z => decide_eq_true ⟨t,y,z⟩
      have i : q.has t → F q=true → r.has t := by
        intro w v
        obtain ⟨x,x1,x2⟩ := of_decide_eq_true v
        exact c q (u q (by simp)) x t x1 w x2
      rw [List.filter_cons];split <;> simp only [mass,h,Box.ind] <;> grind
  let qs := ps.filter F
  have sub : qs.Sublist ps := List.filter_sublist
  have cov : Covers r qs := by
    intro t;unfold qs
    rw [M t ps (fun _ v => v),g.cover]
    unfold Box.ind;have := e t;grind
  have sum (l : List Box) (u : ∀ q∈l,q∈ps) :
      (p:Int)*agg Box.area l=6*l.length*s^2 := by
    induction l with
    | nil => simp [agg]
    | cons q l ih =>
      have v := ih (fun x h => u x (by simp [h]))
      have w := g.areas q (u q (by simp))
      simp only [List.length_cons,Int.natCast_add,Int.natCast_one,agg]
      grind
  refine ⟨qs.length,?_,?_,?_⟩
  · have h := a;unfold Box.ok at h
    obtain ⟨t,f⟩ := Few.cell (a:=r.a) (b:=r.b) (c:=r.c) (d:=r.d) (e:=r.e) (f:=r.f)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have y := cov t
    cases eq : qs with
    | cons => simp
    | nil => rw [eq] at y;simp only [mass,Box.ind,if_pos (show r.has t from f)] at y;omega
  · apply Nat.lt_of_not_ge;intro h
    have b := sub.eq_of_length_le (by have := g.count;omega)
    have o := g.side
    apply n
    apply Junction.ext a (by simp only [Box.ok,hex];omega)
    intro t
    have k := cov t;rw [b,g.cover] at k;unfold Box.ind at k;grind
  unfold Junction.weight
  rw [←Few.areaSum a (fun q m => g.ok q (sub.subset m)) cov]
  exact sum qs (fun _ w => sub.subset w)

/-- Reversal of the path, exchanging the two end regions. -/
def backwards (q : Box) : Box := ⟨-q.d,-q.c,-q.b,-q.a,-q.f,-q.e⟩

theorem reversedGrid (g : EqualGrid s p ps) : EqualGrid s p (ps.map backwards) := by
  have h : Few.Action backwards := by
    have k := act invertAction Few.reflect
    have u : (fun x => mirror (invert x))=backwards := by
      funext x;simp [mirror,invert,turn,backwards]
    rw [u] at k;exact k
  refine ⟨g.side,by rw [List.length_map,g.count],?_,?_,?_⟩
  · intro q m;obtain ⟨r,j,rfl⟩ := List.mem_map.mp m
    exact h.ok _ (g.ok r j)
  · intro q m;obtain ⟨r,j,rfl⟩ := List.mem_map.mp m
    rw [←(h.iso r).sameArea];exact g.areas r j
  intro t;obtain ⟨u,e⟩ := h.cell t
  have M (l : List Box) : mass t (l.map backwards)=mass u l := by
    induction l with
    | nil => rfl
    | cons q l ih => simp only [List.map_cons,mass,Box.ind,e,ih]
  rw [M,g.cover]
  have k := e (hex s)
  rw [show backwards (hex s)=hex s by simp [backwards,hex]] at k
  simp only [Box.ind,k]
end Trident
