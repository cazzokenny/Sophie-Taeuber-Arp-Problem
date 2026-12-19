import Plus.BorderSeed
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


theorem shape (h : Single q) (l : k<q.b-q.a) (r : k<q.f-q.e) (w : bot q≤k) :
    0≤tip q ∧ tip q<bot q ∧ Poly.sides q=(if tip q=0 then 5 else 6) := by
  simp only [Single,Box.ok,loss,bot,tip] at h w ⊢
  rw [countBits]
  have hl : 0<q.e-q.a-q.c := by omega
  have hr : 0<q.f-q.b-q.c := by omega
  have ht : 0<q.b+q.d-q.f := by omega
  have hb : 0<q.b+q.c-q.e := by omega
  have hz : 0<q.a+q.d-q.e := by omega
  simp only [bit,if_pos hl,if_pos hr,if_pos ht,if_pos hb,if_pos hz]
  split <;> split <;> omega

variable (H : Setup p m s k t ps)
include H

/-- At the lowest occupied level the segment cannot split: a second
consumer would also claim the upper triangle next to the joint. -/
theorem consume (v : ∀ d∈ds,d∈exceptions ps) (f : Stream u a b ds)
    (w : b-a≤k) (n : ds≠[]) :
    ∃ q∈ds,q.c=u ∧ q.e-q.c=a ∧ q.b=b := by
  have o : ∀ d∈ds,Single d := fun d i => (linkProps H (v d i)).2.1
  obtain ⟨j,n₁,h⟩ := firstLevel n
  obtain ⟨i,j₁,j₂,j₃⟩ := bottomFits o f n₁ h
  obtain ⟨q,nq,c,l,_⟩ := touching f (x:=a) (by omega) (by omega)
  obtain ⟨_,l₁,l₂,l₃⟩ := bottomFits o f nq (fun d m => by have := h d m;omega)
  refine ⟨q,nq,c,by omega,?_⟩
  by_cases e : q.b=b
  · exact e
  obtain ⟨d,nd,cd,dl,dr⟩ := touching f (x:=q.b) (by omega) (by omega)
  obtain ⟨_,r₁,r₂,r₃⟩ := bottomFits o f nd (fun d m => by have := h d m;omega)
  obtain ⟨tq,⟨oq,_⟩,wq,bq⟩ := linkProps H (v q nq)
  obtain ⟨td,⟨od,_⟩,wd,bd⟩ := linkProps H (v d nd)
  unfold Box.ok at oq od
  have x : q.has (below (q.b-1) (q.b+u)) := by simp only [Box.has,below];omega
  have y : d.has (below (q.b-1) (q.b+u)) := by simp only [Box.has,below];omega
  have := tailUnique H tq td x y;subst d;omega

end Border19
