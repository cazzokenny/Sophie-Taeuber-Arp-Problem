import Plus.MateComplete
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
open Join20
namespace Mate20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}

variable {l : List Box} {P : Nat} {A B E₀ : Rat} {F₁ G₁ : Int → Rat}


theorem sweep (A B w : Box → Int) (a b i : Int) (f : Int → Int) (l : List Box)
    (v : a≤b) (ok : ∀ q∈l,a≤A q ∧ A q<B q ∧ B q≤b)
    (h : ∀ x,a≤x → x<b → agg (fun q => w q*interval (A q) (B q) x) l=i) :
    agg (fun q => w q*(f (B q)-f (A q))) l=i*(f b-f a) := by
  let Y := fun x q => w q*(f (max (A q) (min (B q) x))-f (A q))
  have j (x : Int) (r : List Box) (m : ∀ q∈r,q∈l) :
      agg (Y (x+1)) r-agg (Y x) r=
        agg (fun q => w q*interval (A q) (B q) x) r*(f (x+1)-f x) := by
    induction r with
    | nil => simp [agg]
    | cons q r ih =>
      rw [List.forall_mem_cons] at m
      have e := ih m.2
      have c := ok q m.1
      have y : Y (x+1) q-Y x q=w q*interval (A q) (B q) x*(f (x+1)-f x) := by
        unfold Y interval
        split
        · rw [show max (A q) (min (B q) (x+1))=x+1 by omega,
            show max (A q) (min (B q) x)=x by omega];grind
        rw [show max (A q) (min (B q) (x+1))=max (A q) (min (B q) x) by omega];grind
      rw [agg,agg,agg];grind
  have y := Rail20.span (f:=fun n => agg (Y n) l-i*f n) v (by
    intro x u w
    have l1 := j x l (fun _ h => h)
    rw [h x u w] at l1;dsimp only;grind)
  have g (r : List Box) (m : ∀ q∈r,q∈l) : agg (Y a) r=0 ∧
      agg (Y b) r=agg (fun q => w q*(f (B q)-f (A q))) r := by
    induction r with
    | nil => exact ⟨rfl,rfl⟩
    | cons q r ih =>
      rw [List.forall_mem_cons] at m
      obtain ⟨i,j⟩ := ih m.2;have := ok q m.1
      simp only [agg,i,j,Y,show max (A q) (min (B q) a)=A q by omega,
        show max (A q) (min (B q) b)=B q by omega];grind
  dsimp only at y
  obtain ⟨i1,j1⟩ := g l (fun _ v => v)
  rw [i1,j1] at y;grind

def piece (F G : Int → Int) (q : Box) := (F q.b-F q.a)*(G q.f-G q.e)

theorem moment (H : Frame p N s k t ps C D) (F G : Int → Int) :
    agg (piece F G) (center ps)=(F (t+k)-F (t-s))*(G (t+k)-G (t-s)) := by
  have := H.grid.side;have := H.gap
  have h (q : Box) (m : q∈center ps) := centerOK H m
  have r (z) (a : t-s≤z) (b : z<t+k) :
      agg (fun q => (F q.b-F q.a)*interval q.e q.f z) (center ps)=F (t+k)-F (t-s) := by
    have e := sweep Box.a Box.b (fun q => interval q.e q.f z) (t-s) (t+k) 1 F
      (center ps) (by omega)
      (by intro q m;have := h q m;simp only [Core,Box.ok] at this;omega)
      (by intro x i j;simpa only [rect,Int.mul_comm] using completed H i j a b)
    simpa only [Int.mul_comm,Int.one_mul,Int.mul_one] using e
  exact sweep Box.e Box.f (fun q => F q.b-F q.a) (t-s) (t+k) _ G
    (center ps) (by omega)
    (by intro q m;have := h q m;simp only [Core,Box.ok] at this;omega) r
end Mate20
