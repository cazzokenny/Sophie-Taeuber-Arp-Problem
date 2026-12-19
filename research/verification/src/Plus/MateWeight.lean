import Plus.MateMoment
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


def worth (q : Box) : Nat := if para q then 3 else 2
def points (w : Box → Nat) : List Box → Nat
  | [] => 0
  | q::l => w q+points w l

theorem census (l : List Box) : points worth l+(exceptions l).length=3*l.length := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    unfold exceptions at *
    by_cases v : para q <;> simp [points,worth,v] at ih ⊢ <;> omega

theorem totalWorth (H : Frame p N s k t ps C D) : points worth (center ps)=p+2 := by
  have h := census (center ps)
  rw [centerExceptions H.grid,H.pair,fullCount H,List.length_cons,List.length_cons,List.length_nil] at h
  have := H.count;omega

theorem comparison (w : Box → Nat) (l : List Box) (v : ∀ q∈l,w q=0 ∨ w q=worth q) :
    points w l≤points worth l ∧ ∀ q∈l,
      (w q≠0 → 0<points w l) ∧ (w q=0 → points w l<points worth l) := by
  induction l with
  | nil => simp [points]
  | cons q l ih =>
    rw [List.forall_mem_cons] at v
    obtain ⟨a,b⟩ := ih v.2
    have := v.1
    have : 0<worth q := by unfold worth;split <;> omega
    rw [points,points,List.forall_mem_cons]
    refine ⟨by omega,⟨by omega,by omega⟩,?_⟩
    intro x m;have := b x m;omega

def rescale (p : Nat) (s x : Int) := (p:Rat)*(x:Rat)*(s:Rat)⁻¹*(s:Rat)⁻¹
def spanR (s x : Int) := (x:Rat)*(s:Rat)⁻¹

theorem totalResidue (f : Box → Int) (w : Box → Nat) (l : List Box)
    (v : ∀ q∈l,tiny (p+2) (rescale p s (f q)-(w q:Rat))) :
    tiny (p+2) (rescale p s (agg f l)-(points w l:Rat)) := by
  induction l with
  | nil => apply (tiny.zero _).change;unfold rescale;simp [points,agg];grind
  | cons q l ih =>
    rw [List.forall_mem_cons] at v
    apply (v.1.add (ih v.2)).change
    simp only [rescale,agg,points,Rat.intCast_add,Rat.natCast_add];grind

/-- An accidentally surviving endpoint in the moment has positive
integer cost. A nonempty proper selection costs strictly less than p+2. -/
theorem noCharge (H : Frame p N s k t ps C D) (f : Box → Int) (w : Box → Nat)
    (u : agg f (center ps)=0)
    (v : ∀ q∈center ps,(w q=0 ∨ w q=worth q) ∧ tiny (p+2) (rescale p s (f q)-(w q:Rat)))
    (m : d∈center ps) (a : w d=0) (n : q∈center ps) : w q=0 := by
  have r := totalResidue f w _ (fun j h => (v j h).2)
  have y := (comparison w _ (fun j h => (v j h).1)).2
  have z := (y d m).2 a
  rw [totalWorth H] at z
  by_cases b : w q=0
  · exact b
  have c : tiny (p+2) (points w (center ps):Rat) := by
    apply r.neg.change
    rw [u];unfold rescale;rw [Rat.intCast_zero];grind
  exact (Junction.nondiv ((y q n).1 b) z c.divides).elim
end Mate20
