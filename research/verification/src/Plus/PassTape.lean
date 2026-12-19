import Plus.PassRegular
open Poly Poly.Edge Contact Fork
open Two20
open Rail20
namespace Path20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w : Int} {ps : List Box} {q C D : Box}


structure Tape (s : Int) (F : Int → Int) : Prop where
  start : F (-s)=0
  step : ∀ x,-s≤x → x<s → F x≤F (x+1) ∧ F (x+1)≤F x+1

structure Slot (s : Int) (F : Int → Int) (i x : Int) : Prop where
  lo : -s≤x
  hi : x<s
  before : F x=i
  after : F (x+1)=i+1

variable {F G : Int → Int}

theorem Tape.slope (h : Tape s F) (u : -s≤a) (v : a≤b) (w : b≤s) :
    F a≤F b ∧ F b≤F a+(b-a) := by
  have i := climb v (F:=F) (fun n d e => (h.step n (by omega) (by omega)).1)
  have j := climb v (F:=fun n => n-F n) (by
    intro n d e;dsimp only;have := h.step n (by omega) (by omega);omega)
  dsimp only at j;omega

theorem Tape.existsSlot (h : Tape s F) (lo : 0≤i) (hi : i<F s) (u : 0<s) :
    ∃ x,Slot s F i x := by
  suffices w : ∀ n : Nat,-s+n≤s → i<F (-s+n) → ∃ x,Slot s F i x by
    have e : -s+((s+s).toNat:Int)=s := by omega
    exact w (s+s).toNat (by omega) (by rw [e];exact hi)
  intro n l m
  induction n with
  | zero => simp [h.start] at m;omega
  | succ n ih =>
    rw [Int.natCast_succ,←Int.add_assoc] at l m
    have v := h.step (-s+n) (by omega) (by omega)
    by_cases e : i<F (-s+n)
    · exact ih (by omega) e
    exact ⟨-s+n,by constructor <;> omega⟩

theorem Tape.unique (h : Tape s F) (u : Slot s F i x) (v : Slot s F i y) : x=y := by
  obtain ⟨a,b,c,d⟩ := u;obtain ⟨e,f,g,j⟩ := v
  by_cases q : x<y
  · have := h.slope (a:=x+1) (b:=y) (by omega) (by omega) (by omega);omega
  by_cases r : y<x
  · have := h.slope (a:=y+1) (b:=x) (by omega) (by omega) (by omega);omega
  omega

def clip (a k x : Int) := max 0 (min (a+k) x-a)
structure Gate (s k a : Int) (F G : Int → Int) : Prop where
  big : Tape s F
  small : Tape s G
  pos : 0<k
  left : -s≤a
  right : a+k≤s
  eq : ∀ x,-s≤x → x≤s → F x=G x+clip a k x

theorem Gate.bounds (h : Gate s k a F G) : 0≤F a ∧ F a≤G s ∧ F s=G s+k := by
  have l := h.left;have u := h.right;have p := h.pos
  have := h.eq s (by omega) (by omega);have := h.eq a l (by omega)
  have := h.small.start
  have := h.small.slope (a:=-s) (b:=a) (by omega) l (by omega)
  have := h.small.slope l (b:=s) (by omega) (by omega)
  unfold clip at *;omega

theorem Gate.removed (h : Gate s k a F G) (v : F a≤i) (w : i<F a+k) :
    Slot s F i (a+(i-F a)) := by
  have l := h.left;have u := h.right;have p := h.pos
  have f (n) (x : a≤n) (y : n≤a+k) : F n=F a+(n-a) := by
    have := h.eq a l (by omega);have := h.eq n (by omega) (by omega)
    have := h.big.slope l x (by omega);have := h.small.slope l x (by omega)
    unfold clip at *;omega
  constructor
  · omega
  · omega
  · rw [f _ (by omega) (by omega)];omega
  · rw [f _ (by omega) (by omega)];omega

def skip (k a i : Int) := if i<a then i else i+k

theorem Gate.survives (h : Gate s k a F G) (v : Slot s G i x) :
    Slot s F (skip k (F a) i) x := by
  obtain ⟨l,u,m,n⟩ := v
  have e := h.left;have b := h.right;have p := h.pos
  have f := h.eq x l (by omega);have g := h.eq (x+1) (by omega) (by omega)
  have j := h.eq a e (by omega)
  have := h.big.step x l u
  unfold clip at f g j
  refine ⟨l,u,?_,?_⟩
  all_goals
    unfold skip
    by_cases z : x<a
    · have := h.small.slope (a:=x+1) (b:=a) (by omega) (by omega) (by omega)
      split <;> omega
    have := h.small.slope e (show a≤x by omega) (by omega)
    split <;> omega
end Path20
