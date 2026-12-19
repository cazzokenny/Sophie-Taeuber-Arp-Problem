import Plus.BorderLimit
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


variable {F G : Int → Int}
theorem exactAcc (h : ∀ i,a≤i → i<b → F i≤G i)
    (e : acc a b G≤acc a b F) (l : a≤x) (r : x<b) : F x=G x := by
  have i := accLe (a:=a) (b:=b)
    (F:=fun j => F j+(if j=x then G x-F x else 0)) (G:=G) (by
      intro j u v
      have := h _ u v;dsimp only;split <;> grind)
  rw [accAdd,show acc a b (fun j => if j=x then G x-F x else 0)=G x-F x from
    point _ _ _ _ l (by omega)] at i
  have := h x l r;omega

def window (a b i j x y : Int) := if a≤x ∧ x<b ∧ i≤y ∧ y<j then (1:Int) else 0
def volume (s : Int) (F : Int → Int → Int) := acc (-s) s (fun y => acc (-s) s (fun x => F x y))

theorem winSum (a1 : -s≤a) (a2 : a≤b) (a3 : b≤s) (y : Int) :
    acc (-s) s (fun x => window a b i j x y)=strip i j (b-a) y := by
  by_cases h : i≤y ∧ y<j
  · rw [show (fun x => window a b i j x y)=strip a b 1 by
      funext x;unfold window strip;grind,stripSum a1 a2 a3,strip,if_pos h,Int.one_mul]
  rw [show (fun x => window a b i j x y)=(fun _ => (0:Int)) by
    funext x;unfold window;grind,accConst (by omega),strip,if_neg h,Int.zero_mul]

theorem winVolume (a1 : -s≤a) (a2 : a≤b) (a3 : b≤s) (i1 : -s≤i) (i2 : i≤j) (i3 : j≤s) :
    volume s (window a b i j)=(b-a)*(j-i) := by
  unfold volume;simp only [winSum a1 a2 a3,stripSum i1 i2 i3]

theorem equalVolumes {F G : Int → Int → Int}
    (h : ∀ x y,-s≤x → x<s → -s≤y → y<s → F x y≤G x y)
    (e : volume s G≤volume s F)
    (l : -s≤x) (r : x<s) (u : -s≤y) (v : y<s) : F x y=G x y := by
  have k := exactAcc (a:= -s) (b:=s)
    (F:=fun y => acc (-s) s (fun x => F x y)) (G:=fun y => acc (-s) s (fun x => G x y))
    (fun j a b => accLe (fun x c d => h _ _ c d a b)) e u v
  exact exactAcc (F:=fun x => F x y) (G:=fun x => G x y)
    (fun _ a b => h _ _ a b u v) (Int.le_of_eq k.symm) l r

def lft (up : Bool) (q : Box) : Int := if up then q.e else q.a
def rgt (up : Bool) (q : Box) : Int := if up then q.f else q.b
def win (up : Bool) (x y : Int) (q : Box) := window (lft up q) (rgt up q) q.c q.d x y
def screen (up : Bool) (ps : List Box) (x y : Int) := agg (win up x y) ps

theorem billVolume (ok : ∀ q∈ps,q.ok ∧ kind up q ∧ -s≤lft up q ∧ rgt up q≤s ∧ -s≤q.c ∧ q.d≤s)
    (a : 0<s) : 2*volume s (screen up ps)=agg Box.area ps := by
  induction ps with
  | nil =>
    simp only [volume,screen,agg,accConst (show -s≤s by omega),Int.zero_mul,Int.mul_zero]
  | cons q ps ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨⟨v,w,f,g,i,j⟩,u⟩ := ok
    have r := ih u
    have h : lft up q≤rgt up q ∧ q.c≤q.d := by
      unfold Box.ok at v;unfold lft rgt;split <;> omega
    have b : volume s (screen up (q::ps))=
        volume s (window (lft up q) (rgt up q) q.c q.d)+volume s (screen up ps) := by
      simp only [volume,screen,agg,win,accAdd]
    have d : q.area=2*((rgt up q-lft up q)*(q.d-q.c)) := by
      cases up <;> simp [kind,alongX,alongZ,lft,rgt,Box.area] at w ⊢ <;> grind
    rw [b,agg,winVolume f h.1 g i h.2 j,d,Int.mul_add,r]

theorem seen (n : q∈ps) (a : lft up q≤x) (b : x<rgt up q) (h : q.c≤y) (j : y<q.d) :
    0<screen up ps x y :=
  aggPos n (by intro t;unfold win window;split <;> omega) (if_pos ⟨a,b,h,j⟩)

theorem clearScreen (ps : List Box) (up : Bool) (x y : Int) : 0≤screen up ps x y := by
  induction ps <;> simp only [screen,agg,win,window] at * <;> grind

end Border19
