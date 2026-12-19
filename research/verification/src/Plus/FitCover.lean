import Plus.FitScale
open Contact Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}

/-- In the outer two arms the charts are (z-k,y) and (x-k,y+s).
The central square uses (x+s,z+s), truncated by the y bounds. -/
def arm (s k : Int) (top : Bool) (g : I) : Poly.Box :=
  if top then ⟨k+g.l-g.t,k+g.r-g.b,g.b,g.t,k+g.l,k+g.r⟩
  else ⟨k+g.l,k+g.r,g.b-s,g.t-s,k+g.l+g.b-s,k+g.r+g.t-s⟩
def mid (s : Int) (g : I) : Poly.Box :=
  ⟨g.l-s,g.r-s,max (-s) (g.b-g.r),min s (g.t-g.l),g.b-s,g.t-s⟩

def paint (d : Int) (f : I → Poly.Box) (xs : List Box) :=
  xs.map (fun e => f (grid d e))

def layout (s k d : Int) (xs ys zs : List Box) :=
  paint d (mid s) zs ++ (paint d (arm s k true) xs ++ paint d (arm s k false) ys)

theorem armHit (s k : Int) (g : I) (t : Poly.Cell) (top : Bool) :
    (arm s k top g).has t ↔ True ∧ cells g (if top then t.z-k else t.x-k)
        (if top then t.y else t.y+s) := by
  have := t.low;have := t.high
  cases top <;> simp [arm,Poly.Box.has,cells] <;> constructor <;> intro H <;> omega

theorem midHit (s : Int) (g : I) (t : Poly.Cell) :
    (mid s g).has t ↔ (-s≤t.y ∧ t.y<s) ∧ cells g (t.x+s) (t.z+s) := by
  have := t.low;have := t.high
  simp only [mid,Poly.Box.has,cells];omega

theorem add (t : Poly.Cell) (l k : List Poly.Box) :
    Poly.mass t (l++k)=Poly.mass t l+Poly.mass t k := by
  induction l with
  | nil => simp [Poly.mass]
  | cons e l ih => simp only [List.cons_append,Poly.mass,ih];omega

structure Sheet (d a b : Int) (xs : List Box) : Prop where
  ready : clear d xs
  proper : ∀ e∈xs,e.l<e.r ∧ e.b<e.t
  filled : ∃ X Y,Peel.sc d X a ∧ Peel.sc d Y b ∧ cover xs X Y

theorem union (u : 0<d) (l : 0<k) (v : k<s)
    (up : Sheet d (s-k) s xs) (dn : Sheet d (s-k) s ys) (cen : Sheet d (s+k) (s+k) zs) :
    Poly.Covers (Poly.hex s) (layout s k d xs ys zs) := by
  intro t
  obtain ⟨_,_,ax,ay,uf⟩ := up.filled
  obtain ⟨_,_,bx,by1,df⟩ := dn.filled
  obtain ⟨_,_,cx,cy,cf⟩ := cen.filled
  have g := chart u up.ready uf ax ay (arm s k true) t (t.z-k) t.y True up.proper
    (by omega) (fun _ _ => armHit s k _ t true)
  have f := chart u dn.ready df bx by1 (arm s k false) t (t.x-k) (t.y+s) True dn.proper
    (by omega) (fun _ _ => armHit s k _ t false)
  have c := chart u cen.ready cf cx cy (mid s) t (t.x+s) (t.z+s) (-s≤t.y ∧ t.y<s)
    cen.proper (by omega) (fun _ _ => midHit s _ t)
  unfold layout paint
  rw [add,add,c,g,f]
  have := t.low;have := t.high
  simp only [Poly.Box.ind,Poly.Box.has,Poly.hex,true_and]
  split <;> split <;> split <;> split <;> omega
end Fit20
