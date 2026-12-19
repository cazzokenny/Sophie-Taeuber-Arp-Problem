import Plus.StepVizMinor
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

def outerX (a : Vert) := (X a 0:Rat)
def outerY (b : Hor) := (Y b 0:Rat)
def ux : Support → Rat
  | .inl a => outerX a
  | .inr _ => 0
def uy : Support → Rat
  | .inr b => outerY b
  | .inl _ => 0

theorem crossZero (a : Vert) (b : Hor) :
    total faces (fun i => (X a i:Rat)*Y b i)=0 := by
  rw [←castZ Rat faces (X a) (Y b),Cert.cross];rfl

theorem entire (a : Vert) (b : Hor) : mix activeAll a b= -(outerX a*outerY b) := by
  let f (i : Face) := (X a i:Rat)*Y b i
  have z := oneSum faceOnce (allFaces 0) f
  have u : mix activeAll a b+total faces (fun i => if i=0 then f i else 0)=total faces f := by
    unfold mix;rw [←addSum];apply sumEq;intro i _
    by_cases k : i=0 <;> simp [f,score,activeAll,k] <;> grind
  have e : total faces f=0 := crossZero _ _
  rw [z,e] at u
  change _ = -(f 0);grind

theorem factors (x y : Support) :
    boundary activeAll x y= -(ux x*uy y+uy x*ux y) := by
  cases x <;> cases y <;> simp [boundary,entire,ux,uy] <;> grind

theorem fullRank : Two (boundary activeAll) := by
  constructor
  · let a : Support := .inl 0
    let b : Support := .inr 0
    refine ⟨a,b,a,b,?_⟩
    simp only [minor,factors]
    have v : ux a= -1 := by decide +kernel
    have w : uy b=1 := by decide +kernel
    have h : uy a=0 := rfl
    have k : ux b=0 := rfl
    rw [v,w,h,k];grind
  intro a b c x y z;simp only [det3,minor,factors];grind

def spans (u : Support → Rat) : Board Rat
  | (i,false) => total vx (fun a => (X a i:Rat)*u (.inl a))
  | (i,true) => total vy (fun b => (Y b i:Rat)*u (.inr b))

def response (m : Mark) (x : Board Rat) : Support → Rat
  | .inl a => total faces (fun i => score m i*(X a i:Rat)*x (i,true))
  | .inr b => total faces (fun i => score m i*(Y b i:Rat)*x (i,false))

def basis (a : Support) : Support → Rat := fun b => if b=a then 1 else 0
theorem vxOnce : vx.Nodup := by decide +kernel
theorem vyOnce : vy.Nodup := by decide +kernel

theorem basisX (a : Vert) (i : Face) :
    spans (basis (.inl a)) (i,false)=(X a i:Rat) ∧ spans (basis (.inl a)) (i,true)=0 := by
  constructor
  · refine Eq.trans ?_ (oneSum vxOnce (Cert.vxAll a) (fun b => (X b i:Rat)))
    apply sumEq;intro b _;by_cases e : b=a <;> simp [basis,e]
  apply sumZero;intro b _;simp [basis]

theorem basisY (a : Hor) (i : Face) :
    spans (basis (.inr a)) (i,false)=0 ∧ spans (basis (.inr a)) (i,true)=(Y a i:Rat) := by
  constructor
  · apply sumZero;intro b _;simp [basis]
  refine Eq.trans ?_ (oneSum vyOnce (Cert.vyAll a) (fun b => (Y b i:Rat)))
  apply sumEq;intro b _;by_cases e : b=a <;> simp [basis,e]

theorem evaluated (m : Mark) (a b : Support) :
    response m (spans (basis b)) a=boundary m a b := by
  cases a <;> cases b <;> simp only [boundary,response]
  · apply sumZero;intro i _;rw [(basisX _ _).2];grind
  · apply sumEq;intro i _;rw [(basisY _ _).2];grind
  · apply sumEq;intro i _;rw [(basisX _ _).1];grind
  apply sumZero;intro i _;rw [(basisY _ _).1];grind
end Frame09
