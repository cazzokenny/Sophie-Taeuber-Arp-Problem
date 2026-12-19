import Plus.StepVizInsertion
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly
def readX (u : Support → Rat) (i : Face) :=
  total vx (fun a => (X a i:Rat)*u (.inl a))
def readY (u : Support → Rat) (i : Face) :=
  total vy (fun a => (Y a i:Rat)*u (.inr a))

def translate (u : Support → Rat) (x y : Rat) : Support → Rat
  | .inl a => u (.inl a)+x
  | .inr b => u (.inr b)+y

theorem noMove (u : Support → Rat) (x y : Rat) : spans (translate u x y)=spans u := by
  funext z;obtain ⟨i,b⟩ := z;cases b
  · calc
      _ = readX u i+x*total vx (fun a => (X a i:Rat)) := by
        unfold readX;rw [←mulSum,←addSum];apply sumEq;intro a _;simp only [translate];grind
      _ = _ := by rw [allX];change readX u i+x*0=readX u i;grind
  calc
    _ = readY u i+y*total vy (fun a => (Y a i:Rat)) := by
      unfold readY;rw [←mulSum,←addSum];apply sumEq;intro a _;simp only [translate];grind
    _ = _ := by rw [allY];change readY u i+y*0=readY u i;grind

theorem endpoints (u : Support → Rat) :
    spans u (0,false)=u (.inl 13)-u (.inl 0) ∧
    spans u (0,true)=u (.inr 0)-u (.inr 12) := by
  have h : ∀ a : Vert,X a 0=(if a=13 then 1 else 0)-(if a=0 then 1 else 0) := by decide +kernel
  have k : ∀ b : Hor,Y b 0=(if b=0 then 1 else 0)-(if b=12 then 1 else 0) := by decide +kernel
  have e {I : Type} [DecidableEq I] (L : List I) (d : L.Nodup) (f : I → Rat)
      (a b : I) (p : a∈L) (q : b∈L) :
      total L (fun i => (((if i=a then 1 else 0)-(if i=b then 1 else 0):Int):Rat)*f i)=f a-f b := by
    calc
      _ = total L (fun i => (if i=a then f i else 0)+(-1)*(if i=b then f i else 0)) := by
        apply sumEq;intro i _;split <;> split <;> simp <;> grind
      _ = _ := by rw [addSum,mulSum,oneSum d p,oneSum d q];grind
  simp only [spans,h,k]
  exact ⟨e vx vxOnce (fun a => u (.inl a)) _ _ (Cert.vxAll _) (Cert.vxAll _),
    e vy vyOnce (fun b => u (.inr b)) _ _ (Cert.vyAll _) (Cert.vyAll _)⟩

def anchor (u : Support → Rat) := translate u (-u (.inl 0)) (-u (.inr 12))

theorem fixedEdges {u : Support → Rat} (h : Fixed (spans u)) :
    anchor u (.inl 0)=0 ∧ anchor u (.inl 13)=0 ∧
    anchor u (.inr 0)=0 ∧ anchor u (.inr 12)=0 := by
  have p := h.1;have q := h.2
  rw [(endpoints u).1] at p
  rw [(endpoints u).2] at q
  simp only [anchor,translate];grind
end Frame09
