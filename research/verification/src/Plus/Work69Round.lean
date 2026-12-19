import Plus.Work69Around
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem rimTogether (g : Dissection s k ps) {F : Box → Prop} (h : Coherent s ps F)
    (m : p∈ps) (n : q∈ps) (u : Outer s p) (t : Outer s q) : F p ↔ F q := by
  have a := (inputGrid (Join20.equalOfPerfect g)).1
  obtain ⟨v,d,l,b,x,_⟩ := u
  obtain ⟨w,i,y,c,z,_⟩ := t
  obtain ⟨r,j,f⟩ := a.get (t:=A ⟨0,-s⟩ E) (by
    have := g.side;simp only [A,Box.has,hex];omega)
  have e := atEnd E f
  have k1 := alongRim a g.side (limits b).1 l F h r j p m e (atEnd d x)
  have k2 := alongRim a g.side (limits c).1 y F h r j q n e (atEnd i z)
  exact k1.symm.trans k2

def Closed (s : Int) (ps : List Box) (F : Box → Prop) :=
  ∀p∈ps,∀q∈ps,Next s p q → F p → F q

theorem flowIn (g : Dissection s k ps) (u : Floor69.Joined s ps) (F : Box → Prop)
    (n : q∈ps) :
    tot ps (fun p => tag (Next s p q ∧ F q))=tag (Outer s q ∧ F q) := by
  have t := (inputGrid (Join20.equalOfPerfect g)).1
  rw [once t.nodup _ (fun _ i _ j a b => prevUnique t u n i j a.1 b.1)]
  apply congrArg tag;apply propext
  constructor
  · rintro ⟨p,m,l,f⟩;exact ⟨(Next.outer g m n l).2,f⟩
  rintro ⟨l,f⟩
  obtain ⟨p,m,e⟩ := predecessor g u n l
  exact ⟨_,m,e,f⟩

theorem flowOut (g : Dissection s k ps) (u : Floor69.Joined s ps) (F : Box → Prop)
    (m : p∈ps) :
    tot ps (fun q => tag (Next s p q ∧ F p))=tag (Outer s p ∧ F p) := by
  have t := (inputGrid (Join20.equalOfPerfect g)).1
  rw [once t.nodup _ (fun _ i _ j a b => nextUnique t u m i j a.1 b.1)]
  apply congrArg tag;apply propext
  constructor
  · rintro ⟨q,n,l,f⟩;exact ⟨(Next.outer g m n l).1,f⟩
  rintro ⟨l,f⟩
  obtain ⟨q,n,e⟩ := successor t l
  exact ⟨_,n,e,f⟩

theorem conserve (g : Dissection s k ps) (u : Floor69.Joined s ps)
    {F : Box → Prop} (h : Closed s ps F) : Coherent s ps F := by
  intro p m q n x
  refine ⟨h p m q n x,?_⟩
  intro y
  apply Classical.byContradiction;intro z
  have d (i : Box) (a : i∈ps) (j : Box) (b : j∈ps) :
      tag (Next s i j ∧ F i)+tag (p=i)*tag (q=j)≤tag (Next s i j ∧ F j) := by
    have f := h i a j b
    unfold tag;split <;> split <;> split <;> split <;> grind
  have r (i : Box) (a : i∈ps) :
      tag (Outer s i ∧ F i)+tag (p=i)≤tot ps (fun j => tag (Next s i j ∧ F j)) := by
    have f : tot ps (fun j => tag (Next s i j ∧ F i)+tag (p=i)*tag (q=j))≤
        tot ps (fun j => tag (Next s i j ∧ F j)) := minTot (d i a)
    rw [addTot,flowOut g u F a] at f
    have help : tot ps (fun j => tag (p=i)*tag (q=j))=tag (p=i) := by
      by_cases e : p=i
      · simp only [yes e,Int.one_mul,Net45.delta (inputGrid (Join20.equalOfPerfect g)).1.nodup,yes n]
      simp only [no e,Int.zero_mul,zeroTot]
    rwa [help] at f
  have f : tot ps (fun i => tag (Outer s i ∧ F i)+tag (p=i)) ≤
      tot ps (fun i => tot ps (fun j => tag (Next s i j ∧ F j))) := minTot r
  rw [addTot,Net45.delta (inputGrid (Join20.equalOfPerfect g)).1.nodup,yes m,swapTot,
      changeTot (fun _ i => flowIn g u F i)] at f
  omega

end Dual69
