import Plus.Work69FanCount
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

variable {f : V → Box}

def Fans (ps : List Box) (c : Graph) (f : V → Box) :=
  ∀v∈c.nodes,f v∈ps ∧ touch (f v) v

theorem chooseFans (a : Atlas (hex s) ps [c]) : ∃f,Fans ps c f := by
  classical
  have h (v : V) : ∃p : Box, v∈c.nodes → p∈ps ∧ touch p v := by
    by_cases t : v∈c.nodes
    · have z := allGates ((a.placed _ List.mem_cons_self).core _ t) E
      obtain ⟨p,m,b⟩ := a.toDivision.get z.1
      exact ⟨p,fun _ => ⟨m,atEnd _ b⟩⟩
    exact ⟨hex s,fun i => (t i).elim⟩
  exact ⟨fun v => Classical.choose (h v),fun v m => Classical.choose_spec (h v) m⟩

def Dart (f : V → Box) (v : V) (p q : Box) := f v=p ∧ Diagonal p q v
def Added (c : Graph) (f : V → Box) (p q : Box) := ∃v∈c.nodes,Dart f v p q
def Adj (c : Graph) (f : V → Box) (p q : Box) :=
  Neighbors p q ∨ Added c f p q ∨ Added c f q p

theorem Dart.count (a : Atlas (hex s) ps [c]) (b : Fans ps c f) (t : v∈c.nodes) :
    tot ps (fun p => tot ps (fun q => tag (Dart f v p q)))=valence ps v-3 := by
  obtain ⟨m,l⟩ := b v t
  have u (q : Box) :
      tot ps (fun p => tag (Dart f v p q))=tag (Diagonal (f v) q v) := by
    rw [once a.toDivision.nodup _ (by unfold Dart;grind)]
    apply congrArg tag;apply propext
    constructor
    · rintro ⟨p,_,e,d⟩;rwa [e]
    exact fun d => ⟨_,m,rfl,d⟩
  rw [swapTot,changeTot (fun q _ => u q)]
  exact fanCount a t m l

theorem onlyDart (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (u : Dart f v p q) (t : Dart f w p q) : v=w :=
  isolated a.toDivision m n u.2 t.2.2.1 t.2.2.2.1

theorem different (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (u : Added c f p q) (t : Added c f q p) : False := by
  obtain ⟨v,_,i,d⟩ := u
  obtain ⟨w,_,j,b⟩ := t
  have eq := isolated a.toDivision m n d b.2.2.1 b.2.1
  exact d.1 (i.symm.trans (by rw [eq,j]))

theorem orientedCount (a : Atlas (hex s) ps [c]) (b : Fans ps c f) :
    tot ps (fun p => tot ps (fun q => tag (Added c f p q)))=newEdges ps c := by
  have byPair (p : Box) (m : p∈ps) (q : Box) (n : q∈ps) :
      tag (Added c f p q) = tot c.nodes (fun v => tag (Dart f v p q)) :=
    (once (a.placed _ List.mem_cons_self).nv _ (fun _ _ _ _ => onlyDart a m n)).symm
  rw [changeTot (fun p m => changeTot (fun q n => byPair p m q n))]
  have h (p : Box) :
      tot ps (fun q => tot c.nodes (fun v => tag (Dart f v p q))) =
      tot c.nodes (fun v => tot ps (fun q => tag (Dart f v p q))) := swapTot _ _ _
  rw [changeTot (fun p _ => h p),swapTot,changeTot (fun v t => Dart.count a b t)]
  rfl

end Dual69
