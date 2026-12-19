import Plus.WeaveWalk
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Weave
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}

def piece (s : Int) (c : Graph) : V → Prop := active (hex s) c.wall

/-- A component is the set of sites reachable from a deep point incident
with a cut. The number is defined entirely in terms of ps and unit steps. -/
def ClassAt (s : Int) (ps : List Box) (U : V → Prop) :=
  ∃v,active (hex s) (cuts (hex s) ps) v ∧ U=Walk s ps v

def Count (s : Int) (ps : List Box) (n : Nat) :=
  ∃l : List (V → Prop),l.Nodup ∧ l.length=n ∧ ∀U,U∈l ↔ ClassAt s ps U

theorem follow (a : Atlas (hex s) ps cs) (m : c∈cs) (k : Walk s ps v w)
    (z : piece s c v) : piece s c w := by
  induction k with
  | stay => exact z
  | @unit x d h u l =>
    obtain ⟨_,i,t⟩ := z
    exact ⟨u,rev d,(a.placed _ m).symm (a.whole m h t d l)⟩
  | join _ _ ih jh => exact jh (ih z)

theorem identifies (a : Atlas (hex s) ps cs) (m : c∈cs) (z : piece s c v) :
    piece s c = Walk s ps v := by
  funext w;apply propext;refine ⟨fun h => ?_,fun l => follow a m l z⟩
  obtain ⟨x,l,u⟩ := toNode a m z
  obtain ⟨y,r,t⟩ := toNode a m h
  exact ((u.backwards a.toDivision).join (walkNodes a m l r)).join t

theorem inhabitedPiece (a : Atlas (hex s) ps cs) (m : c∈cs) : ∃v,piece s c v := by
  have g := a.placed _ m
  obtain ⟨v,l,e⟩ := List.exists_cons_of_ne_nil g.nonempty
  have t : v∈c.nodes := by rw [e];simp
  obtain ⟨d,_,_,h,_⟩ := g.reduced _ t
  exact ⟨v,g.core _ t,d,h⟩

theorem pieceUnique (a : Atlas (hex s) ps cs) (m : c∈cs) (j : b∈cs)
    (t : piece s c=piece s b) : c=b := by
  obtain ⟨x,h⟩ := inhabitedPiece a m
  have k : piece s b x := t ▸ h
  obtain ⟨u,i,l⟩ := h;obtain ⟨_,d,r⟩ := k
  exact a.uniqueSite _ m _ j _ u _ _ l r

theorem countOfAtlas (a : Atlas (hex s) ps cs) : Count s ps cs.length := by
  refine ⟨cs.map (piece s),?_,List.length_map _,?_⟩
  · unfold List.Nodup
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun m n t h => t (pieceUnique a m n h)) a.distinct
  intro U
  rw [List.mem_map]
  constructor
  · rintro ⟨c,m,rfl⟩
    obtain ⟨v,h⟩ := inhabitedPiece a m
    refine ⟨v,?_,identifies a m h⟩
    obtain ⟨l,i,b⟩ := h
    exact ⟨l,i,a.part m b⟩
  rintro ⟨v,⟨l,i,b⟩,rfl⟩
  obtain ⟨c,m,t⟩ := (a.trace v i).mp b
  exact ⟨c,m,identifies a m ⟨l,i,t⟩⟩

theorem cardEq {α : Type} {l r : List α} (a : l.Nodup) (b : r.Nodup)
    (h : ∀x,x∈l ↔ x∈r) : l.length=r.length := by
  have j := swapTot l r (fun x y => tag (x=y))
  have left (x : α) (m : x∈l) : tot r (fun y => tag (x=y))=1 := by
    rw [once b _ (by intros;grind)];exact yes ⟨x,(h x).mp m,rfl⟩
  have right (x : α) (m : x∈r) : tot l (fun y => tag (y=x))=1 := by
    rw [once a _ (by intros;grind)];exact yes ⟨x,(h x).mpr m,rfl⟩
  have f := changeTot (k:=fun _ => 1) left
  have g := changeTot (k:=fun _ => 1) right
  rw [f,g,oneTot,oneTot] at j
  omega

theorem Count.unique {n m : Nat} (a : Count s ps n) (b : Count s ps m) : n=m := by
  obtain ⟨l,f,rfl,u⟩ := a
  obtain ⟨r,g,rfl,v⟩ := b
  exact cardEq f g (fun x => (u x).trans (v x).symm)

#print axioms countOfAtlas
#print axioms Count.unique

end Weave
