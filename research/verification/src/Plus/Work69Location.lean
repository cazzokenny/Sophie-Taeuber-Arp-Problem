import Plus.Work69Place
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave

theorem erased (a : Atlas (hex s) ps cs) (m : c∈cs) (n : b∈cs)
    (k : b≠c) (t : cuts (hex s) qs=c.wall) (h : piece s b v) :
    ∀d,¬cuts (hex s) qs v d := by
  obtain ⟨u,i,l⟩ := h
  rw [t]
  exact fun d e => k (a.uniqueSite _ n _ m v u i d l e)

/-- Propagation along deep unit edges, including all compressed sites. -/
theorem follows (a : Atlas (hex s) ps cs) (m : c∈cs) (n : b∈cs)
    (k : b≠c) (r : Division (hex s) qs) (t : cuts (hex s) qs=c.wall)
    (l : q∈qs) (wlk : Walk s ps v w) (h : piece s b v)
    (j : Deep q v) : Deep q w := by
  induction wlk with
  | stay => exact j
  | @unit x d u z e =>
    have y := follow a n (.unit u z e) h
    apply ownsStar (i:=rev d) r l z (erased a m n k t y)
    rw [(atOther x d).1]
    exact (allGates j d).2
  | join f g ih jh => exact jh (follow a n f h) (ih h j)

/-- A deleted component lies in a unique open region at all its deep sites. -/
theorem location (a : Atlas (hex s) ps cs) (m : c∈cs) (n : b∈cs)
    (k : b≠c) (r : Division (hex s) qs) (t : cuts (hex s) qs=c.wall) :
    ∃q∈qs,(∀v,piece s b v → Deep q v) ∧
      ∀p∈qs,∀v,piece s b v → Deep p v → p=q := by
  obtain ⟨v,h⟩ := inhabitedPiece a n
  obtain ⟨q,l,j⟩ := r.get (allGates h.1 E).1
  have u := ownsStar r l h.1 (erased a m n k t h) j
  have all (w : V) (d : piece s b w) : Deep q w :=
    follows a m n k r t l (by rw [←identifies a n h];exact d) h u
  exact ⟨q,l,all,fun _ o w d f => deepUnique r o l (all w d) f⟩

theorem assigned (a : Atlas (hex s) ps cs) (m : c∈cs)
    (r : Division (hex s) qs) (u : Joins ps qs) (t : cuts (hex s) qs=c.wall)
    (l : q∈qs) (f : q∉ps) :
    ∃b∈cs,b≠c ∧ ∃v,piece s b v ∧ Deep q v := by
  obtain ⟨v,d,z,x,y⟩ := splitWitness a.toDivision r u l f
  obtain ⟨b,n,w⟩ := (a.trace v d).mp x
  have k : b≠c := by
    intro p;subst b
    have g : cuts (hex s) qs v d := by rw [t];exact w
    exact g.2 ⟨_,l,y⟩
  have h : piece s b v := ⟨z,d,w⟩
  exact ⟨_,n,k,_,h,ownsStar r l z (erased a m n k t h) y.1⟩

def OneSplit (ps qs : List Box) :=
  ∀p∈qs,∀q∈qs,p≠q → p∈ps ∨ q∈ps

theorem oneSplit (a : Atlas (hex s) ps [c,b]) (r : Division (hex s) qs)
    (u : Joins ps qs) (t : cuts (hex s) qs=c.wall) : OneSplit ps qs := by
  intro p l q j ne
  apply Classical.byContradiction;intro no
  have m : c∈[c,b] := by simp
  obtain ⟨d,v,h,x,i,e⟩ := assigned a m r u t l (fun z => no (.inl z))
  obtain ⟨o,w,y,z,f,g⟩ := assigned a m r u t j (fun z => no (.inr z))
  have eq : o=d := by simp at v w;grind
  subst o
  obtain ⟨_,_,_,uniq⟩ := location a m v h r t
  exact ne ((uniq _ l _ i e).trans (uniq _ j _ f g).symm)

#print axioms oneSplit

end Floor69
