import Plus.CrownRatio
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}

/-- The initial weight is m, the number of strips is n. No bound on the
    side length occurs in this list. -/
def ratioAfter : Nat → Int → Bool → Int → Int → Int × Int
  | 0,_,_,a,b => (a,b)
  | n+1,m,true,a,b => ratioAfter n (m-1) false (a*(m-1)) (b*m)
  | n+1,m,false,a,b => ratioAfter n (m-1) true a b

def appears (p : Nat) (m : Int) (u : Bool) (a b : Int) :=
  ∃n : Nat, (n:Int)+2≤m ∧ Six p (ratioAfter n m u a b).1 (ratioAfter n m u a b).2

theorem pass (f : Frame p k R W L) {u : Bool}
    (g : Walk (L*p) m x u) (e : Ratio R x a b) : appears p m u a b := by
  induction g generalizing a b with
  | stop l h => exact ⟨0,by omega,six f h e⟩
  | col l t _ ih =>
    obtain ⟨n,c,d⟩ := ih (shorten e (by omega) t)
    exact ⟨n+1,by omega,by simpa only [ratioAfter,Int.add_sub_cancel]⟩
  | row _ _ ih =>
    obtain ⟨n,c,d⟩ := ih e
    exact ⟨n+1,by omega,by simpa only [ratioAfter,Int.add_sub_cancel]⟩

def Possible (p : Nat) (k : Int) :=
  ∃m f, (m=k-1 ∨ m=k-2) ∧ appears p m f k 1

theorem oneReduction (f : Frame p k R W L)
    (g : Once (L*p) (.trap W ((p+24*k)*R)) k ts) (d : ts.Nodup) :
    Possible p k := by
  obtain ⟨i,b,t,h⟩ := collect f (by have:=f.kpos;omega) (Int.le_refl _) f.initialArea g d
  exact ⟨i,b,h.imp_right And.left,pass f t
    ⟨by have:=f.kpos;omega,by decide,by rw [f.width];grind⟩⟩

def AtMostOne (A w r m : Int) (ts : List Key) :=
  (ts.length:Int)=m ∧ (Free A (.trap w r) ts ∨ Once A (.trap w r) m ts)

theorem atMostOne {d : Row} {N : Int} (h : d∈rows) (grid : OnGrid d N)
    (data : Inputs d N w r A) (g : AtMostOne A w r d.k ts) (e : ts.Nodup) :
    Possible prime d.k := by
  obtain ⟨n,l,u⟩ := (primitive h).mp grid
  obtain ⟨rfl,rfl,rfl⟩ := (atSide h u).mp data
  rcases g with ⟨c,t|t⟩
  · exact False.elim (zeroCase h c t e)
  exact oneReduction (datum h l) t e

/-- This separates the six arithmetic tests from the proof that they suffice. -/
theorem oneBound {d : Row} (h : d∈rows) (no : ¬Possible prime d.k) :
    (∀ N w r A ts, OnGrid d N → Inputs d N w r A → AtMostOne A w r d.k ts → ¬ts.Nodup) ∧
    (OnGrid d (Strip.scale d) ∧ ∃w r A, Inputs d (Strip.scale d) w r A ∧ OnePair A w r d.k) :=
  ⟨fun _ _ _ _ _ g u t a => no (atMostOne h g u t a),sharp h⟩
end Count15
