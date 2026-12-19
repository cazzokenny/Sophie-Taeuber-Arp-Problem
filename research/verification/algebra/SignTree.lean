import AreaLink
open Linear78 Search74 System75 Rebuild77
namespace Chart99
set_option maxHeartbeats 2200000
variable {s : Int} {r k : Nat} {P : Positions} {d : MapData} {B : DB}

/-- A free split retains equality on both sides. A forced sign is
admitted only after the opposite closed half has been excluded. -/
inductive Tree where
 | leaf (a : Leaf)
 | forced (j : Ray) (b : Bound) (next : Tree)
 | split (j : Ray) (lo hi : Tree)
 | cut (b : Bound)
 deriving Repr

def walk (B : DB) (X : Table) (r k : Nat) (d : MapData) : Tree → List Form → Bool
 | .leaf a,L => link B X k d L a
 | .forced j b next,L =>
   let f := project d j
   force X r k d f b && walk B X r k d next (f::L)
 | .split j lo hi,L =>
   let f := project d j
   walk B X r k d lo (times (-1) f::L) && walk B X r k d hi (f::L)
 | .cut w,_ => assumes X r k d w

def accepts (B : DB) (X : Table) (r k : Nat) (d : MapData) (q : Tree) :=
  valid X d && walk B X r k d q (strict d X ++ weak d X r)

theorem walkSound (cfg : Context s r k P d) (b : Checked B) (q : Tree) {L : List Form}
    (h : HoldsAll s (free s P d) L)
    (u : walk B (P.map Prod.fst) r k d q L=true) : False := by
  induction q generalizing L with
  | leaf a => exact noLeaf cfg h b u
  | cut w => exact eliminates cfg u
  | forced j p next ih =>
    rw [walk,Bool.and_eq_true] at u
    have e := sign cfg u.1
    exact ih (List.forall_mem_cons.mpr ⟨Int.le_of_lt e,h⟩) u.2
  | split j lo hi ih il =>
    rw [walk,Bool.and_eq_true] at u
    by_cases e : 0≤eval s (free s P d) (project d j)
    · exact il (List.forall_mem_cons.mpr ⟨e,h⟩) u.2
    apply ih _ u.1
    exact List.forall_mem_cons.mpr ⟨by rw [valTimes];omega,h⟩

theorem reject (z : 0<s) (b : Checked B) {X : Table} {q : Tree}
    (u : accepts B X r k d q=true) : ¬ Possible s r k X := by
  rintro ⟨P,rfl,_,a,g⟩
  obtain ⟨t,p⟩ := Bool.and_eq_true _ _ |>.mp a
  obtain ⟨v,f⟩ := Bool.and_eq_true _ _ |>.mp u
  have cfg : Context s r k P d := ⟨z,⟨t,g⟩,v,p⟩
  exact walkSound cfg b q (seeds cfg) f

#print axioms reject
end Chart99
