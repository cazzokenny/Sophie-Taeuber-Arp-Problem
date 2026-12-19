import Comparison

open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85 Balance93
namespace Motion94
set_option maxHeartbeats 2600000
variable {s t : Int} {k r i : Nat} {ps ys rs qs : List Box} {c : Graph} {f : V → Box}
variable {p q : Box} {v w : V} {vs xs : List V} {M : V → Word} {d : D}
variable {D0 : V → Box → D} {X : Table}


def view (a : Pick) : ContactOrder.Dart := (a.a,a.b,axis a.d)

def Preserves (X : Table) (π : List Nat) (j : Nat) :=
  ∀a∈X.flatten,∃e∈X.flatten,reads π j e (view a)

def Moves (k : Nat) (X : Table) :=
  ∃π : List Nat,π.Perm (List.range k) ∧ ∃j,j<12 ∧ Preserves X π j ∧
    ∃i a,i<a ∧ a<k ∧ π[i]?=some a

theorem indexAt {π : List Nat} {a : Nat} (rs : List Box) (j : Nat) (h : π[i]?=some a) :
    atId (arrange rs π j) i=Poly.oriented (atId rs a) j := by
  rw [atId,arrange,List.getElem?_map,h];rfl

theorem preserves {π : List Nat} {j : Nat} (a : Contacts X rs) (b : Preserves X π j) :
    Contacts X (arrange rs π j) := by
  intro t m
  obtain ⟨e,h,u⟩ := b t m
  have y := a _ h
  simp only [view] at u
  rcases u with ⟨p,q,x⟩|⟨p,q,x⟩ <;>
    rw [indexAt rs j p,indexAt rs j q,levelPull,levelPull,pullOpp,x]
  · exact y
  have e0 (n : Axis) : ContactOrder.opp (ContactOrder.opp n)=n := by cases n <;> rfl
  rw [e0,Int.add_comm]
  exact y

/-- The conclusion uses perfection only at the last step. It rules
out a nontrivial permutation of tile names under any common frame. -/
theorem noMotion (g : Dissection s k ps) (e : SameLayout ps rs)
    (u : Contacts X rs) (h : Fixed ps rs k X) : ¬Moves k X := by
  rintro ⟨π,p,j,_,m,i,a,l,b,t⟩
  have c := (ContactOrder.placed g e).count
  have n := h _ (Screen.composition e (arranged j c p)) (preserves u m) i (by omega)
  rw [indexAt rs j t] at n
  have o := Cong.trans n (orientation (atId rs a) j).symm
  have ib : i<rs.length := by omega
  have ab : a<rs.length := by omega
  rw [atId,atId,List.getElem?_eq_getElem ib,List.getElem?_eq_getElem ab] at o
  exact List.pairwise_iff_getElem.mp (ContactOrder.uniqueInFrame g e) i a ib ab l o

structure Witness where
  disk : Nat
  serial : Nat
  π : List Nat
  j : Nat
  i : Nat
  a : Nat
  X : Table

def test (k : Nat) (t : Witness) : Bool :=
  t.π.isPerm (List.range k) && decide (t.j<12 ∧ t.i<t.a ∧ t.a<k ∧ t.π[t.i]?=some t.a) &&
    t.X.flatten.all fun a => t.X.flatten.any fun e => Ledger81.detects t.π t.j e (view a)

theorem checked {t : Witness} (h : test k t=true) : Moves k t.X := by
  simp only [test,Bool.and_eq_true,List.isPerm_iff,decide_eq_true_eq,
    List.all_eq_true,List.any_eq_true,Ledger81.detects] at h
  obtain ⟨⟨a,b,c,d,e⟩,m⟩ := h
  exact ⟨_,a,_,b,m,_,_,c,d,e⟩

theorem retrieved {W : List Witness} (v : W.all (test k)=true) (m : X∈W.map Witness.X) :
    Moves k X := by
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp m
  exact checked (List.all_eq_true.mp v e h)

#print axioms noMotion
#print axioms checked
end Motion94
