import RecordTransfer

/- 1. Recovery -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76
namespace Rebuild77
set_option maxHeartbeats 3200000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

def clipped (B : Int → Int) (i : Int) :=
  min (B i) (B ((i+5)%6)+B ((i+1)%6))

def unpackBox (B : Int → Int) : Box := ⟨-B 1,B 4,-B 3,B 0,-B 2,B 5⟩

theorem clipping (B : Int → Int) (i : Int) (l : i∈axes) :
    ContactOrder.level (Poly.tight (unpackBox B)) (Transfer76.axis i)=clipped B i := by
  simp only [axes,List.mem_cons,List.mem_nil_iff,or_false] at l
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Transfer76.axis,ContactOrder.level,ContactOrder.toNormal,Poly.tight,unpackBox,clipped] <;> omega

theorem inverseTurns (d : D) :
    rd (prev d)=nxt (rd d) ∧ rd (nxt d)=prev (rd d) := by cases d <;> decide

theorem saturate (ok : p.ok) (F : D → Int)
    (l : ∀d,H p d≤F d) (e : ∀d,0<length p d → F d=H p d) (d : D) :
    min (F d) (F (nxt d)+F (prev d))=H p d := by
  have z := lengthEq p d
  have i := l d;have j := l (prev d);have u := l (nxt d)
  have n := nonneg ok d
  by_cases b : 0<length p d
  · have := e d b;omega
  obtain ⟨x,y,_⟩ := skipped ok (d:=d) (by omega)
  rw [e _ x,e _ y];omega

include G in
theorem sharpBound (m : p∈ps) (d : D) :
    let F := limitsAt s ps ys vs M D0 p
    min (F d) (F (prev d)+F (nxt d))=H p (rd d) := by
  let F := limitsAt s ps ys vs M D0 p
  have h (j : D) := supports G.raw G.chart G.labels m (rd j)
  have z (j) : H p j≤F (rd j) ∧ (0<length p j → F (rd j)=H p j) := by
    have a := h j
    dsimp only at a
    rw [dd] at a
    exact ⟨a.1,a.2.2⟩
  have u := saturate (G.raw.input.placed.ok _ m) (fun i => F (rd i))
    (fun i => (z i).1) (fun i => (z i).2) (rd d)
  rw [dd,(inverseTurns (rd d)).1,(inverseTurns (rd d)).2,dd] at u
  exact u

theorem oneMore (d : D) (t : Int) : (shift t d+1)%6=shift t (nxt d) :=
  (shifted t (by cases d <;> decide)).symm

theorem sameBox {p q : Box}
    (h : ∀n∈axes,ContactOrder.level p (Transfer76.axis n)=ContactOrder.level q (Transfer76.axis n)) : p=q := by
  have eq (n : Int) (l : 0≤n ∧ n<6) := h n ((axisIff _).mpr l)
  have a := eq 0 (by decide)
  have b := eq 1 (by decide)
  have g := eq 2 (by decide)
  have e := eq 3 (by decide)
  have y := eq 4 (by decide)
  have z := eq 5 (by decide)
  cases p;cases q
  simp [Transfer76.axis,ContactOrder.toNormal,ContactOrder.level] at a b g e y z ⊢;omega

def decode (s : Int) (P : Positions) (i : Nat) := Poly.tight (unpackBox (bound s P i))
def rebuild (s : Int) (k : Nat) (P : Positions) := (List.range k).map (decode s P)

include G in
theorem decodeOne (g : Dissection s k ps) (l : xs.Perm vs) (u : 0≤t) (h : t<6) (m : p∈ps) :
    decode s (project ys M D0 t xs) (pos ys p)=orientedAt t p := by
  apply sameBox;intro n b
  obtain ⟨d,rfl⟩ := coversAxes t b
  rw [decode,clipping _ _ b,(matchesAxis u h p d).1,clipped,shiftPrev,oneMore,
    readBound G g l u h m,readBound G g l u h m,readBound G g l u h m]
  exact sharpBound G m d

include G in
theorem recoverList (g : Dissection s k ps) (l : xs.Perm vs) (u : 0≤t) (h : t<6) :
    rebuild s k (project ys M D0 t xs)=ys.map (orientedAt t) := by
  apply List.ext_getElem?
  intro i
  by_cases e : i<k
  · obtain ⟨m,b⟩ := needed g e G.chart
    have a := decodeOne G g l u h m
    rw [b] at a
    have w := lookup (G.chart.tiles.subset m)
    rw [b] at w
    rw [rebuild,List.getElem?_map,List.getElem?_map,List.getElem?_range e,w,
      Option.map_some,Option.map_some,a]
  have z := G.chart.tiles.length_eq
  have := g.count
  rw [List.getElem?_eq_none (by simp [rebuild];omega),List.getElem?_eq_none (by simp;omega)]

end Rebuild77

/- 2. IntegerOnly -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76
namespace Rebuild77
set_option maxHeartbeats 3200000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

/-- Reject a decoded list if an area is wrong, a tight box is invalid,
or a translation after any of the twelve frame actions identifies two tiles. -/
def pieceTest (s : Int) (k : Nat) (rs : List Box) : Bool :=
  rs.all (fun p => decide (p.ok ∧ (k:Int)*p.area=6*s^2)) &&
  (List.range k).all (fun i => (List.range k).all (fun j =>
    (List.range 12).all (fun n => !witness rs i j n)))

def trial (s : Int) (r k : Nat) (P : Positions) : Bool :=
  test s r P && pieceTest s k (rebuild s k P)

theorem pieceSound {rs : List Box} (g : Dissection s k ps) (b : SameLayout ps rs) :
    pieceTest s k rs=true := by
  have h := ContactOrder.placed g b
  simp only [pieceTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro p m
    have y := h.tiles _ m
    exact ⟨y.1,y.2.1⟩
  intro i _ j _ n _ v
  exact witness_sound v (ContactOrder.uniqueInFrame g b)

def small (s : Int) (v : V) := -s<v.x ∧ v.x<s ∧ -s<v.y ∧ v.y<s ∧ -s<v.z ∧ v.z<s

theorem bounded {P : Positions} (l : test s r P=true) :
    ∀x∈P,small s x.2 := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at l
  intro x m
  have t := l.1.1 _ m
  have a := t 0 (by decide)
  have b := t 4 (by decide)
  have e := t 5 (by decide)
  exact ⟨b.1,b.2,a.1,a.2,e⟩

/-- A certificate for the remaining task can check the original mixed
inequalities, the tighter integer reconstruction, or both. -/
def Possible (s : Int) (r k : Nat) (X : Table) :=
  ∃P : Positions,P.map Prod.fst=X ∧ (∀x∈P,small s x.2) ∧ trial s r k P=true ∧
    ∀i,i<k → ∃q,ModelRows k q (Bvec s P i)

theorem forget {X : Table} (h : Possible s r k X) : Feasible s r k X := by
  obtain ⟨P,e,_,b,l⟩ := h
  exact ⟨_,e,((Bool.and_eq_true _ _).mp b).1,l⟩

theorem actual (t0 : Floor69.Range k) (g : Dissection s k ps) :
    ∃r,4≤r ∧ r≤k ∧ ∃ws∈Polygon72.candidates r k,∀w,List.Perm w ws → ∀pin : Arc,
      ∃X∈fast r k pin w,Possible s r k X ∧
        ∃P : Positions,P.map Prod.fst=X ∧ SameLayout ps (rebuild s k P) ∧
          Contacts X (rebuild s k P) ∧ trial s r k P=true := by
  obtain ⟨c,f,r,ys,vs,M,D0,b,z,h⟩ := exhaustive t0 g
  refine ⟨r,b.chart.count.2.1,b.chart.count.2.2,_,z,?_⟩
  intro w l pin
  obtain ⟨xs,e,rfl⟩ := reorderMap l
  obtain ⟨t,u,j,o⟩ := h pin
  have y := o xs e
  rw [←fastEq] at y
  have a := (List.reverse_perm xs).trans e
  have k0 := verified b g a u j
  have v := recoverList b g a u j
  have s0 := same t b.chart.tiles
  have i := Transfer76.placed b g u j a.subset
  rw [←v] at s0 i
  have ok : trial s r k (project ys M D0 t xs.reverse)=true :=
    (Bool.and_eq_true _ _).mpr ⟨k0,pieceSound g s0⟩
  refine ⟨_,y,⟨_,tables _ _ _ _ _,bounded k0,ok,fun _ b0 => readRows b g a u j b0⟩,?_⟩
  exact ⟨_,tables _ _ _ _ _,s0,i,ok⟩

def Remaining (s : Int) (k : Nat) (keep : Table → Prop) :=
  ∀r,4≤r → r≤k → ∀ws∈Polygon72.candidates r k,∃w,List.Perm w ws ∧ ∃pin : Arc,
    ∀X∈fast r k pin w,Possible s r k X → keep X

theorem smallOrders (j : k=7 ∨ k=8) (h : ∀s,0<s → Remaining s k (fun _ => False)) :
    ¬Attainable k := by
  rintro ⟨s,ps,g⟩
  obtain ⟨r,l,b,w,z,f⟩ := actual (by unfold Floor69.Range;omega) g
  obtain ⟨ws,e,pin,n⟩ := h _ g.side _ l b _ z
  obtain ⟨_,m,x,_⟩ := f _ e pin
  exact n _ m x

def FinalCheck := ∀s : Nat,0<s → 3∣s → s≤504 → Remaining s 9 (Matches 9)

theorem sufficient (h : FinalCheck) : ContactOrder.Coverage := by
  intro s ps g j v _ _
  obtain ⟨r,l,b,w,z,f⟩ := actual (by unfold Floor69.Range;decide) g
  obtain ⟨ws,e,pin,n⟩ := h s (by have := g.side;omega) j v _ l b _ z
  obtain ⟨_,m,x,P,_,o,i,_⟩ := f _ e pin
  have len := (ContactOrder.placed g o).count
  obtain ⟨z,m,qs,k0,t⟩ := save i len (n _ m x)
  exact ⟨z,m,qs,Screen.composition o k0,t⟩

theorem nine (h : FinalCheck) {s : Nat} (g : Dissection s 9 ps) :
    504≤s ∧ (s=504 → ∃t∈layouts,SameLayout ps t) := ContactOrder.fromCoverage (sufficient h) g
#print axioms actual
#print axioms smallOrders
#print axioms nine
end Rebuild77
