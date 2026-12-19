import RatioShape
import ReadTrace
open Poly Linear78 Search74 System75 Rebuild77
namespace Lock100
open Chart99
set_option maxHeartbeats 2100000

structure Double where
  D : Int
  targets : List Lock
  i : Nat
  j : Nat
  turn : Nat
  deriving Repr

def twins (X : Table) (k : Nat) (d : MapData) (a : Double) :=
 let f := shape X d a.D a.targets
 decide (a.i<a.j ∧ a.j<k ∧ a.turn<12 ∧ pairOK (f a.i) (f a.j) a.turn)

def verify (X : Table) (r k : Nat) (d : MapData) (a : Double) :=
  valid X d && pins X r k d a.D a.targets && twins X k d a

variable {s : Int} {r k : Nat} {P : Positions} {d : MapData}

theorem atIndex {i : Nat} (h : i<k) : (rebuild s k P)[i]?=some (decode s P i) := by
  simp [rebuild,h]

theorem unique (cfg : Context s r k P d) {i j t : Nat}
    (l : i<j) (m : j<k) (v : t<12) : ¬pairOK (decode s P i) (decode s P j) t := by
  intro a
  have b := (Bool.and_eq_true _ _ |>.mp cfg.areas).2
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp b i (List.mem_range.mpr (by omega))) j (List.mem_range.mpr m)) t
    (List.mem_range.mpr v)
  have w : witness (rebuild s k P) i j t=true := by
    rw [witness,atIndex (by omega),atIndex m]
    exact decide_eq_true ⟨l,a⟩
  rw [w] at h;contradiction

theorem collision (cfg : Context s r k P d) {a : Double}
    (h : pins (P.map Prod.fst) r k d a.D a.targets=true)
    (t : twins (P.map Prod.fst) k d a=true) : False := by
  have z : 0<a.D := (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1).1
  simp only [twins,decide_eq_true_eq] at t
  obtain ⟨l,m,v,e⟩ := t
  apply unique cfg l m v
  rw [←identify _ _ _ z,sameScale cfg h,sameScale cfg h,identify _ _ _ cfg.positive]
  exact e

theorem rejected {X : Table} {a : Double} (z : 0<s) (e : verify X r k d a=true) :
    ¬Possible s r k X := by
  rintro ⟨P,rfl,_,y,m⟩
  obtain ⟨t,w⟩ := (Bool.and_eq_true _ _ |>.mp y)
  simp only [verify,Bool.and_eq_true] at e
  exact collision (P:=P) (r:=r) (k:=k) (d:=d) ⟨z,⟨t,m⟩,e.1.1,w⟩ e.1.2 e.2

def readLock : Reader Lock
 | n::l => do
    let (a,r) ← Chart99.readBound l
    let (b,t) ← Chart99.readBound r
    return (⟨n,a,b⟩,t)
 | _ => none

def decodePair (l : Tape) : Option (MapData × Double) := do
  let (d,D::i::j::t::L) ← readData l | none
  let (a,[]) ← readN readLock d.refs.length L | none
  return (d,⟨D,a,i.toNat,j.toNat,t.toNat⟩)

#print axioms rejected
end Lock100
