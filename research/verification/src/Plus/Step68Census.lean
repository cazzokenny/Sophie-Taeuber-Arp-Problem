import Poly.Tables
namespace Grid68
open Mondrian
set_option maxHeartbeats 1500000
def radix : Nat := 1208925819614629174706176
def project (k : Nat) : Rect :=
  ⟨k%radix,(k/radix)%radix,(k/radix^2)%radix,(k/radix^3)%radix⟩
def unpack : Nat → Nat → List Rect
  | 0,_ => []
  | n+1,k => project k::unpack n (k/radix^4)
def den : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*den n
structure Record where
  n : Nat
  w : Nat
  free : Bool
  code : Nat
def data (a : Record) := unpack a.n a.code
def test (a : Record) : Bool :=
  let l := data a
  l.all (valid (den a.n) a.n) && separated l &&
    (widths l == a.w) && (unaligned l == a.free)
def admissible (a : Record) : Bool := decide (5≤a.n ∧ a.n≤23 ∧ a.w<a.n ∧
    (a.free=true → (a.n=20 ∧ a.w=10) ∨ (a.n=22 ∧ a.w=18)))
def batch (l : List Record) := l.all (fun a => test a && admissible a)
def survivors (l : List Record) := (l.filter (fun a => a.free)).map (fun a => (a.n,a.w))
def Audit (l : List Record) (k : Nat) (u : List (Nat × Nat)) :=
  l.length=k ∧ batch l=true ∧ survivors l=u
instance (l : List Record) (k : Nat) (u : List (Nat × Nat)) : Decidable (Audit l k u) := by
  unfold Audit;infer_instance

theorem merge {l r : List Record} {n m : Nat} {a b : List (Nat × Nat)}
    (h : Audit l n a) (p : Audit r m b) : Audit (l++r) (n+m) (a++b) := by
  obtain ⟨q,e,f⟩ := h;obtain ⟨s,t,g⟩ := p
  unfold Audit batch survivors at *
  rw [List.length_append,q,s,List.all_append,e,t,List.filter_append,List.map_append,f,g]
  exact ⟨rfl,rfl,rfl⟩
end Grid68
