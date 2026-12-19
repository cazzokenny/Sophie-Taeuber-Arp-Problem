import Plus.Step68Comparison
namespace Fixed68
open Seam68 Cut68
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
abbrev Node := Fin 12
abbrev Link := Fin 22
def endpoints : List (Node × Node) := [
  ⟨0,2⟩, ⟨0,3⟩, ⟨0,4⟩, ⟨0,5⟩, ⟨2,1⟩, ⟨5,1⟩, ⟨6,1⟩, ⟨7,1⟩, ⟨3,2⟩, ⟨4,3⟩, ⟨8,3⟩, ⟨4,9⟩, ⟨5,6⟩, ⟨6,7⟩, ⟨6,9⟩, ⟨8,7⟩, ⟨10,7⟩, ⟨11,7⟩, ⟨11,8⟩, ⟨9,10⟩, ⟨9,11⟩, ⟨10,11⟩]
def s (i : Link) := (endpoints.getD i.val (0,0)).1
def t (i : Link) := (endpoints.getD i.val (0,0)).2
def levels : List Rat := [0, 1, 9/10, 63/80, 21/160, 1/12, 7/40, 287/320, 399/640, 189/640, 1519/3840, 2667/5120]
def widths : List Rat := [5/99, 40/693, 80/231, 6/11, 5/11, 6/121, 20/363, 160/363, 40/99, 16/231, 64/231, 64/231, 60/121, 160/2541, 320/847, 64/385, 384/4235, 512/4235, 512/1155, 384/847, 512/2541, 1536/4235]
def z (v : Node) := levels.getD v.val 0
def w (i : Link) := widths.getD i.val 0
def edges := List.finRange 22

theorem entries : ∀ i : Link, 0<rise s t z i ∧ 0<w i ∧ area s t z w i=1/22 :=
  by decide +kernel
theorem balances : ∀ v : Node, flow s t w edges v=if v=0 then 1 else if v=1 then -1 else 0 :=
  by decide +kernel
theorem reference : z 0=0 ∧ z 1=1 ∧ s 10=8 ∧ t 10=3 ∧ s 11=4 ∧ t 11=9 ∧
    rise s t z 10=21/128 ∧ rise s t z 11=21/128 ∧ w 10=64/231 ∧ w 11=64/231 :=
  by decide +kernel
theorem rigid {y : Node → Rat} {v : Link → Rat}
    (p : y 0=0) (q : y 1=1)
    (h : ∀ i, 0<rise s t y i ∧ 0<v i ∧ area s t y v i=1/22)
    (k : ∀ j, j≠0 → j≠1 → flow s t v edges j=0) :
    ∀ i, rise s t y i=rise s t z i ∧ v i=w i := by
  have f : Match s t y z v w edges := by
    intro j
    by_cases a : j=0
    · subst j;exact .inl (p.trans reference.1.symm)
    by_cases b : j=1
    · subst j;exact .inl (q.trans reference.2.1.symm)
    exact .inr (by rw [k j a b,balances,if_neg a,if_neg b])
  have e (i : Link) : ordinary s t y z v w i :=
    ⟨⟨(h i).1,(h i).2.1⟩,⟨(entries i).1,(entries i).2.1⟩,(h i).2.2.trans (entries i).2.2.symm⟩
  intro i
  exact seam f (fun a _ => .inr (e a)) (i:=i) (by simp [edges]) (e i)

theorem forcedPair {y : Node → Rat} {v : Link → Rat}
    (p : y 0=0) (q : y 1=1)
    (h : ∀ i, 0<rise s t y i ∧ 0<v i ∧ area s t y v i=1/22)
    (k : ∀ j, j≠0 → j≠1 → flow s t v edges j=0) :
    rise s t y 10=21/128 ∧ rise s t y 11=21/128 ∧ v 10=64/231 ∧ v 11=64/231 := by
  have f := rigid p q h k
  rw [(f 10).1,(f 11).1,(f 10).2,(f 11).2]
  exact reference.2.2.2.2.2.2
end Fixed68
