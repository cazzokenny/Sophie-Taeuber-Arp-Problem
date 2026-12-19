import Plus.Threshold
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 2600000
theorem normal (p : Box) : (widths3 p).Perm [lo p,dim p-lo p-hi p,hi p] := by
  let a := X p;let b := Y p;let c := Z p
  have sort3 (x y z : Int) (t : x≤y) (w : y≤z)
      (eq : (widths3 p).Perm [x,y,z]) : (widths3 p).Perm [lo p,dim p-lo p-hi p,hi p] := by
    have perm := perm3 eq
    have e : lo p=x ∧ hi p=z ∧ dim p-lo p-hi p=y := by
      unfold lo hi dim
      rcases perm with l|l|l|l|l|l <;> omega
    rw [e.2.2,e.1,e.2.1];exact eq
  have g : (widths3 p).Perm [a,b,c] := .refl _
  have h : (widths3 p).Perm [b,c,a] := List.perm_append_comm (l₁:=[a]) (l₂:=[b,c])
  have u : (widths3 p).Perm [c,a,b] := List.perm_append_comm (l₁:=[a,b]) (l₂:=[c])
  by_cases ab : a≤b
  · by_cases bc : b≤c
    · exact sort3 _ _ _ ab bc g
    by_cases ac : a≤c
    · exact sort3 a c b ac (by omega) (u.trans (.swap _ _ _))
    exact sort3 c a b (by omega) ab u
  by_cases ac : a≤c
  · exact sort3 b a c (by omega) ac (g.trans (.swap _ _ _))
  by_cases bc : b≤c
  · exact sort3 b c a bc (by omega) h
  exact sort3 c b a (by omega) (by omega) (h.trans (.swap _ _ _))
theorem keyComplete {p q : Box} {s : Int} (pos : 0<s) (a : p.area=q.area) :
    Cong p q ↔ key s p=key s q := by
  refine ⟨fun h => conKey h s,?_⟩
  have same {i j : Int} (h : (i:Rat)/s=(j:Rat)/s) : i=j := by
    have e : (s:Rat)≠0 := by have := castPos pos;grind
    apply Rat.intCast_inj.mp
    rw [←Rat.div_mul_cancel (a:=(i:Rat)) e,h,Rat.div_mul_cancel e]
  intro h
  simp only [key,Prod.mk.injEq] at h
  have u := same h.1
  have v := same h.2.1
  have w := same h.2.2
  have e : hi p=hi q ∧ dim p=dim q := by omega
  apply permCong a
  apply (normal p).trans
  rw [e.1,e.2,w];exact (normal q).symm

def TwoPairs (s : Int) (n : Nat) (ps : List Box) : Prop :=
  Edge.EqualGrid s n ps ∧
  (∀ p∈ps, ∀ q∈ps, Cong p q ↔ key s p=key s q) ∧
  ∃ a b ts, a≠b ∧ a∈ts ∧ b∈ts ∧ ts.Nodup ∧ ts.length+2=n ∧
    (ps.map (key s)).Perm (a::b::ts)

theorem Names.uniq {qs us vs} (h : Names qs us) (g : Names qs vs) : us=vs := by
  induction h generalizing vs with
  | nil => cases g;rfl
  | cons a _ ih =>
    cases g with
    | cons b c =>
      rw [ih c,a.equal b rfl]

theorem twoBars {A w y : Rat} (pw : 0<w) (pa : 0<A) (mass : w*y=2*A) :
    Plan A w y 0 [bar A w,bar A w] := by
  have z : 0<A/w := by rw [Rat.div_def];exact Rat.mul_pos pa (Rat.inv_pos.mpr pw)
  have e : w*(A/w)=A := by rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  have f : Plan A w (A/w) 0 [bar A w] := base pw z (by grind) (by grind)
  exact split pw z (canc pw (by grind)) f f

namespace Data
variable {N m r : Nat} (d : Data N m r)
def raw (f : Option Bool) := descending (d.track f) 1 (d.height f-1)
def body (f : Option Bool) := (d.raw f).map (bar d.A)
def duplicate (f : Bool) := bar d.A (d.X f 2)
def twin (f : Bool) := d.body (some f)++[d.duplicate f]
theorem terminal (f : Bool) :
    Plan d.A (if f then 1 else d.W) (if f then d.W else 1) 0 (d.twin f) := by
  let q : Fr := if f then (1,1) else (3*m,N)
  let x : Rat := if f then 1 else d.W
  let y : Rat := if f then d.W else 1
  have m3 := d.nmin
  have h : Rest d.A 0 d.S m q x y := by
    have v := d.xStart f
    have w : d.X f m=x := by cases f <;> simp [X,x,Data.v,d.uStart]
    rw [w] at v
    have := d.weight;have := d.wp;have := d.pc;have := d.ws
    exact ⟨v,v.pos,by unfold y;split <;> grind,
      by unfold x y;split <;> grind,by unfold x S;split <;> grind,by unfold y S;split <;> grind⟩
  have e : 2+(m-2)=m := by omega
  have z : Rest d.A 0 d.S (2+(m-2)) q x y := by rw [e];exact h
  obtain ⟨us,u,v,b,r,_,_,t⟩ := walk d.emptyLaw 2 (by omega) (m-2) z
  have g := d.xLaw f
  have l := matchPeel d.emptyLaw g.pos (by intro i a k;have := g.product i a k;grind)
    2 (by omega) (m-2) (by omega) (q:=q) (by rw [e];exact d.xStart f)
  have j := b.uniq l.1
  have s := r.rx.equal l.2 rfl
  have eq : u*v=2*d.A := by have p := r.mass;simp at p;grind
  have k := t _ (twoBars r.cx d.pa eq)
  rw [j,s] at k
  have dec (i : Nat) :
      descending (d.X f) 1 (i+1)=descending (d.X f) 2 i ++ [d.X f 2] := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [descending,ih,descending,show 1+(i+1)+1=2+i+1 by omega];rfl
  have c : d.raw (some f)=descending (d.X f) 2 (m-2)++[d.X f 2] := by
    change descending (d.X f) 1 (m-1)=_
    rw [show m-1=m-2+1 by omega,dec]
  unfold twin body duplicate
  rw [c,List.map_append,List.append_assoc];exact k
#print axioms terminal
end Data
end Exact
