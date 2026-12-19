import Plus.CrownMod
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}
variable {q : Nat}

def Case (t : Bool) (i j : Int) := 1≤i ∧ i≤2 ∧ 1≤j ∧ j≤2 ∧ (t=true → i=1)

theorem possibleCase (h : Six p a b) :
    ∃t i j, Case t i j ∧ Root (Equation t (24*a^2) (p*b^2) i j) := by
  rcases h with ⟨j,l,r,e⟩|⟨i,j,l,r,u,v,e⟩
  · exact ⟨true,1,j,⟨by decide,by decide,l,r,fun _ => rfl⟩,e⟩
  exact ⟨false,i,j,⟨l,r,u,v,by simp⟩,e⟩

def UnitPair (q : Nat) (r : Int × Int) :=
  0<r.1 ∧ 0<r.2 ∧ ¬(q:Int)∣r.1 ∧ ¬(q:Int)∣r.2

theorem factors (h : Poly.IsPrime q) {u : Bool} {n : Nat} (p : (n:Int)+1≤m)
    (l : m<q) (t : UnitPair q (a,b)) :
    UnitPair q (ratioAfter n m u a b) := by
  induction n generalizing m u a b with
  | zero => exact t
  | succ n ih =>
    cases u
    · exact ih (u:=true) (m:=m-1) (by omega) (by omega) t
    obtain ⟨j,g,v,w⟩ := t
    exact ih (u:=false) (a:=a*(m-1)) (b:=b*m) (m:=m-1) (by omega) (by omega)
      ⟨Int.mul_pos j (by omega),Int.mul_pos g (by omega),
       prod h v (interval (by omega) (by omega)),prod h w (interval (by omega) l)⟩

/-- Each test is made at a modulus of its own. An unreduced width suffices. -/
def Rejected (p : Nat) (k : Int) (t : Bool) (i j : Int) (z : Int × Int) :=
  ∃ q : Nat, ∃ d : Int, Poly.IsPrime q ∧ k<q ∧ 24<(q:Int) ∧ ¬(q:Int)∣(p:Int) ∧
    0≤d ∧ d<q ∧ Same q (24*z.1^2) (d*(p*z.2^2)) ∧ ¬FieldTest q t d i j

def Cleared (p : Nat) (k : Int) :=
  ∀ m : Int, m=k-1 ∨ m=k-2 → ∀ u : Bool, ∀ n : Nat, (n:Int)+2≤m →
    ∀ t i j, Case t i j → Rejected p k t i j (ratioAfter n m u k 1)

theorem noPossible (e : Cleared p k) : ¬Possible p k := by
  rintro ⟨m,u,r,n,l,f⟩
  obtain ⟨t,i,j,b,g⟩ := possibleCase f
  obtain ⟨q,d,h,y,o,a,_,_,s,w⟩ := e m r u n l t i j b
  have v := factors (u:=u) (n:=n) (m:=m) (a:=k) (b:=1) h (by omega) (by omega)
    ⟨by dsimp;omega,by dsimp;decide,interval (by dsimp;omega) y,interval (by dsimp;decide) (by dsimp;omega)⟩
  exact w (fieldNecessary h (prod h a (Zig.noSq h v.2.2.2))
    (prod h (interval (by decide) o) (Zig.noSq h v.2.2.1)) s g)

/-- Remaining hypothesis for Study 15.02 is exclusively finite modular arithmetic. -/
theorem criterion {d : Row} (h : d∈rows) (test : Cleared prime d.k) :
    (∀ N w r A ts, OnGrid d N → Inputs d N w r A → AtMostOne A w r d.k ts → ¬ts.Nodup) ∧
    (OnGrid d (Strip.scale d) ∧ ∃w r A, Inputs d (Strip.scale d) w r A ∧ OnePair A w r d.k) :=
  oneBound h (noPossible test)
end Count15
