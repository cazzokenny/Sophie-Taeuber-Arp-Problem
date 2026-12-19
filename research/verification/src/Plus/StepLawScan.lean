import Plus.StepLawCenter
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 2500000

def FitsMod (q n : Nat) (d e f i j : Int) :=
  ∃ X a b c : Int, (q:Int)^n∣X-d*a^2 ∧ (q:Int)^n∣X+i-e*b^2 ∧ (q:Int)^n∣X+(i+j)-f*c^2
def Affine (q : Nat) (d e f i j : Int) := ∀ n, FitsMod q n d e f i j

def scan (g : Int → Int → Bool) (m : Nat) (d e f i j : Int) :=
  (List.range m).any (fun a => g d a && g e (a+i) && g f (a+(i+j)))

variable {q : Nat} {d e f i j X Y a b c : Int}

theorem toAffine (h : ∃ X, PairAt q d e f i j X) : Affine q d e f i j := by
  obtain ⟨X,g,u,v⟩ := h
  intro n
  obtain ⟨x,l⟩ := g n
  obtain ⟨y,r⟩ := u n
  obtain ⟨z,s⟩ := v n
  exact ⟨X,x,y,z,l,r,s⟩

theorem scanIff {g : Int → Int → Bool} {m : Nat} :
    scan g m d e f i j=true ↔ ∃ a : Nat, a<m ∧ Accept g d e f i j a := by
  simp only [scan,List.any_eq_true,List.mem_range,Bool.and_eq_true,Accept,and_assoc]

def Same2 (d e : Int) := d%8=e%8 ∧ (d%2=0 → d%16=e%16)
def Same3 (d e : Int) := d%3=e%3 ∧ (d%3=0 → d%9=e%9)

theorem congr2 (l : Same2 d e) (r : X%128=Y%128) : at2 d X=at2 e Y := by
  obtain ⟨l,h⟩ := l
  have m := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp l
  have t : 16*d%128=16*e%128 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr;omega
  have v : 4*d%32=4*e%32 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr;omega
  unfold at2
  rw [show X%32=Y%32 by omega,show X%8=Y%8 by omega,show X%16=Y%16 by omega,
    show X%64=Y%64 by omega,r,l,v,t]
  by_cases a : d%2=1
  · rw [if_pos a,if_pos (show e%2=1 by omega)]
  have b := h (by omega)
  have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp b
  have u : 4*d%64=4*e%64 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr;omega
  rw [if_neg a,if_neg (show e%2≠1 by omega),b,u]

theorem congr3 (l : Same3 d e) (r : X%9=Y%9) : at3 d X=at3 e Y := by
  obtain ⟨l,h⟩ := l
  unfold at3;rw [r,l,show X%3=Y%3 by omega]
  by_cases a : e%3=0
  · rw [h (by omega)]
  rw [if_neg a,if_neg a]

theorem binary (k : Small i j) (u : ¬4∣d) (v : ¬4∣e) (w : ¬4∣f)
    (g : Same2 d a) (h : Same2 e b) (z : Same2 f c) :
    Affine 2 d e f i j ↔ scan at2 128 a b c i j=true := by
  rw [scanIff]
  constructor
  · intro t
    obtain ⟨X,x,y,r,l,m,n⟩ := t 7
    refine ⟨(X%128).toNat,by omega,?_⟩
    unfold Accept
    rw [←congr2 g (X:=X) (by omega),←congr2 h (X:=X+i) (by omega),
      ←congr2 z (X:=X+(i+j)) (by omega)]
    exact ⟨pass2 l,pass2 m,pass2 n⟩
  rintro ⟨X,_,r⟩
  apply toAffine
  apply center2 (X:=X) k u v w
  unfold Accept
  rw [congr2 g rfl,congr2 h rfl,congr2 z rfl]
  exact r

theorem ternary (k : Small i j) (u : ¬9∣d) (v : ¬9∣e) (w : ¬9∣f)
    (g : Same3 d a) (h : Same3 e b) (z : Same3 f c) :
    Affine 3 d e f i j ↔ scan at3 9 a b c i j=true := by
  rw [scanIff]
  constructor
  · intro t
    obtain ⟨X,x,y,r,l,m,n⟩ := t 2
    refine ⟨(X%9).toNat,by omega,?_⟩
    unfold Accept
    rw [←congr3 g (X:=X) (by omega),←congr3 h (X:=X+i) (by omega),
      ←congr3 z (X:=X+(i+j)) (by omega)]
    exact ⟨pass3 l,pass3 m,pass3 n⟩
  rintro ⟨X,_,r⟩
  apply toAffine
  apply center3 (X:=X) k u v w
  unfold Accept
  rw [congr3 g rfl,congr3 h rfl,congr3 z rfl]
  exact r
end Local05
