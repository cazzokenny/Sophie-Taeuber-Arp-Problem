import Plus.FiveLimit
import Plus.FiveMod
namespace Five
set_option maxHeartbeats 2000000
def Ends (p : Co) := val 0 p < 0 ∧ 0<val 1 p ∨ val 1 p < 0 ∧ 0<val 0 p
variable {p : Co} {r δ ε : Rat}

theorem approach (ends : Ends p) (h : Small p (fun t => (t-r)^2))
    (d : 0<δ) (e : 0<ε) :
    ∃ t, UnitI t ∧ -ε<val t p ∧ val t p<ε ∧ -δ<t-r ∧ t-r<δ := by
  obtain ⟨c,m,k⟩ := h (δ*δ) (Rat.mul_pos d d)
  obtain ⟨t,u,v,w⟩ := grid p ends (show 0<min ε c by grind)
  have b := k t u (by grind) (by grind)
  refine ⟨t,u,by grind,by grind,?_,?_⟩
  · by_cases y : -δ<t-r
    · exact y
    have := Rat.mul_le_mul_of_nonneg_left (show δ≤r-t by grind) (Rat.le_of_lt d)
    have := Rat.mul_le_mul_of_nonneg_right (show δ≤r-t by grind) (show 0≤r-t by grind)
    grind
  · by_cases y : t-r<δ
    · exact y
    have := Rat.mul_le_mul_of_nonneg_left (show δ≤t-r by grind) (Rat.le_of_lt d)
    have := Rat.mul_le_mul_of_nonneg_right (show δ≤t-r by grind) (show 0≤t-r by grind)
    grind

theorem rootOf (ends : Ends p) (h : Small p (fun t => (t-r)^2)) : val r p=0 := by
  have u : UnitI r := by
    by_cases a : r<0
    · obtain ⟨t,⟨l,_⟩,_,_,_,k⟩ := approach ends h (show 0< -r by grind) (show (0:Rat)<1 by decide)
      grind
    by_cases b : 1<r
    · obtain ⟨t,⟨_,l⟩,_,_,k,_⟩ := approach ends h (show 0<r-1 by grind) (show (0:Rat)<1 by decide)
      grind
    exact ⟨by grind,by grind⟩
  obtain ⟨M,m,f⟩ := lipschitz p 1
  have approx : ∀ E : Rat, 0<E → -E<val r p ∧ val r p<E := by
    intro E e
    obtain ⟨b,i,j⟩ := tiny e (show (0:Rat)<2 by decide)
    obtain ⟨l,n,o⟩ := tiny i m
    obtain ⟨t,a,y,z,v,w⟩ := approach ends h n i
    by_cases b' : t≤r
    · have := f t r a (by have := u.1;grind) u.2 b'
      have := Rat.mul_lt_mul_of_pos_left (show r-t<l by grind) m
      grind
    have := f r t u (by have := a.1;grind) a.2 (by grind)
    have := Rat.mul_lt_mul_of_pos_left w m
    grind
  by_cases b : val r p<0
  · have := approx (-val r p) (by grind);grind
  by_cases c : 0<val r p
  · have := approx _ c;grind
  grind

theorem noAffine {m : Nat} (ends : Ends p) (q : 1<m) (z : Avoid p m)
    {s α β X B : Rat} (a : 0<s) (b : 0<β)
    (u : Small p (fun t => (s*(α+β*t)-X*B)^2)) : False := by
  let r := (X*B-s*α)/(s*β)
  have t := Rat.mul_pos a b
  have y : r*(s*β)=X*B-s*α := Rat.div_mul_cancel (by grind)
  apply noRoot q z r
  apply rootOf ends
  apply Small.divide (Rat.mul_pos t t)
  apply u.less
  intro x _
  have k : s*β*(x-r)=s*(α+β*x)-X*B := by grind
  rw [←k];grind
end Five
