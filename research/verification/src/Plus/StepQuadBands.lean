import Plus.StepQuadStripes
open Poly HalfNet
namespace Quad05
open HalfNet.D
set_option maxHeartbeats 3000000
variable {ps : List Box} {v w u : V} {P p q r : Box} {d e : D}

def bands (v w : V) (t : Cell) : Nat :=
  if t.x<v.x ∧ t.z<v.z then 0
  else if w.x≤t.x ∧ w.z≤t.z then 1
  else if v.y≤t.y then 2 else 3

theorem hStripes (g : Web P ps) (r : Link P ps v w E) :
    Stripes P ps (bands v w) := by
  obtain ⟨a,b,c,f,u,k⟩ := r
  simp [fan,rev] at f u
  simp only [toward] at c
  constructor
  · intro p l t e x y
    have hp := g.ok p l
    have a1 := f.1 p l
    have a2 := f.2 p l
    have b1 := u.1 p l
    have b2 := u.2 p l
    have ab := k p l
    have opts : (p.b≤v.x ∧ p.f≤v.z) ∨ (w.x≤p.a ∧ w.z≤p.e) ∨
        (v.y≤p.c ∧ p.b≤w.x ∧ v.z≤p.e) ∨ (p.d≤v.y ∧ v.x≤p.a ∧ p.f≤w.z) := by
      simp only [Box.ok,stopAt,rev,V.z] at hp a1 a2 b1 b2 ab ⊢
      omega
    simp only [Box.has,bands,V.z] at opts x y ⊢
    rcases opts with o|o|o|o <;> grind
  · exact ⟨_,(beginAt a W).1,by simp only [bands,A,V.z];grind⟩
  · exact ⟨_,(beginAt b E).1,by simp only [bands,A,V.z];grind⟩
  · exact ⟨_,(beginAt a E).1,by simp only [bands,A,V.z];grind⟩
  · exact ⟨_,(beginAt a S).1,by simp only [bands,A,V.z];grind⟩

def SumRule (x y z : Int) := x+y=z

def Twin (x y z : Int) (t a : Cell) :=
  t.x+a.x+1=x ∧ t.y+a.y+1=y ∧ t.z+a.z+1=z

def Fits (x y z : Int) (F : Cell → Nat) (i j : Nat) :=
  ∀ t a,Twin x y z t a → F t=i → F a=j

theorem bandZero {t : Cell} :
    bands v w t=0 ↔ t.x<v.x ∧ t.z<v.z := by
  unfold bands;split <;> grind

theorem bandOne {t : Cell} (e : toward v E w) :
    bands v w t=1 ↔ w.x≤t.x ∧ w.z≤t.z := by
  simp only [toward] at e
  unfold bands;split <;> grind

theorem bandTwo {t : Cell} (e : toward v E w) :
    bands v w t=2 ↔ v.y≤t.y ∧ t.x<w.x ∧ v.z≤t.z := by
  have := t.low;have := t.high
  simp only [toward] at e
  simp only [bands,V.z]
  split <;> grind

theorem bandThree {t : Cell} (e : toward v E w) :
    bands v w t=3 ↔ t.y<v.y ∧ v.x≤t.x ∧ t.z<w.z := by
  have := t.low;have := t.high
  simp only [toward] at e
  simp only [bands,V.z]
  split <;> grind

/-- The ends are nested under the half-turn when the two offsets
have matching signs. With opposite signs the middle sectors are nested. -/
theorem belt {x y z : Int} (h : SumRule x y z) (e : toward v E w) :
    Fits x y z (bands v w) 0 1 ∨ Fits x y z (bands v w) 1 0 ∨
    Fits x y z (bands v w) 2 3 ∨ Fits x y z (bands v w) 3 2 := by
  by_cases a : v.x+w.x≤x
  · by_cases b : v.z+w.z≤z
    · left;intro t r g k
      rw [bandZero] at k;rw [bandOne e]
      unfold Twin at g;omega
    right;right;left;intro t r g k
    rw [bandTwo e] at k;rw [bandThree e]
    simp only [V.z,SumRule,toward,Twin] at *;omega
  by_cases b : z≤v.z+w.z
  · right;left;intro t r g k
    rw [bandOne e] at k;rw [bandZero]
    unfold Twin at g;omega
  right;right;right;intro t r g k
  rw [bandThree e] at k;rw [bandTwo e]
  simp only [V.z,SumRule,toward,Twin] at *;omega

end Quad05
