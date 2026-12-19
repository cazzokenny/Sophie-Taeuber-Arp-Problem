import Plus.RectAlternate
open Poly Peel Contact
namespace Rect.Slope
set_option maxHeartbeats 1000000
variable {x y z w h : Rat} {xs : List Box} {n : Nat}

theorem addStrip (_a : 0<x) (b : 0<y) (c : 0<z) (l : z<x)
    (d : x*y=↑(n+2:Nat)) (e : z*y=↑(n+1:Nat))
    (r : z=x*(↑(n+1:Nat)*(↑(n+2:Nat):Rat)⁻¹)) (s : Built y z n xs) :
    Built x y (n+1) (⟨z,x,0,y⟩::xs.map Box.flip) := by
  refine ⟨by rw [List.length_cons,List.length_map,s.len],?_,?_,?_,?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|i
    · dsimp only [Box.w,Box.h];rw [cast1] at e;rw [cast2] at d;grind
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp i
    have g := s.good u hu
    simp only [Box.flip,Box.w,Box.h] at g ⊢;grind
  · intro f g;rw [cons,swapped s];dsimp only [weight];grind
  · obtain ⟨u,v,j,k,m⟩ := s.pair
    refine ⟨v,u,LastPair.add _ ?_ j.flip,?_,?_⟩
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      have f := s.short i hi
      intro q
      have z := congrArg Prod.snd q
      simp only [shape,Box.flip,Box.w,Box.h] at z f;grind
    · intro i
      rw [m (by omega),terminal,if_pos i,r];grind
    · intro i;rw [k (by omega),terminal,if_neg (by omega)]
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|i
    · dsimp only [Box.w];grind
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp i
    have g := s.good u hu
    dsimp only [Box.w,Box.flip];grind

theorem alternating (n : Nat) (lo : 1≤n)
    (a : 0<x) (b : 0<y) (d : x*y=↑(n+1:Nat)) : ∃ xs, Built x y n xs := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n;apply bisect a b;simpa using d
    obtain ⟨z,c,l,e,r⟩ := shrink a b n d
    obtain ⟨xs,f⟩ := ih (by omega) b c (by rw [Rat.mul_comm,e])
    exact ⟨_,addStrip a b c l d e r f⟩

theorem rowsFrom (h : proper xs)
    (f : ∀ g w, total xs (weight g w)=(g 1-g 0)*(w y-w 0)) : fills xs 0 y := by
  intro x a b g
  have q : total xs (weight (step x) g)=0-total xs (edge x g) := by
    rw [← sumZero xs (fun _ => 0) (fun _ _ => rfl),←minus]
    apply sumEq;intro e he;have := h _ he;unfold weight step edge;grind
  rw [f] at q
  rw [show step x 1=0 by unfold step;grind,show step x 0=1 by unfold step;grind] at q
  grind

def cap (n : Nat) (δ : Rat) : Tile := ⟨0,1,0,0,n,n+1+δ,1⟩
theorem capped {δ : Rat} (p : 0<δ) (u : δ<1) (h : proper xs) (f : fills xs 0 n) :
    Sector (n+1) δ (cap n δ) xs [] := by
  refine ⟨p,u,?_,rfl,h,by intro e hem;simp at hem,?_⟩
  · simp only [Thin.Tile.ok,cap];rw [show ((1:Nat):Rat)=1 by decide];grind
  · intro x g
    simp only [Thin.Tile.upper,Thin.Tile.lower,cap,outer,nil,cast1]
    by_cases a : 0≤x ∧ x<1
    · rw [if_pos a,if_pos a,if_pos a,f _ a.1 a.2]
      rw [show max (x-0) 0=x by grind,show max (0-x) 0=0 by grind,
        show (n:Rat)+2*δ*0=n by grind];grind
    rw [if_neg a,if_neg a,if_neg a,zeroSide h x a];grind
#print axioms alternating
end Rect.Slope
