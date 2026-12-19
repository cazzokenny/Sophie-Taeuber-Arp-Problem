import Plus.MintyCone
open Std Lean.Grind Orientation.Four
namespace Frames39.Minty
open Slice
set_option maxHeartbeats 1700000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
abbrev Vec (I K : Type) := I → K
def segment (u v : Vec I K) (t : K) := move u (diff v u) t
def convex (C : Vec I K → Prop) :=
  ∀ u v t,C u → C v → 0≤t → t≤1 → C (segment u v t)
def determined (C : Vec I K → Prop) :=
  ∀ x,(∀ f,affine f → (∀ y,C y → f y≤0) → f x≤0) → C x
def linear (f : Vec I K → K) :=
  ∀ x y t,f (move x y t)=f x+t*f y
def family (C : Vec I K → Prop) (F : Vec I K → Vec I K → K) (f : Vec I K → K) :=
  affine f ∧ ∃ y,C y ∧ ∃ a,0≤a ∧ ∀ x,C x → f x≤a*F x (diff y x)

variable {C : Vec I K → Prop} {F : Vec I K → Vec I K → K} {f : Vec I K → K}
theorem linear.zero (r : linear f) : f (fun _ => 0)=0 := by
  have g := r (fun _ => 0) (fun _ => 0) 1
  rw [show move (fun _ : I => (0:K)) (fun _ => 0) 1=(fun _ => 0) by
    funext;unfold move;grind] at g;grind
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem linear.subtract (r : linear f) (u v : Vec I K) :
    f (diff u v)=f u-f v := by
  rw [show diff u v=move u v (-1) by funext;unfold move diff;grind,r];grind

theorem ratio {u v : K} (a : 0≤u) (b : 0≤v) :
    ∃ t, 0≤t ∧ t≤1 ∧ (u+v)*t=v := by
  by_cases g : u+v=0
  · exact ⟨0,by grind,by grind,by grind⟩
  let t := v*(u+v)⁻¹
  have h : (u+v)*t=v := by
    rw [show (u+v)*t=v*((u+v)⁻¹*(u+v)) by unfold t;grind,Field.inv_mul_cancel g];grind
  have p : 0<u+v := by grind
  refine ⟨t,?_,?_,h⟩
  · by_cases k : 0≤t
    · exact k
    have := OrderedRing.mul_lt_mul_of_pos_left (show t<0 by grind) p;grind
  by_cases k : t≤1
  · exact k
  have := OrderedRing.mul_lt_mul_of_pos_left (show 1<t by grind) p;grind

theorem basic (ne : ∃ x,C x) (r : affine f) (h : ∀ x,C x → f x≤0) :
    family C F f := by
  obtain ⟨x,hx⟩ := ne
  exact ⟨r,x,hx,0,by grind,fun y hy => by have := h y hy;grind⟩

theorem combine (l : ∀ x,C x → linear (F x)) (v : convex C)
    {g : Vec I K → K} {a b : K} (p : family C F f) (q : family C F g) (pa : 0<a) (pb : 0<b) :
    family C F (fun x => a*f x+b*g x) := by
  obtain ⟨f0,y,hy,u,hu,m⟩ := p
  obtain ⟨g0,z,hz,w,hw,n⟩ := q
  have r : 0≤a*u := by have := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0≤a by grind);grind
  have s : 0≤b*w := by have := OrderedRing.mul_le_mul_of_nonneg_left hw (show 0≤b by grind);grind
  obtain ⟨t,ta,tb,eq⟩ := ratio r s
  refine ⟨?_,_,v y z _ hy hz ta tb,a*u+b*w,by grind,?_⟩
  · intro x y t;dsimp only;rw [f0,g0];grind
  intro x hx
  have i := OrderedRing.mul_le_mul_of_nonneg_left (m x hx) (show 0≤a by grind)
  have j := OrderedRing.mul_le_mul_of_nonneg_left (n x hx) (show 0≤b by grind)
  have e := l x hx
  have k : F x (diff (segment y z t) x)=F x (diff y x)+t*(F x (diff z x)-F x (diff y x)) := by
    unfold segment;rw [e.subtract,e,e.subtract,e.subtract,e.subtract];grind
  rw [k,show (a*u+b*w)*(F x (diff y x)+t*(F x (diff z x)-F x (diff y x)))=
    (a*u+b*w)*F x (diff y x)+((a*u+b*w)*t)*(F x (diff z x)-F x (diff y x)) by grind,eq];grind

theorem makeCone (ne : ∃ x,C x) (l : ∀ x,C x → linear (F x)) (v : convex C)
    {B : K} (bounds : ∀ x,C x → ∀ i,-B≤x i ∧ x i≤B) : Cone (family C F) B := by
  refine ⟨fun _ h => h.1,?_,?_,fun _ _ _ _ => combine l v,?_⟩
  · intro i;apply basic ne (by intro x y t;dsimp only [move];grind)
    intro x h;have := bounds x h i;grind
  · intro i;apply basic ne (by intro x y t;dsimp only [move];grind)
    intro x h;have := bounds x h i;grind
  intro f p
  obtain ⟨_,y,hy,a,_,g⟩ := p
  have b := g y hy;have z := l y hy;rw [z.subtract] at b
  exact ⟨y,by grind⟩
#print axioms makeCone
end Frames39.Minty
