import Plus.RootMetric
open Std Lean.Grind Orientation.Four Frames39 Frames39.Minty Frames39.Slice
namespace Octant
set_option maxHeartbeats 1550000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {L : List I} {s : Vec I K} {F : Vec I K → Vec I K → K}

theorem pairLinear (L : List I) (s : Vec I K) : linear (pairing L s) := by
  intro x y t
  unfold pairing;rw [←sumScale,←totalPlus];apply congrArg (total L)
  funext i;unfold move;grind

def lift (L : List I) (s : Vec I K) (f : Vec I K → K) (x : Vec I K) :=
  f x+pairing L s x*f (fun _ => 0)
def familyAt (L : List I) (s : Vec I K) (F : Vec I K → Vec I K → K) (f : Vec I K → K) :=
  affine f ∧ family (cone s) F (lift L s f)

theorem liftAffine (L : List I) (s : Vec I K) {f : Vec I K → K} (p : affine f) :
    affine (lift L s f) := by
  intro x y t;unfold lift
  have m := pairLinear L s;rw [m,m.zero,p];grind

theorem basicAt {f : Vec I K → K} (p : affine f) (u : ∀ x,cone s x → lift L s f x≤0) :
    familyAt L s F f :=
  ⟨p,basic ⟨fun _ => 0,by intro i;grind⟩ (liftAffine _ _ p) u⟩

theorem coneAt (L : List I) (all : ∀ i,i∈L) (hs : signs s) (l : ∀ x,linear (F x)) :
    Cone (familyAt L s F) 1 := by
  have lim (x : Vec I K) (a : cone s x) (i : I) :
      -pairing L s x≤x i ∧ x i≤pairing L s x := by
    have h : s i*x i≤pairing L s x := (each L _ a).2 _ (all i)
    have b := a i
    rcases hs i with e|e <;> rw [e] at b h <;> grind
  refine ⟨fun _ u => u.1,?_,?_,?_,?_⟩
  · intro i;apply basicAt (by intro x y t;dsimp only [move];grind)
    intro x a;have := lim x a i;dsimp only [lift];grind
  · intro i;apply basicAt (by intro x y t;dsimp only [move];grind)
    intro x a;have := lim x a i;dsimp only [lift];grind
  · intro f g a b p q u v
    refine ⟨by intro x y t;dsimp only;rw [p.1,q.1];grind,?_⟩
    rw [show lift L s (fun x => a*f x+b*g x)=(fun x => a*lift L s f x+b*lift L s g x)
      by funext;dsimp only [lift];grind]
    exact combine (fun x _ => l x) (convexCone _) p.2 q.2 u v
  intro f p
  obtain ⟨af,_,y,hy,a,_,h⟩ := p
  have k := h y hy
  rw [(l y).subtract] at k
  let B := 1+pairing L s y
  have pos : 0<B := by
    have f0 : 0≤pairing L s y := (each L _ hy).1
    unfold B;grind
  let z := fun _ : I => (0:K)
  have m := af z y B⁻¹
  have eq : B*f (move z y B⁻¹)=lift L s f y := by
    rw [m,show B*(f z+B⁻¹*(f y-f z))=B*f z+B*B⁻¹*(f y-f z) by grind,
        Field.mul_inv_cancel (by grind)]
    unfold B z lift;grind
  refine ⟨move z y B⁻¹,?_⟩
  by_cases u : f (move z y B⁻¹)≤0
  · exact u
  have := OrderedRing.mul_lt_mul_of_pos_left (show 0<f (move z y B⁻¹) by grind) pos;grind
#print axioms coneAt
end Octant
