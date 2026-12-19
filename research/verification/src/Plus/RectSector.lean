import Plus.RectNormalize
open Contact Poly Peel
namespace Rect.Slope
set_option maxHeartbeats 1100000
variable {k n p : Nat} {X Y u v δ : Rat} {xs ys : List Box} {e : Box} {t : Tile}
def shape (e : Box) := (e.w,e.h)
def twice (xs : List Box) (e : Box) := [shape e,shape e].Sublist (xs.map shape)
theorem twiceOfScale (h : 0<xs.length) (b : equalMate (xs.map (scale u xs.length)) (scale u xs.length e)) :
    twice xs e := by
  let g := fun a : Box => (a.w,xs.length*a.h)
  have key (a : Box) : g (scale u xs.length a)=shape a := by
    unfold g;rw [scaleH u h a];rfl
  have l : (xs.map (scale u xs.length)).map g=xs.map shape := by
    rw [List.map_map,show g ∘ scale u xs.length=shape by funext a;exact key a]
  obtain ⟨d,z,w,r⟩ := b
  have b1 : g d=shape e := by
    rw [←key e];unfold g;rw [w,r]
  rcases z with z|z <;> have h := z.map g <;>
    simp only [List.map_cons,List.map_nil,l,b1,key] at h <;> exact h

def occurs (X Y : Rat) (n : Nat) (e : Box) :=
  (X*e.w=X*terminal (n-1) ∨ Y*e.h=X*terminal (n-1)) ∨
  (Y*e.h=n*Y*terminal (n-1) ∨ X*e.w=n*Y*terminal (n-1))

theorem widthMatch (pr : IsPrime p) (kl : 12*k<p) (kn : k=n+1) (hn : 4≤n)
    (wp : 0<X) (hp : 0<Y) (w : p*X=12*k) (h : (4*(k:Rat))*Y=1)
    (a : proper xs) (f : fills xs u v) (z : xs.length≤n) (he : e∈xs) (r : occurs X Y n e) :
    twice xs e := by
  have j := List.length_pos_of_mem he
  apply twiceOfScale (u:=u) j
  apply moved pr kl kn hn wp hp w h (normalize a f j) (List.mem_map_of_mem he) z
  have l : (xs.length:Rat)*Y*(scale u xs.length e).h=Y*e.h := by
    rw [Rat.mul_comm _ Y,Rat.mul_assoc,scaleH _ j]
  unfold retained;rw [l];exact r

theorem Sector.sizes (w : Sector k δ t xs ys) :
    fills xs 0 t.bottom ∧ fills ys t.top (k+δ) ∧ xs.length+ys.length+1=k := by
  have a : fills xs 0 t.bottom := fun _ a b f => (w.rows a b f).1
  have b : fills ys t.top (k+δ) := fun _ a b f => (w.rows a b f).2
  refine ⟨a,b,Rat.natCast_inj.mp ?_⟩
  have j := dimensions w.horiz a
  have l := dimensions w.tilted b
  have k := w.special.2.2.2.2
  rw [Rat.natCast_add,Rat.natCast_add,show ((1:Nat):Rat)=1 by decide];grind

theorem forced (pr : IsPrime p) (kl : 12*k<p) (kn : k=n+1) (hn : 4≤n)
    (wp : 0<X) (hp : 0<Y) (w : p*X=12*k) (h : (4*(k:Rat))*Y=1)
    (s : Sector k δ t xs ys) (r : occurs X Y n e) :
    (e∈xs → twice xs e) ∧ (e∈ys → twice ys e) := by
  obtain ⟨a,b,j⟩ := s.sizes
  exact ⟨fun he => widthMatch pr kl kn hn wp hp w h s.horiz a (by omega) he r,
    fun he => widthMatch pr kl kn hn wp hp w h s.tilted b (by omega) he r⟩

def width (k : Nat) : Rat := 12*k/119989756886297
def height (k : Nat) : Rat := (4*(k:Rat))⁻¹
def slope (k : Nat) : Rat := ↑(24*k^2:Nat)/119989756886297

theorem facts (m : k∈Thin.eight) : 5≤k ∧ 12*k<119989756886297 ∧ 0<slope k ∧ slope k<1 ∧
    0<width k ∧ 0<height k ∧
    ↑(119989756886297:Nat)*width k=12*k ∧ 4*(k:Rat)*height k=1 ∧
    width k=2*slope k*height k := by
  have g : Thin.eight.all (fun i => decide (5≤i ∧ 12*i<119989756886297 ∧
    0<24*i^2 ∧ 24*i^2<119989756886297)) = true := by decide +kernel
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true (List.all_eq_true.mp g k m)
  have p := Rat.natCast_pos.mpr (show 0<k by omega)
  have l : (0:Rat)<119989756886297 := by decide
  have hp : 0<4*(k:Rat) := by grind
  refine ⟨a,b,?_,?_,?_,Rat.inv_pos.mpr hp,?_,Rat.mul_inv_cancel _ (by grind),?_⟩
  · rw [slope,Rat.div_def]
    exact Rat.mul_pos (Rat.natCast_pos.mpr c) (Rat.inv_pos.mpr l)
  · rw [slope,Rat.div_lt_iff l,Rat.one_mul]
    simpa using Rat.natCast_lt_natCast.mpr d
  · rw [width,Rat.div_def]
    exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr l)
  · rw [Rat.natCast_ofNat,width,Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  · apply canc hp
    unfold height
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (by grind),Rat.mul_one]
    simp only [width,slope,Rat.div_def,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_pow];grind

theorem eightForced (m : k∈Thin.eight) (s : Sector k (slope k) t xs ys)
    (r : occurs (width k) (height k) (k-1) e) :
    (e∈xs → twice xs e) ∧ (e∈ys → twice ys e) := by
  obtain ⟨a,b,_,_,w,h,i,j,_⟩ := facts m
  exact forced Thin.Cert.primeP b (by omega) (by omega) w h i j s r
#print axioms eightForced
end Rect.Slope
