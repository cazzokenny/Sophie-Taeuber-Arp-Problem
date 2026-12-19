import Plus.Map
/-! Arbitrary positive rational target areas for Study 07. -/
open Poly Peel
namespace Exact
set_option maxHeartbeats 1200000
def Layout (A : Rat) (d : Int) (p : Box) (ts : List Key) :=
  ∃ ps, Covers p ps ∧ (∀ a ∈ ps, a.ok ∧ (a.area:Rat)=2*A*(d:Rat)^2) ∧ ps.map (key d)=ts

theorem single {A : Rat} {d x y c a b t} (hd : 0<d) (hx : sc d x a) (hy : sc d y b) (hc : sc d c t)
    (u : c<x) (v : c<y) (e : 0≤c) (ar : 2*x*y=2*A+c^2) :
    Layout A d (tile a b t) [shape x y c] := by
  have m := hc.lt hx hd u
  have n := hc.lt hy hd v
  have o := hc.nonneg hd e
  refine ⟨[tile a b t],?_,?_,by simp [keyTile hd hx hy hc m n]⟩
  · intro q;simp [mass]
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    constructor
    · simp [Box.ok,tile];omega
    · unfold sc at hx hy hc
      simp only [tile,Box.area,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_pow,hx,hy,hc]
      have g := congrArg (fun v => v*(d:Rat)^2) ar
      dsimp only at g;grind

variable {A : Rat} {d : Int} {p q r : Box} {u v : List Key}
theorem Layout.join (x : Layout A d p u) (y : Layout A d q v)
    (cut : ∀ t, p.ind t + q.ind t = r.ind t) : Layout A d r (u++v) := by
  obtain ⟨a,c,o,t⟩ := x
  obtain ⟨b,f,g,s⟩ := y
  exact ⟨a++b,fun t => by rw [Edge.massJoin,c,f,cut],
    List.forall_mem_append.mpr ⟨o,g⟩,by rw [List.map_append,t,s]⟩
theorem Layout.iso (x : Layout A d p u) (F : Box → Box) (G : Cell → Cell)
    (cong : ∀ p, Cong p (F p))
    (ok : ∀ p, p.ok → (F p).ok) (ind : ∀ p t, (F p).ind t=p.ind (G t)) :
    Layout A d (F p) u := by
  obtain ⟨ps,h,b,k⟩ := x
  have m (t : Cell) (l : List Box) : mass t (l.map F)=mass (G t) l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,mass,ind,ih]
  refine ⟨ps.map F,fun t => by rw [m,h,ind],?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact ⟨ok i (b i hi).1,by rw [←(cong i).sameArea];exact (b i hi).2⟩
  · rw [List.map_map]
    have e : key d ∘ F = key d := funext fun a => (conKey (cong a) d).symm
    rw [e,k]
theorem Layout.shift (x : Layout A d p u) (a b : Int) :
    Layout A d (move p a b) u := by
  let G := fun t : Cell => (⟨t.x-a,t.y-b,t.z-a-b,by have := t.low;omega,by have := t.high;omega⟩ : Cell)
  apply x.iso (fun p => move p a b) G (fun p => .move p a b)
  · intro p hp; simp only [Box.ok,move] at *;omega
  · intro p t; simp only [Box.ind,Box.has,move,G];grind

theorem Layout.flip (x : Layout A d p u) : Layout A d (mirror p) u :=
  x.iso mirror (Edge.change 1) Cong.mirror (Edge.preserve 1) (Edge.transform 1)

theorem Layout.rot (x : Layout A d p u) : Layout A d (turn p) u := by
  let G := fun t : Cell => (⟨t.z,-t.x-1,t.y,by have := t.high;omega,by have := t.low;omega⟩ : Cell)
  apply x.iso turn G Cong.turn
  · intro p hp;simp only [Box.ok,turn] at *;omega
  · intro p t;simp only [Box.ind,Box.has,turn,G];grind

theorem Layout.swap {w h c} (x : Layout A d (tile w h c) u) : Layout A d (tile h w c) u := by
  have e : mirror (tile w h c)=tile h w c := by simp [mirror,tile];omega
  rw [←e];exact x.flip

theorem Layout.cut {w h c t : Int}
    (bottom : Layout A d (tile w (h-t) 0) u)
    (rest : Layout A d (tile t w c) v) (a : 0≤c) (b : c<t) (e : t<h) :
    Layout A d (tile w h c) (u++v) := by
  apply bottom.join (rest.swap.shift 0 (h-t))
  intro q
  have l := q.low;have g := q.high
  simp only [Box.ind,Box.has,tile,move]
  grind (splits:=40)

def Plan (A x y c : Rat) (ts : List Key) := eventually fun d =>
  ∀ w h t, sc d x w → sc d y h → sc d c t → Layout A d (tile w h t) ts


theorem base {x y c : Rat} (cx : c<x) (cy : c<y) (pc : 0≤c) (ar : 2*x*y=2*A+c^2) :
    Plan A x y c [shape x y c] := by
  exact ⟨1,by decide,fun _ k _ _ _ hx hy hc => single (Int.mul_pos (by decide) k) hx hy hc cx cy pc ar⟩
def bar (A x : Rat) := shape x (A/x) 0

theorem remove {x y z c : Rat} (cx : c<x) (cz : c<z) (pc : 0≤c)
    (ar : x*(y-z)=A) (pa : 0<A) (f : Plan A z x c v) : Plan A x y c (bar A x::v) := by
  apply (eventually.both f (clearRat z)).imp
  rintro d hd ⟨h,⟨t,ht⟩⟩ w k l hw hk hl
  have xp : 0<x := by grind
  have e : A/x = y-z := canc xp (by rw [Rat.div_mul_cancel (by grind),Rat.mul_comm (y-z),ar])
  have p : 0<y-z := by
    rw [←e,Rat.div_def];exact Rat.mul_pos pa (Rat.inv_pos.mpr xp)
  have a := single (A:=A) hd hw (hk.sub ht) (zero d) xp p (by grind) (by grind)
  unfold bar;rw [e]
  exact Layout.cut a (h t w l ht hw hl) (hl.nonneg hd pc) (hl.lt ht hd cz) (ht.lt hk hd (by grind))
theorem swap {x y c : Rat} (a : Plan A x y c v) : Plan A y x c v := by
  apply eventually.imp a
  intro _ _ h w z t hw hz ht
  exact (h z w t hz hw ht).swap
theorem split {x y z : Rat} (px : 0<x) (py : 0<y) (eq : z=2*y)
    (a : Plan A x y 0 u) (b : Plan A x y 0 v) : Plan A x z 0 (u++v) := by
  apply ((eventually.both a b).both (clearRat y)).imp
  rintro d hd ⟨⟨h,g⟩,i,hi⟩ w k l hw hk hl
  have lk : l=0 := Rat.intCast_inj.mp (hl.trans (zero d).symm)
  have ki : k=i+i := by
    rw [show z=y+y by grind] at hk
    exact Rat.intCast_inj.mp (hk.trans (hi.add hi).symm)
  subst k l
  have ip := hi.pos hd py
  have wp := hw.pos hd px
  apply Layout.join (h _ _ _ hw hi (zero d)) ((g _ _ _ hw hi (zero d)).shift 0 i)
  intro q
  have := q.low;have := q.high
  simp only [tile,Box.ind,Box.has,move];grind (splits:=40)
#print axioms remove
#print axioms split
end Exact
