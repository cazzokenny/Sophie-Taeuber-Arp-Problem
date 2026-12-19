import Plus.Template
open Poly Peel
namespace Exact
set_option maxHeartbeats 1500000
variable {w h A : Rat} {d x y : Int}
theorem rectOK (hd : 0<d) (hw : 0<w) (hh : 0<h) (e : w*h=24*A)
    (hx : sc d (w/dimD) x) (hy : sc d (h/dimD) y)
    {r : Rect} (g : GoodRect r dimD) :
    (place x y r).ok ∧ ((place x y r).area:Rat)=2*A*(d:Rat)^2 ∧
    key d (place x y r) = bar A (length w r) := by
  obtain ⟨p,q,m⟩ := facts hw hh e g
  have u := multiply hx r
  have v : sc d (h*(r.v:Rat)/dimD) (r.v*y) := multiply hy ⟨0,0,r.v,r.u⟩
  have j := u.pos hd p;have k := v.pos hd q
  have f := keyTile hd u v (zero d) j k
  have b : A/length w r=h*(r.v:Rat)/dimD := by
    apply canc p;rw [Rat.div_mul_cancel (by grind),Rat.mul_comm,m]
  have cg := Cong.move (tile (r.u*x) (r.v*y) 0) (r.a*x) (r.b*y)
  refine ⟨?_,?_,?_⟩
  · simp only [place,Rect.image,move,tile,Box.ok];omega
  · unfold place Rect.image;rw [←cg.sameArea]
    have a : (tile (r.u*x) (r.v*y) 0).area=2*(r.u*x)*(r.v*y) := by
      simp only [Box.area,tile];grind
    rw [a,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_ofNat,u,v,←m];grind
  · unfold place Rect.image bar;rw [←conKey cg d,f,b]

theorem insert (b : Bool) (hw : 0<w) (hh : 0<h) (mass : w*h=24*A) :
    Plan A w h 0 ((entries w b).map (bar A)) := by
  apply ((clearRat (w/dimD)).both (clearRat (h/dimD))).imp
  rintro d hd ⟨⟨x,hx⟩,⟨y,hy⟩⟩ a z t ha hz ht
  have eq := Rat.intCast_inj.mp (ha.trans (scaled hx).symm)
  have eq' := Rat.intCast_inj.mp (hz.trans (scaled hy).symm)
  have eq'' := Rat.intCast_inj.mp (ht.trans (zero d).symm)
  subst a z t
  have xp := hx.pos hd (by rw [Rat.div_def];exact Rat.mul_pos hw (Rat.inv_pos.mpr edim))
  have yp := hy.pos hd (by rw [Rat.div_def];exact Rat.mul_pos hh (Rat.inv_pos.mpr edim))
  have ok := fun r hr => rectOK hd hw hh mass hx hy ((boardOK b).1 r hr)
  refine ⟨_,boardCover b x y xp yp,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨(ok i hi).1,(ok i hi).2.1⟩
  · simp only [entries,List.map_map]
    exact List.map_congr_left (fun i hi => (ok i hi).2.2)
def patch (w : Rat) (extra flip : Bool) :=
  if extra then entries w false ++ entries w true else entries w flip

theorem fill (extra flip : Bool) (hw : 0<w) (hh : 0<h)
    (mass : w*h=(if extra then 48 else 24)*A) :
    Plan A w h 0 ((patch w extra flip).map (bar A)) := by
  cases extra with
  | false => exact insert flip hw hh mass
  | true =>
    have t := Rat.div_mul_cancel (a:=h) (b:=2) (by grind)
    have e : 0<h/2 := by grind
    have f : w*(h/2)=24*A := by
      simp only [if_true] at mass
      have g := congrArg (fun z => z*w) t;dsimp at g;grind
    simp only [patch,if_true,List.map_append]
    exact split hw e (by grind) (insert false hw e f) (insert true hw e f)
#print axioms fill
end Exact
