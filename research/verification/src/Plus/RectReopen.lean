import Plus.RectDepth
open Contact Poly Peel
namespace Rect.Census
open Slope
set_option maxHeartbeats 1450000
variable {k q : Nat} {xs ys : List Box} {δ u v s t b : Rat} {i : Slope.Tile}

theorem unitSum (h : proper xs) : total xs (weight id id)=xs.length := by
  induction xs with
  | nil => simp [nil]
  | cons e es ih =>
    have w : weight id id e=1 := (h e (by simp)).2.2.2.2
    rw [cons,w,ih (fun a y => h a (by simp [y])),List.length_cons,Rat.natCast_add]
    rw [show ((1:Nat):Rat)=1 by decide];grind

def openCorner (u v s t b : Rat) (xs : List Box) :=
  ∀ f g, total xs (weight f g)=(f 1-f 0)*(g b-g 0)-
    (f u-f 0)*(g v-g 0)+(f u-f s)*(g t-g 0)

theorem readCorner (c : Columns k δ i (corner s v::cap s t u v::xs) ys) :
    openCorner u v s t i.bottom xs := by
  have m : fills (corner s v::cap s t u v::xs) 0 i.bottom := fun _ a b f => (c.rows a b f).1
  intro f g
  have w := integrateSpans c.horiz m f g
  rw [cons,cons] at w
  dsimp only [weight,corner,cap] at w;grind

theorem forceGap (p : IsPrime q) (h : proper xs) (l : xs.length<q)
    (m : openCorner u v s t b xs) (a : u*v=3) (j : (u-s)*t=1)
    (lt : s<u) (ht : O q v) (bad : ¬O q t) :
    gap u s t∈xs := by
  have bval : b=(xs.length:Rat)+2 := by
    have z := m id id;rw [unitSum h] at z;dsimp only [id] at z;grind
  have hb : O q b := by
    rw [bval];exact (O.natural q xs.length).add (by simpa using O.natural q 2)
  have z : tally xs (across q 1)+1=xs.length := by
    apply oneOff p h l
    let g := window q 0 1 0
    have hb' : g b=b := by unfold g window;rw [if_pos ((regular _).mpr hb)];grind
    have hv : g v=v := by unfold g window;rw [if_pos ((regular _).mpr ht)];grind
    have ht' : g t=0 := by unfold g window;rw [if_neg (mt (regular _).mp bad)]
    have h0 : g 0=0 := by unfold g window;rw [if_pos (inside.center _ _ _)];grind
    rw [m id g,hb',hv,ht',h0];dsimp only [id];grind
  obtain ⟨e,rs,pe,_,k⟩ := uniqueOut z
  have em : e∈xs := pe.mem_iff.mpr (by simp)
  have r := h e em
  have w : ∀ f : Rat → Rat, (f e.r-f e.l)*(spike t e.t-spike t e.b)=f u-f s := by
    intro f
    have y := m f (spike t)
    have miss : ¬small q t 1 := fun m => bad ((regular _).mp ((membership _ _ _).mpr m))
    rw [edgeY q 1 t miss pe k] at y
    have nt : t≠0 := fun i => bad (i.symm ▸ O.zero q)
    have bn : b≠t := fun j => bad (j ▸ hb)
    have vn : v≠t := fun j => bad (j ▸ ht)
    rw [show spike t b=0 by unfold spike;grind,show spike t 0=0 by unfold spike;grind,
      show spike t v=0 by unfold spike;grind,show spike t t=1 by simp [spike]] at y
    exact y.trans (by grind)
  have n := moment lt r.2.1 w
  have et : e.t=t := by unfold spike at n;grind
  obtain ⟨_,el,er⟩ := n
  have area := r.2.2.2.2
  simp only [Box.w,Box.h,er,el,et] at area
  have eb : e.b=0 := by apply canc (show 0<u-s by grind);grind
  have E : e=gap u s t := by cases e;unfold gap;congr <;> assumption
  exact E ▸ em
#print axioms forceGap
end Rect.Census
