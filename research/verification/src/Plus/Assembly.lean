import Plus.Rational
import Plus.Sharp
open Poly
namespace Peel
variable {d : Int} {p q r : Box} {u v : List Key}
theorem Layout.join (x : Layout d p u) (y : Layout d q v)
    (cut : ∀ t, p.ind t + q.ind t = r.ind t) : Layout d r (u++v) := by
  obtain ⟨a,c,o,t⟩ := x
  obtain ⟨b,f,g,s⟩ := y
  exact ⟨a++b,fun t => by rw [Edge.massJoin,c,f,cut],
    List.forall_mem_append.mpr ⟨o,g⟩,by rw [List.map_append,t,s]⟩
theorem Layout.iso (x : Layout d p u) (F : Box → Box) (G : Cell → Cell)
    (cong : ∀ p, Cong p (F p))
    (ok : ∀ p, p.ok → (F p).ok) (ind : ∀ p t, (F p).ind t=p.ind (G t)) :
    Layout d (F p) u := by
  obtain ⟨ps,h,b,k⟩ := x
  have m (t : Cell) (l : List Box) : mass t (l.map F)=mass (G t) l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,mass,ind,ih]
  refine ⟨ps.map F,fun t => by rw [m,h,ind],?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact ⟨ok i (b i hi).1,(cong i).sameArea.symm.trans (b i hi).2⟩
  · rw [List.map_map]
    have e : key d ∘ F = key d := funext fun a => (conKey (cong a) d).symm
    rw [e,k]
theorem Layout.shift (x : Layout d p u) (a b : Int) :
    Layout d (move p a b) u := by
  let G := fun t : Cell => (⟨t.x-a,t.y-b,t.z-a-b,by have := t.low;omega,by have := t.high;omega⟩ : Cell)
  apply x.iso (fun p => move p a b) G (fun p => .move p a b)
  · intro p hp; simp only [Box.ok,move] at *;omega
  · intro p t; simp only [Box.ind,Box.has,move,G];grind

theorem Layout.flip (x : Layout d p u) : Layout d (mirror p) u :=
  x.iso mirror (Edge.change 1) Cong.mirror (Edge.preserve 1) (Edge.transform 1)

theorem Layout.rot (x : Layout d p u) : Layout d (turn p) u := by
  let G := fun t : Cell => (⟨t.z,-t.x-1,t.y,by have := t.high;omega,by have := t.low;omega⟩ : Cell)
  apply x.iso turn G Cong.turn
  · intro p hp;simp only [Box.ok,turn] at *;omega
  · intro p t;simp only [Box.ind,Box.has,turn,G];grind

theorem Layout.swap {w h c} (x : Layout d (tile w h c) u) : Layout d (tile h w c) u := by
  have e : mirror (tile w h c)=tile h w c := by simp [mirror,tile];omega
  rw [←e];exact x.flip

theorem Layout.cut {w h c t : Int}
    (bottom : Layout d (tile w (h-t) 0) u)
    (rest : Layout d (tile t w c) v) (a : 0≤c) (b : c<t) (e : t<h) :
    Layout d (tile w h c) (u++v) := by
  apply bottom.join (rest.swap.shift 0 (h-t))
  intro q
  have l := q.low;have g := q.high
  simp only [Box.ind,Box.has,tile,move]
  grind (splits:=40)

def Feasible (x y c : Rat) (ts : List Key) := eventually fun d =>
  ∀ w h t, sc d x w → sc d y h → sc d c t → Layout d (tile w h t) ts

theorem Feasible.base {x y c : Rat} (cx : c<x) (cy : c<y) (pc : 0≤c) (ar : 2*x*y=2+c^2) :
    Feasible x y c [shape x y c] := by
  exact ⟨1,by decide,fun _ k _ _ _ hx hy hc => single (Int.mul_pos (by decide) k) hx hy hc cx cy pc ar⟩
theorem Feasible.peel {x y z c : Rat} (cx : c<x) (cz : c<z) (pc : 0≤c)
    (ar : x*(y-z)=1) (f : Feasible z x c v) : Feasible x y c (strip x::v) := by
  apply (eventually.both f (clearRat z)).imp
  rintro d hd ⟨h,⟨t,ht⟩⟩ w k l hw hk hl
  have xp : 0<x := by grind
  have e : 1/x = y-z := canc xp (by rw [Rat.div_mul_cancel (by grind),Rat.mul_comm (y-z),ar])
  have p : 0<y-z := by
    rw [←e,Rat.div_def];exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr xp)
  have a := single hd hw (hk.sub ht) (zero d) xp p (by grind) (by grind)
  unfold strip;rw [e]
  exact Layout.cut a (h t w l ht hw hl) (hl.nonneg hd pc) (hl.lt ht hd cz) (ht.lt hk hd (by grind))

def labels (R x c : Rat) (i k : Nat) :=
  ((List.range' i k).map fun j => strip (seq R x j)) ++
    [shape (seq R x (i+k)) (seq R x (i+k-1)) c]

theorem cuts (R x y c : Rat) (i k : Nat) (hk : 0<k) (pos : 0<x) (pc : 0≤c)
    (mass : 2*R=2*((i:Rat)+k+1)+c^2)
    (seed : seq R x i*y = R-i)
    (fit : ∀ j, i≤j → j≤i+k → c<seq R x j) :
    Feasible (seq R x i) y c (labels R x c i k) := by
  induction k generalizing i y with
  | zero => omega
  | succ k ih =>
    have l := fit i (by omega) (by omega)
    have u := fit (i+1) (by omega) (by omega)
    have lo : (i:Rat)+1<R := by
      rw [cast1] at mass
      have z := Rat.mul_nonneg pc pc
      have a := Rat.natCast_le_natCast.mpr (show 0≤k by omega)
      grind
    have t := prod pos i lo
    have b : seq R x i*(y-seq R x (i+1))=1 := by grind
    cases k with
    | zero =>
      have a : 2*seq R x (i+1)*seq R x i=2+c^2 := by grind
      have endp := Feasible.base u l pc a
      have e : labels R x c i 1 = [strip (seq R x i),shape (seq R x (i+1)) (seq R x i) c] := by
        simp [labels]
      rw [e]
      exact Feasible.peel l u pc b endp
    | succ k =>
      have a := ih (seq R x i) (i+1) (by omega)
        (by rw [cast1];rw [cast1 (k+1)] at mass;grind)
        (by rw [cast1];grind) (fun j l r => fit j (by omega) (by omega))
      have e : labels R x c i (k+1+1) = strip (seq R x i)::labels R x c (i+1) (k+1) := by
        unfold labels;rw [List.range'_succ,show i+(k+1+1)=i+1+(k+1) by omega]
        rfl
      rw [e]
      exact Feasible.peel l u pc b a
#print axioms cuts
end Peel
