import Plus.NarCover
namespace Lattice15
open Poly Patch15
set_option maxHeartbeats 2200000

def Shaped (p : Poly.Box) := ∀ n, label p=Key.box n → ∃ x y w h, 0<w ∧ 0<h ∧ p=rect x y w h

def Sound (A : Int) (p : Poly.Box) := p.ok ∧ p.area=2*A ∧ Shaped p

def Real (A : Int) (p : Poly.Box) (ts : List Key) :=
  ∃ ps, Arm14.Cut p ps ∧ (∀ a∈ps, Sound A a) ∧ (ps.map label).Perm ts

variable {A x y w h a b r : Int} {ts us : List Key} {p q z : Poly.Box}

theorem combine (g : p.ok) (e : Covers p [q,z])
    (axis : (q.b=z.a ∧ p.a<q.b ∧ q.b<p.b) ∨ (q.d=z.c ∧ p.c<q.d ∧ q.d<p.d))
    (i : Real A q ts) (j : Real A z us) : Real A p (ts++us) := by
  obtain ⟨l,s,t,u⟩ := i
  obtain ⟨k,f,g1,v⟩ := j
  exact ⟨l++k,.side g e axis s f,fun w m => (List.mem_append.mp m).elim
    (t w) (g1 w),by rw [List.map_append];exact u.append v⟩

theorem realTip (x y : Int) (u : Tip A ⟨w,h⟩ a b) :
    Real A (rect x y w h) (finish ⟨w,h⟩ a b) := by
  simp only [Tip,Patch15.Box.area] at u
  obtain ⟨l,c,g,d,t,e,r⟩ := u
  obtain ⟨z,i,j⟩ := rectangle (x+a) y (show 0<w-a by omega) g
  obtain ⟨v,v1,v2⟩ := trapezoid x y l (show a<a+b by omega)
  obtain ⟨q,q1,q2⟩ := pentagon x y l c d
  have p := (rectangle x y (show 0<w by omega) (show 0<h by omega)).1
  have k := Arm14.Cut.junction p (splitTip x y l c g d)
    (by simp only [rect,trap,pent];grind) (.leaf z) (.leaf v) (.leaf q)
  refine ⟨_,k,?_,?_⟩
  · intro c m
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨z,by grind,fun _ _ => ⟨x+a,y,w-a,b,by omega,g,rfl⟩⟩
    · exact ⟨v,by grind,fun _ h => by rw [v2] at h;contradiction⟩
    exact ⟨q,by grind,fun _ h => by rw [q2] at h;contradiction⟩
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,j,v2,q2,finish]
  exact .swap _ _ _

theorem realBox {u : Patch15.Box} (g : Tiles A u ts) (x y : Int) :
    Real A (rect x y u.x u.y) ts := by
  induction g generalizing x y with
  | @one b l r e =>
    obtain ⟨h,v,k⟩ := rectangle x y l r
    unfold Patch15.Box.area at e
    exact ⟨[rect x y b.x b.y],.leaf h,fun a m => by rw [List.mem_singleton.mp m];exact ⟨h,by grind,fun _ _ => ⟨_,_,_,_,l,r,rfl⟩⟩,
      by rw [List.map_singleton,k];exact .refl _⟩
  | @tip b s t h => exact realTip x y h
  | @join a b c _ _ t f g i j =>
    obtain ⟨l,m,_⟩ := f.size
    obtain ⟨h,v,_⟩ := g.size
    rcases t with ⟨E,B,C⟩|⟨E,B,C⟩
    · have d := splitX (h:=a.y) x y l (show b.x<a.x by omega)
      rw [show a.x-b.x=c.x by omega] at d
      have I := i x y;have J := j (x+b.x) y
      rw [←B] at I;rw [←C] at J
      exact combine (rectangle x y (by omega) (by omega)).1 d
        (.inl (by simp only [rect];grind)) I J
    have d := splitY x y m (show b.y<a.y by omega) (show 0<a.x by omega)
    rw [show a.y-b.y=c.y by omega] at d
    have I := i x y;have J := j x (y+b.y)
    rw [←B] at I;rw [←C] at J
    exact combine (rectangle x y (by omega) (by omega)).1 d
      (.inr (by simp only [rect];grind)) I J
end Lattice15
