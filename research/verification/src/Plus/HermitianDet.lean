import Plus.HermitianMoves
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

def wr (x y : Col K) := x.a*y.c-x.b*y.d-x.c*y.a+x.d*y.b
def wi (x y : Col K) := x.a*y.d+x.b*y.c-x.c*y.b-x.d*y.a
def re (x y : Col K) := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d
def im (x y : Col K) := x.a*y.b-x.b*y.a+x.c*y.d-x.d*y.c
def T (h : H K) (x : Col K) : Col K :=
  ⟨h.s*x.a+h.u*x.c-h.v*x.d,h.s*x.b+h.v*x.c+h.u*x.d,
    h.t*x.c+h.u*x.a+h.v*x.b,h.t*x.d-h.v*x.a+h.u*x.b⟩

theorem lagrange (x y z w : Col K) :
    re x z*re y w-im x z*im y w-re x w*re y z+im x w*im y z =
    wr x y*wr z w+wi x y*wi z w := by
  simp only [re,im,wr,wi];grind

theorem hermDet (h : H K) (x y : Col K) :
    h.Q x*h.Q y - (re x (T h y))^2 - (im x (T h y))^2=h.det*D x y := by
  have a (w : Col K) : re w (T h w)=h.Q w := by simp only [re,T,H.Q,N];grind
  have b (w : Col K) : im w (T h w)=0 := by simp only [im,T];grind
  have c : re y (T h x)=re x (T h y) := by simp only [re,T];grind
  have d : im y (T h x)= -im x (T h y) := by simp only [im,T];grind
  have e : wr (T h x) (T h y)=h.det*wr x y := by simp only [wr,T,H.det];grind
  have f : wi (T h x) (T h y)=h.det*wi x y := by simp only [wi,T,H.det];grind
  have z := lagrange x y (T h x) (T h y)
  rw [a,a,b,b,c,d,e,f] at z
  change _=h.det*N (wr x y) (wi x y)
  unfold N;grind

theorem GL.det {h k : H K} (l : GL h k) : k.det=h.det := by
  obtain ⟨x,y,_,_,d,a⟩ := l
  have s := a E;rw [qE,mixE] at s
  have t := a F;rw [qF,mixF] at t
  have b : k.u=re x (T h y) := by
    have p := a G
    rw [qG] at p
    simp only [H.r,H.Q,G,mix,N,T,re] at s t p ⊢;grind
  have c : k.v=im x (T h y) := by
    have p := a ⟨1,0,0,1⟩
    simp only [H.Q,mix,N,T,im] at s t p ⊢;grind
  change k.s*k.t-k.u^2-k.v^2=_
  rw [s,t,b,c,hermDet,d];grind
theorem Rel.det {h k : H K} (l : Rel h k) : k.det=h.det := by
  rcases l with a|a
  · exact a.det
  rw [a.det];simp only [H.conj,H.det];grind
end Shape24
