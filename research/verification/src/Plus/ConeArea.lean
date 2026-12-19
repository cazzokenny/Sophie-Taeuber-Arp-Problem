import Plus.ConeLines
open Std Lean.Grind
namespace Orientation.Four.Lines
set_option maxHeartbeats 900000
variable {K : Type} [Field K]
def diff (a b : K × K) : K × K := (b.1-a.1,b.2-a.2)
def integral (a b : K × K) := (a.1+b.1)*(b.2-a.2)
def twice (a b c d : K × K) :=
  integral a b+integral b c+integral c d+integral d a
def triangleSum (u v w : K × K) :=
  wedge u.1 u.2 v.1 v.2+wedge (u.1+v.1) (u.2+v.2) w.1 w.2

theorem shoelace (a b c d : K × K) :
    twice a b c d = triangleSum (diff a b) (diff b c) (diff c d) := by
  simp only [twice,integral,triangleSum,wedge,diff];grind

def p0 (s : K) : K × K := (s,0)
def p1 (s : K) : K × K := (-s,s)
def p2 (s : K) : K × K := (0,-s)
def r0 (s : K) : K × K := (2*s,-s)
def r1 (s : K) : K × K := (-s,5*s)
def r2 (s : K) : K × K := (-s,-4*s)
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem sides0 (l : Lines K) (p : Points K) (h : l.meets p) :
    diff p.e0 l.vertex0 = p0 (l.x p).a ∧
    diff l.vertex0 p.e1 = p1 (l.x p).b ∧
    diff p.e1 p.c1 = r1 (l.x p).t ∧
    diff p.c1 p.e0 = r0 (l.x p).d := by
  simp only [meets,radial0,radial1,radial2] at h
  simp only [diff,x,p0,p1,r1,r0,vertex0]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Prod.ext <;> dsimp only <;> grind

theorem area0 (l : Lines K) (p : Points K) (h : l.meets p) :
    twice p.e0 l.vertex0 p.e1 p.c1 = Q0 (l.x p) := by
  obtain ⟨a,b,c,_⟩ := sides0 l p h
  rw [shoelace,a,b,c]
  
  simp only [triangleSum,Q0,wedge,p0,p1,r1];grind

theorem sides1 (l : Lines K) (p : Points K) (h : l.meets p) :
    diff p.e1 l.vertex1 = p1 (l.y p).a ∧
    diff l.vertex1 p.e2 = p2 (l.y p).b ∧
    diff p.e2 p.c2 = r2 (l.y p).t ∧
    diff p.c2 p.e1 = r1 (l.y p).d := by
  simp only [meets,radial0,radial1,radial2] at h
  simp only [diff,y,p1,p2,r2,r1,vertex1]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Prod.ext <;> dsimp only <;> grind

theorem area1 (l : Lines K) (p : Points K) (h : l.meets p) :
    twice p.e1 l.vertex1 p.e2 p.c2 = Q1 (l.y p) := by
  obtain ⟨a,b,c,_⟩ := sides1 l p h
  rw [shoelace,a,b,c]
  
  simp only [triangleSum,Q1,wedge,p1,p2,r2];grind

theorem sides2 (l : Lines K) (p : Points K) (h : l.meets p) :
    diff p.e2 l.vertex2 = p2 (l.z p).a ∧
    diff l.vertex2 p.e0 = p0 (l.z p).b ∧
    diff p.e0 p.c0 = r0 (l.z p).t ∧
    diff p.c0 p.e2 = r2 (l.z p).d := by
  simp only [meets,radial0,radial1,radial2] at h
  simp only [diff,z,p2,p0,r0,r2,vertex2]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Prod.ext <;> dsimp only <;> grind

theorem area2 (l : Lines K) (p : Points K) (h : l.meets p) :
    twice p.e2 l.vertex2 p.e0 p.c0 = Q2 (l.z p) := by
  obtain ⟨a,b,c,_⟩ := sides2 l p h
  rw [shoelace,a,b,c]
  
  simp only [triangleSum,Q2,wedge,p2,p0,r0];grind

theorem sides3 (l : Lines K) (p : Points K) (h : l.meets p) :
    diff p.c0 p.c1 = r0 (l.centre p).a ∧
    diff p.c1 p.c2 = r1 (l.centre p).b ∧
    diff p.c2 p.c0 = r2 (l.centre p).t ∧
    diff p.c0 p.c0 = p0 (l.centre p).d := by
  simp only [meets,radial0,radial1,radial2] at h
  simp only [diff,centre,r0,r1,r2,p0]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Prod.ext <;> dsimp only <;> grind

theorem area3 (l : Lines K) (p : Points K) (h : l.meets p) :
    twice p.c0 p.c1 p.c2 p.c0 = Q3 (l.centre p) := by
  obtain ⟨a,b,c,_⟩ := sides3 l p h
  rw [shoelace,a,b,c]
  have hc := (l.closed p h).2.2.2;unfold cl3 at hc
  simp only [triangleSum,Q3,wedge,r0,r1,r2];grind
#print axioms area3
end Orientation.Four.Lines
