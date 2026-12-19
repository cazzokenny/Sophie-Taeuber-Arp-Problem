import Plus.NarFans
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 1800000

/-- Necessary record after triangle exclusion. A full Y retains the two
    children needed for the area test. Its third subtree may be arbitrary.
    For ordinary splits the branch using the count is written first. -/
inductive LastY (A x m : Int) : List Key → Prop where
  | fork {s t i j : Int} {ps qs us : List Key}
      (l : 0<s) (r : s<x) (b : 0<t) (a : 0<i) (c : 0<j) (d : i+j<m)
      (e : (x-s)*t=i*A) (f : s*(s+2*t)=2*j*A)
      (p : Free A (.box (x-s) t) ps) (q : Free A (.trap s (s+t)) qs)
      (n : (ps.length:Int)=i) (o : (qs.length:Int)=j) :
      LastY A x m ((ps++qs)++us)

inductive Once (A : Int) : Cell → Int → List Key → Prop where
  | col {x y z i j ps qs} (a : 0<x) (b : 0<y) (c : 0<z) (l : 0<i)
      (e : x*y=i*A) (f : z*y=j*A) (n : (qs.length:Int)=j)
      (p : Once A (.box x y) i ps) (q : Free A (.box z y) qs) :
      Once A (.box (x+z) y) (i+j) (ps++qs)
  | row {x y z i j ps qs} (a : 0<x) (b : 0<y) (c : 0<z) (l : 0<i)
      (e : x*y=i*A) (f : x*z=j*A) (n : (qs.length:Int)=j)
      (p : Once A (.box x y) i ps) (q : Free A (.box x z) qs) :
      Once A (.box x (y+z)) (i+j) (ps++qs)
  | diag {x y w r v i j ps qs} (l : w=x ∨ w=y) (d : w≤x) (o : w≤y)
      (a : 0<i) (b : 0<j)
      (p : Once A (.trap w r) i ps) (q : Free A (.trap w v) qs) :
      Once A (.box x y) (i+j) (ps++qs)
  | peel {w r d i j ps qs} (a : 0<i) (b : 0<j) (e : w*d=i*A)
      (n : (qs.length:Int)=j)
      (p : Once A (.box w d) i ps) (q : Free A (.trap w r) qs) :
      Once A (.trap w (r+d)) (i+j) (ps++qs)
  | keep {w r d i j ps qs} (a : 0<i) (b : 0<j) (e : w*(2*r-w)=2*i*A)
      (n : (qs.length:Int)=j)
      (p : Once A (.trap w r) i ps) (q : Free A (.box w d) qs) :
      Once A (.trap w (r+d)) (i+j) (ps++qs)
  | base {w r v i j ps qs} (a : 0<i) (b : 0<j) (l : 0<v) (h : v<w)
      (e : v*(2*r-v)=2*i*A) (f : w*(2*r-w)=2*(i+j)*A)
      (n : (ps.length:Int)=i) (o : (qs.length:Int)=j)
      (p : Free A (.trap v r) ps) (q : Free A (.trap (w-v) (r-v)) qs) :
      Once A (.trap w r) (i+j) (ps++qs)
  | boxY {x y m ts} (g : LastY A x m ts) : Once A (.box x y) m ts
  | revY {x y m s t i j ts} (l : 0<s) (b : 0<t) (h : s+t≤x)
      (a : 0<i) (c : 0<j) (d : i+j<m) (f : s*(s+2*t)=2*j*A) :
      Once A (.box x y) m ts
  | trapY {w r m ts} (g : LastY A w m ts) : Once A (.trap w r) m ts
  | slope {w r m ts} (g : SlopingAt A w r m) : Once A (.trap w r) m ts
end Count15
