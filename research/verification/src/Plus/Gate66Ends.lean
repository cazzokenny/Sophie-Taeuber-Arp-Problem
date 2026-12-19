import Plus.Gate66Width
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}
private theorem cancelWidths {A B U V x y : Int} (eq : A*x=B*y)
    (n : A≠0) (q : U*B=A*V) : U*x=V*y := by
  apply Int.eq_of_mul_eq_mul_left n
  rw [←Int.mul_assoc, Int.mul_comm A U, Int.mul_assoc,eq,←Int.mul_assoc,q,Int.mul_assoc]


theorem height0 {s x : Int} (p : 0<s)
    (h : Good 17 ⟨3,8,3,1,2⟩ P1 ⟨true,false,false,false⟩ x s)
    (j : x*3230=s*1593) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 177*(c-a)=190*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have ew : (-177*a + 177*c - 190*s)=0 := by clear f cell j; grind
  have eh : (-3230*b + 3230*d - 1593*s)=0 := by clear f cell e ew; grind
  have e0 : (34*b*c + 34*b*s + 34*c*s - 31*s^2)=0 := by
    have z := f.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have e1 : (-34*c*d - 34*c*s - 17*d^2 + 34*d*s + 16*s^2)=0 := by
    have z := f.2.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have e2 : (34*a*d - 34*a*s + 17*d^2 - 34*d*s + 11*s^2)=0 := by
    have z := f.2.2.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have elim : 96691737*s^2*(19380*a + 19380*b + 5663*s)=0 := by
    calc
      _ = (2437771440*s)*(34*b*c + 34*b*s + 34*c*s - 31*s^2) +
          (-16595597880*b - 17309680485*s)*(-34*c*d - 34*c*s - 17*d^2 + 34*d*s + 16*s^2) +
          (-16595597880*b - 52938647685*s)*(34*a*d - 34*a*s + 17*d^2 - 34*d*s + 11*s^2) +
          (-3187854960*b*d - 3656127440*b*s - 3325023370*d*s - 3793295850*s^2)*(-177*a + 177*c - 190*s) +
          (375041760*a*s + 187520880*d*s - 478148162*s^2)*(-3230*b + 3230*d - 1593*s) := by
        clear cell f p ew eh e j e0 e1 e2
        grind
      _ = 0 := by rw [e0,e1,e2,ew,eh];simp
  clear f ew eh e0 e1 e2
  have v : ((19380*a + 19380*b + 5663*s) : Int)≠0 := by
    clear elim
    have lower := cell.1.2.2.2.2.2.2.1; have upper := cell.1.2.2.2.2.2.2.2; clear cell; grind
  exact relationFalse p (by decide +kernel) v elim

theorem height1 {s x : Int} (p : 0<s)
    (h : Good 17 ⟨3,1,2,8,3⟩ P1 ⟨true,true,false,true⟩ x s)
    (j : x*3230=s*1593) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 177*(c-a)=190*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have ew : (-177*a + 177*c - 190*s)=0 := by clear f cell j; grind
  have eh : (-3230*b + 3230*d - 1593*s)=0 := by clear f cell e ew; grind
  have e0 : (17*b^2 + 34*b*c + 34*b*s + 34*c*s + 11*s^2)=0 := by
    have z := f.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have e1 : (-34*c*d - 34*c*s + 34*d*s + 22*s^2)=0 := by
    have z := f.2.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have e2 : (34*a*d - 34*a*s - 34*d*s - 31*s^2)=0 := by
    have z := f.2.2.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have elim : 467070255*s^2*(-4012*a - 4012*b - 5113*s)=0 := by
    calc
      _ = (-35628967200*s)*(17*b^2 + 34*b*c + 34*b*s + 34*c*s + 11*s^2) +
          (-16595597880*b + 9124916577*s)*(-34*c*d - 34*c*s + 34*d*s + 22*s^2) +
          (-16595597880*b + 11562688017*s)*(34*a*d - 34*a*s - 34*d*s - 31*s^2) +
          (-3187854960*b*d + 3656127440*b*s + 1752808834*d*s + 8596791234*s^2)*(-177*a + 177*c - 190*s) +
          (-25660752*a*s - 187520880*b*s + 128767154*s^2)*(-3230*b + 3230*d - 1593*s) := by
        clear cell f p ew eh e j e0 e1 e2
        grind
      _ = 0 := by rw [e0,e1,e2,ew,eh];simp
  clear f ew eh e0 e1 e2
  have v : ((-4012*a - 4012*b - 5113*s) : Int)≠0 := by
    clear elim
    have lower := cell.1.2.2.2.2.2.2.1; have upper := cell.1.2.2.2.2.2.2.2; clear cell; grind
  exact relationFalse p (by decide +kernel) v elim

theorem height2 {s x : Int} (p : 0<s)
    (h : Good 10 ⟨1,3,3,2,1⟩ P3 ⟨false,false,true,true⟩ x s)
    (j : x*5=s*4) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 8*(c-a)=3*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have ew : (-8*a + 8*c - 3*s)=0 := by clear f cell j; grind
  have eh : (-5*b + 5*d - 4*s)=0 := by clear f cell e ew; grind
  have e0 : (10*b^2 + 20*b*c + 40*b*s + 20*c*s + 2*s^2)=0 := by
    have z := f.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have e1 : (-10*b^2 - 20*b*s - 20*c*d - 20*c*s - 10*d^2 + 20*d*s - 8*s^2)=0 := by
    have z := f.2.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have e2 : (-10*a^2 - 20*a*s + 10*d^2 - 40*d*s + 8*s^2)=0 := by
    have z := f.2.2.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have elim : 8944580292*s^4*(1)=0 := by
    calc
      _ = (44304000*a*b + 170822800*a*s + 44304000*b^2 + 218449600*b*s - 549024430*s^2)*(10*b^2 + 20*b*c + 40*b*s + 20*c*s + 2*s^2) +
          (340771600*a*s + 66456000*b^2 - 95613400*b*s + 119160810*s^2)*(-10*b^2 - 20*b*s - 20*c*d - 20*c*s - 10*d^2 + 20*d*s - 8*s^2) +
          (88608000*b^2 - 251289600*b*s - 885132160*s^2)*(-10*a^2 - 20*a*s + 10*d^2 - 40*d*s + 8*s^2) +
          (-110760000*a*b^2 - 537817000*a*b*s + 851929000*a*d*s + 424872000*a*s^2 - 110760000*b^3 + 166140000*b^2*d - 490744000*b^2*s - 239033500*b*d*s + 587403575*b*s^2 + 297902025*d*s^2 + 1670463100*s^3)*(-8*a + 8*c - 3*s) +
          (1363086400*a^2*s + 265824000*a*b^2 + 299089600*a*b*s + 169948800*a*s^2 - 44304000*b^3 + 818633200*b^2*s + 486384560*b*s^2 + 2*d*(340771600*a*s - 22152000*b^2 + 155676200*b*s + 1004292970*s^2) - 5772090553*s^3)*(-5*b + 5*d - 4*s) := by
        clear cell f p ew eh e j e0 e1 e2
        grind
      _ = 0 := by rw [e0,e1,e2,ew,eh];simp
  clear f ew eh e0 e1 e2
  have v : ((1) : Int)≠0 := by
    clear elim
    decide
  exact relationFalse p (by decide +kernel) v elim

theorem height3 {s x : Int} (p : 0<s)
    (h : Good 10 ⟨1,3,3,2,1⟩ P3 ⟨false,false,true,true⟩ x s)
    (j : x*5=s*2) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 4*(c-a)=3*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have ew : (-4*a + 4*c - 3*s)=0 := by clear f cell j; grind
  have eh : (-5*b + 5*d - 2*s)=0 := by clear f cell e ew; grind
  have e0 : (10*b^2 + 20*b*c + 40*b*s + 20*c*s + 2*s^2)=0 := by
    have z := f.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have e1 : (-10*b^2 - 20*b*s - 20*c*d - 20*c*s - 10*d^2 + 20*d*s - 8*s^2)=0 := by
    have z := f.2.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have e2 : (-10*a^2 - 20*a*s + 10*d^2 - 40*d*s + 8*s^2)=0 := by
    have z := f.2.2.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have elim : 1156769214*s^4*(1)=0 := by
    calc
      _ = (-31382000*a*b + 26796300*a*s - 31382000*b^2 + 78576600*b*s + 270999835*s^2)*(10*b^2 + 20*b*c + 40*b*s + 20*c*s + 2*s^2) +
          (-85192900*a*s - 47073000*b^2 + 188151350*b*s + 69937105*s^2)*(-10*b^2 - 20*b*s - 20*c*d - 20*c*s - 10*d^2 + 20*d*s - 8*s^2) +
          (-62764000*b^2 + 161214400*b*s + 292132720*s^2)*(-10*a^2 - 20*a*s + 10*d^2 - 40*d*s + 8*s^2) +
          (156910000*a*b^2 + 22928500*a*b*s - 425964500*a*d*s - 559946000*a*s^2 + 156910000*b^3 - 235365000*b^2*d - 471338000*b^2*s + 940756750*b*d*s - 807125425*b*s^2 + 349685525*d*s^2 - 1005313650*s^3)*(-4*a + 4*c - 3*s) +
          (-340771600*a^2*s - 188292000*a*b^2 + 582219600*a*b*s + 296787000*a*s^2 + 31382000*b^3 - 388612300*b^2*s + 678722180*b*s^2 + d*(-170385800*a*s + 31382000*b^2 + 53873900*b*s - 444391230*s^2) + 2089368163*s^3)*(-5*b + 5*d - 2*s) := by
        clear cell f p ew eh e j e0 e1 e2
        grind
      _ = 0 := by rw [e0,e1,e2,ew,eh];simp
  clear f ew eh e0 e1 e2
  have v : ((1) : Int)≠0 := by
    clear elim
    decide
  exact relationFalse p (by decide +kernel) v elim

theorem height4 {s x : Int} (p : 0<s)
    (h : Good 13 ⟨2,4,4,2,1⟩ P3 ⟨false,false,true,true⟩ x s)
    (j : x*1=s*1) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 13*(c-a)=6*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  clear f;omega

theorem height5 {s x : Int} (p : 0<s)
    (h : Good 13 ⟨2,4,4,2,1⟩ P3 ⟨false,false,true,true⟩ x s)
    (j : x*5=s*1) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 13*(c-a)=30*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  clear f;omega

theorem height6 {s x : Int} (p : 0<s)
    (h : Good 17 ⟨2,4,6,4,1⟩ P3 ⟨false,false,true,true⟩ x s)
    (j : x*1=s*1) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 17*(c-a)=6*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  clear f;omega

theorem height7 {s x : Int} (p : 0<s)
    (h : Good 17 ⟨2,4,6,4,1⟩ P3 ⟨false,false,true,true⟩ x s)
    (j : x*5=s*1) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 17*(c-a)=30*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  clear f;omega

theorem height8 {s x : Int} (p : 0<s)
    (h : Good 17 ⟨2,4,7,3,1⟩ P3 ⟨false,false,true,true⟩ x s)
    (j : x*1=s*1) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 17*(c-a)=6*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  clear f;omega

theorem height9 {s x : Int} (p : 0<s)
    (h : Good 17 ⟨2,4,7,3,1⟩ P3 ⟨false,false,true,true⟩ x s)
    (j : x*5=s*1) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 17*(c-a)=30*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  clear f;omega

theorem height10 {s x : Int} (p : 0<s)
    (h : Good 17 ⟨2,4,8,2,1⟩ P3 ⟨false,false,true,true⟩ x s)
    (j : x*1=s*1) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 17*(c-a)=6*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  clear f;omega

theorem height11 {s x : Int} (p : 0<s)
    (h : Good 17 ⟨2,4,8,2,1⟩ P3 ⟨false,false,true,true⟩ x s)
    (j : x*5=s*1) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 17*(c-a)=30*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  clear f;omega

theorem height12 {s x : Int} (p : 0<s)
    (h : Good 10 ⟨3,3,2,1,1⟩ T2 ⟨true,false,false,false⟩ x s)
    (j : x*1=s*1) : False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have width := fixWidth p f j
  simp [Ring65.delta,axis] at width
  have e : 5*(c-a)=2*s := cancelWidths width (by decide +kernel) (by decide +kernel)
  clear width
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have ew : (-5*a + 5*c - 2*s)=0 := by clear f cell j; grind
  have eh : (-b + d - s)=0 := by clear f cell e ew; grind
  have e0 : (20*b*c + 20*b*d + 20*b*s - 10*c^2 - 20*c*d + 20*c*s - 10*d^2 + 20*d*s + 2*s^2)=0 := by
    have z := f.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have e1 : (10*c^2 - 20*c*s - 10*d^2 - 2*s^2)=0 := by
    have z := f.2.2.1.2.2
    simp [evaluateFive,sq] at z
    clear cell f p ew eh e j
    grind
  have elim : 200*s^2*(-a - b - s)=0 := by
    calc
      _ = (5*a + 5*b + 2*s)*(20*b*c + 20*b*d + 20*b*s - 10*c^2 - 20*c*d + 20*c*s - 10*d^2 + 20*d*s + 2*s^2) +
          (5*a + 5*b + 12*s)*(10*c^2 - 20*c*s - 10*d^2 - 2*s^2) +
          (-20*a*b + 20*a*d - 20*a*s - 20*b^2 + 20*b*d - 8*b*s - 20*c*s + 8*d*s + 32*s^2)*(-5*a + 5*c - 2*s) +
          (100*a^2 + 100*a*b + 80*a*s + 140*b*s + d*(100*a + 100*b + 140*s) + 116*s^2)*(-b + d - s) := by
        clear cell f p ew eh e j e0 e1
        grind
      _ = 0 := by rw [e0,e1,ew,eh];simp
  clear f ew eh e0 e1
  have v : ((-a - b - s) : Int)≠0 := by
    clear elim
    have lower := cell.1.2.2.2.2.2.2.1; have upper := cell.1.2.2.2.2.2.2.2; clear cell; grind
  exact relationFalse p (by decide +kernel) v elim

end Gate66
