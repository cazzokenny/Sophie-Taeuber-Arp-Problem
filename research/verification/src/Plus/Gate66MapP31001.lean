import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP310010 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (2),
    (((4*(k:Int))*x)*y),
    ((((8*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP310011 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((-4*(k:Int))*(x^2)),
    (((-4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y)),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP310012 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((8*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((8*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.bottom:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetP31001 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-4*(k:Int))) p0
  let p2 := prodP (pc (8*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := sqP p0
  let p6 := prodP (pc (8*(k:Int)^2)) p5
  let p7 := prodP p0 px
  let p8 := prodP (pc (-16*(k:Int)^2)) p7
  let p9 := prodP p8 py
  let p10 := plus p6 p9
  let p11 := prodP (pc (24*(w.bottom:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))) p0
  let p12 := sqP py
  let p13 := prodP p11 p12
  let p14 := plus p10 p13
  let p15 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p16 := prodP p12 py
  let p17 := prodP p15 p16
  let p18 := plus p14 p17
  let p19 := prodP p4 p18
  let p20 := prodP (pc (-4*(k:Int)^2)) p5
  let p21 := prodP (pc (8*(k:Int)^2)) p7
  let p22 := prodP p21 py
  let p23 := plus p20 p22
  let p24 := prodP (pc (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p0
  let p25 := prodP p24 p12
  let p26 := plus p23 p25
  let p27 := prodP (pc (8*(k:Int))) p0
  let p28 := prodP (pc (-16*(k:Int))) px
  let p29 := prodP p28 py
  let p30 := plus p27 p29
  let p31 := prodP (pc (-12*(w.center:Int))) p12
  let p32 := plus p30 p31
  let p33 := prodP p26 p32
  let p34 := minus p19 p33
  let p35 := sqP p34
  let p36 := prodP (pc (0)) p35
  let p37 := prodP (pc (2)) p34
  let p38 := prodP (pc (4*(k:Int))) p0
  let p39 := prodP (pc (-8*(k:Int))) px
  let p40 := prodP p39 py
  let p41 := plus p38 p40
  let p42 := prodP p26 p41
  let p43 := prodP p1 p18
  let p44 := minus p42 p43
  let p45 := prodP p37 p44
  let p46 := plus p36 p45
  let p47 := sqP p44
  let p48 := prodP (pc (2)) p47
  let p49 := plus p46 p48
  let p50 := prodP (pc (4*(k:Int))) px
  let p51 := prodP p50 py
  let p52 := prodP p51 p34
  let p53 := prodP (pc (12*(w.center:Int))) p12
  let p54 := plus p3 p53
  let p55 := prodP p54 p44
  let p56 := plus p52 p55
  let p57 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p58 := prodP p57 p12
  let p59 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p60 := prodP p59 p16
  let p61 := plus p58 p60
  let p62 := prodP p1 p32
  let p63 := prodP p4 p41
  let p64 := minus p62 p63
  let p65 := prodP p61 p64
  let p66 := plus p56 p65
  let p67 := prodP p66 p64
  let p68 := plus p49 p67
  p68

theorem projectP31001 (k : Nat) (w : Five) :
    Projected k w P3 ⟨true,false,false,true⟩ 12 (packetP31001 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP310010 k w x y).at3 X Y 1=0 := by
    simp [eP310010,Conic.at3] <;> grind
  have h1 : (eP310011 k w x y).at3 X Y 1=0 := by
    simp [eP310011,Line.at3] <;> grind
  have h2 : (eP310012 k w x y).at3 X Y 1=0 := by
    simp [eP310012,Line.at3] <;> grind
  have root := twoLines (by decide : (1:Int)≠0) h1 h2 h0
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-4*(k:Int))) b0
  have b2 := tm (tc x y (8*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tq b0
  have b6 := tm (tc x y (8*(k:Int)^2)) b5
  have b7 := tm b0 (tx x y)
  have b8 := tm (tc x y (-16*(k:Int)^2)) b7
  have b9 := tm b8 (ty x y)
  have b10 := ta b6 b9
  have b11 := tm (tc x y (24*(w.bottom:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))) b0
  have b12 := tq (ty x y)
  have b13 := tm b11 b12
  have b14 := ta b10 b13
  have b15 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b16 := tm b12 (ty x y)
  have b17 := tm b15 b16
  have b18 := ta b14 b17
  have b19 := tm b4 b18
  have b20 := tm (tc x y (-4*(k:Int)^2)) b5
  have b21 := tm (tc x y (8*(k:Int)^2)) b7
  have b22 := tm b21 (ty x y)
  have b23 := ta b20 b22
  have b24 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b0
  have b25 := tm b24 b12
  have b26 := ta b23 b25
  have b27 := tm (tc x y (8*(k:Int))) b0
  have b28 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b29 := tm b28 (ty x y)
  have b30 := ta b27 b29
  have b31 := tm (tc x y (-12*(w.center:Int))) b12
  have b32 := ta b30 b31
  have b33 := tm b26 b32
  have b34 := ts b19 b33
  have b35 := tq b34
  have b36 := tm (tc x y (0)) b35
  have b37 := tm (tc x y (2)) b34
  have b38 := tm (tc x y (4*(k:Int))) b0
  have b39 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b40 := tm b39 (ty x y)
  have b41 := ta b38 b40
  have b42 := tm b26 b41
  have b43 := tm b1 b18
  have b44 := ts b42 b43
  have b45 := tm b37 b44
  have b46 := ta b36 b45
  have b47 := tq b44
  have b48 := tm (tc x y (2)) b47
  have b49 := ta b46 b48
  have b50 := tm (tc x y (4*(k:Int))) (tx x y)
  have b51 := tm b50 (ty x y)
  have b52 := tm b51 b34
  have b53 := tm (tc x y (12*(w.center:Int))) b12
  have b54 := ta b3 b53
  have b55 := tm b54 b44
  have b56 := ta b52 b55
  have b57 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b58 := tm b57 b12
  have b59 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b60 := tm b59 b16
  have b61 := ta b58 b60
  have b62 := tm b1 b32
  have b63 := tm b4 b41
  have b64 := ts b62 b63
  have b65 := tm b61 b64
  have b66 := ta b56 b65
  have b67 := tm b66 b64
  have b68 := ta b49 b67
  rw [← root]
  exact b68
#print axioms projectP31001

end Gate66
