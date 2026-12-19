import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP310100 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    ((((4*(k:Int))*x)*y)+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    (((((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eP310101 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((4*(k:Int))*(x^2)),
    (((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP310102 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((8*(k:Int))*x)*y)+((-12*(w.center:Int))*(y^2))),
    (((-4*(k:Int))*(x^2))+(((16*(k:Int))*x)*y)),
    ((((((-4*(k:Int)^2)*((x^2)^2))+(((16*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.bottom:Int)*(k:Int) + 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetP31010 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (4*(k:Int))) p0
  let p2 := prodP (pc (-8*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := sqP p0
  let p6 := prodP (pc (-4*(k:Int)^2)) p5
  let p7 := prodP p0 px
  let p8 := prodP (pc (16*(k:Int)^2)) p7
  let p9 := prodP p8 py
  let p10 := plus p6 p9
  let p11 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 24*(k:Int)*(w.top:Int))) p0
  let p12 := sqP py
  let p13 := prodP p11 p12
  let p14 := plus p10 p13
  let p15 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p16 := prodP p12 py
  let p17 := prodP p15 p16
  let p18 := plus p14 p17
  let p19 := sqP p12
  let p20 := prodP (pc (-36*(w.center:Int)^2)) p19
  let p21 := plus p18 p20
  let p22 := prodP p4 p21
  let p23 := prodP (pc (4*(k:Int)^2)) p5
  let p24 := prodP (pc (-8*(k:Int)^2)) p7
  let p25 := prodP p24 py
  let p26 := plus p23 p25
  let p27 := prodP (pc (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p0
  let p28 := prodP p27 p12
  let p29 := plus p26 p28
  let p30 := prodP (pc (-4*(k:Int))) p0
  let p31 := prodP (pc (16*(k:Int))) px
  let p32 := prodP p31 py
  let p33 := plus p30 p32
  let p34 := prodP p29 p33
  let p35 := minus p22 p34
  let p36 := sqP p35
  let p37 := prodP (pc (-1)) p36
  let p38 := prodP (pc (0)) p35
  let p39 := prodP (pc (8*(k:Int))) px
  let p40 := prodP p39 py
  let p41 := prodP (pc (-12*(w.center:Int))) p12
  let p42 := plus p40 p41
  let p43 := prodP p29 p42
  let p44 := prodP p1 p21
  let p45 := minus p43 p44
  let p46 := prodP p38 p45
  let p47 := plus p37 p46
  let p48 := sqP p45
  let p49 := prodP (pc (1)) p48
  let p50 := plus p47 p49
  let p51 := prodP (pc (4*(k:Int))) px
  let p52 := prodP p51 py
  let p53 := plus p52 p41
  let p54 := prodP p53 p35
  let p55 := prodP p40 p45
  let p56 := plus p54 p55
  let p57 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p58 := prodP p57 p12
  let p59 := plus p58 p17
  let p60 := plus p59 p20
  let p61 := prodP p1 p33
  let p62 := prodP p4 p42
  let p63 := minus p61 p62
  let p64 := prodP p60 p63
  let p65 := plus p56 p64
  let p66 := prodP p65 p63
  let p67 := plus p50 p66
  p67

theorem projectP31010 (k : Nat) (w : Five) :
    Projected k w P3 ⟨true,false,true,false⟩ 12 (packetP31010 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP310100 k w x y).at3 X Y 1=0 := by
    simp [eP310100,Conic.at3] <;> grind
  have h1 : (eP310101 k w x y).at3 X Y 1=0 := by
    simp [eP310101,Line.at3] <;> grind
  have h2 : (eP310102 k w x y).at3 X Y 1=0 := by
    simp [eP310102,Line.at3] <;> grind
  have root := twoLines (by decide : (1:Int)≠0) h1 h2 h0
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (4*(k:Int))) b0
  have b2 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tq b0
  have b6 := tm (tc x y (-4*(k:Int)^2)) b5
  have b7 := tm b0 (tx x y)
  have b8 := tm (tc x y (16*(k:Int)^2)) b7
  have b9 := tm b8 (ty x y)
  have b10 := ta b6 b9
  have b11 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 24*(k:Int)*(w.top:Int))) b0
  have b12 := tq (ty x y)
  have b13 := tm b11 b12
  have b14 := ta b10 b13
  have b15 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b16 := tm b12 (ty x y)
  have b17 := tm b15 b16
  have b18 := ta b14 b17
  have b19 := tq b12
  have b20 := tm (tc x y (-36*(w.center:Int)^2)) b19
  have b21 := ta b18 b20
  have b22 := tm b4 b21
  have b23 := tm (tc x y (4*(k:Int)^2)) b5
  have b24 := tm (tc x y (-8*(k:Int)^2)) b7
  have b25 := tm b24 (ty x y)
  have b26 := ta b23 b25
  have b27 := tm (tc x y (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b0
  have b28 := tm b27 b12
  have b29 := ta b26 b28
  have b30 := tm (tc x y (-4*(k:Int))) b0
  have b31 := tm (tc x y (16*(k:Int))) (tx x y)
  have b32 := tm b31 (ty x y)
  have b33 := ta b30 b32
  have b34 := tm b29 b33
  have b35 := ts b22 b34
  have b36 := tq b35
  have b37 := tm (tc x y (-1)) b36
  have b38 := tm (tc x y (0)) b35
  have b39 := tm (tc x y (8*(k:Int))) (tx x y)
  have b40 := tm b39 (ty x y)
  have b41 := tm (tc x y (-12*(w.center:Int))) b12
  have b42 := ta b40 b41
  have b43 := tm b29 b42
  have b44 := tm b1 b21
  have b45 := ts b43 b44
  have b46 := tm b38 b45
  have b47 := ta b37 b46
  have b48 := tq b45
  have b49 := tm (tc x y (1)) b48
  have b50 := ta b47 b49
  have b51 := tm (tc x y (4*(k:Int))) (tx x y)
  have b52 := tm b51 (ty x y)
  have b53 := ta b52 b41
  have b54 := tm b53 b35
  have b55 := tm b40 b45
  have b56 := ta b54 b55
  have b57 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b58 := tm b57 b12
  have b59 := ta b58 b17
  have b60 := ta b59 b20
  have b61 := tm b1 b33
  have b62 := tm b4 b42
  have b63 := ts b61 b62
  have b64 := tm b60 b63
  have b65 := ta b56 b64
  have b66 := tm b65 b63
  have b67 := ta b50 b66
  rw [← root]
  exact b67
#print axioms projectP31010

end Gate66
