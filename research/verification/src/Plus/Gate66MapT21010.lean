import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT210100 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT210101 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((4*(k:Int))*(x^2)),
    (((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT210102 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((-2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((-4*(k:Int))*(x^2))+(((16*(k:Int))*x)*y)),
    ((((((-5*(k:Int)^2)*((x^2)^2))+(((20*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT21010 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (4*(k:Int))) p0
  let p2 := prodP (pc (-8*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := sqP p0
  let p6 := prodP (pc (-5*(k:Int)^2)) p5
  let p7 := prodP p0 px
  let p8 := prodP (pc (20*(k:Int)^2)) p7
  let p9 := prodP p8 py
  let p10 := plus p6 p9
  let p11 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 24*(k:Int)*(w.top:Int))) p0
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
  let p39 := prodP (pc (-2*(k:Int))) p0
  let p40 := prodP (pc (8*(k:Int))) px
  let p41 := prodP p40 py
  let p42 := plus p39 p41
  let p43 := prodP (pc (-12*(w.center:Int))) p12
  let p44 := plus p42 p43
  let p45 := prodP p29 p44
  let p46 := prodP p1 p21
  let p47 := minus p45 p46
  let p48 := prodP p38 p47
  let p49 := plus p37 p48
  let p50 := sqP p47
  let p51 := prodP (pc (1)) p50
  let p52 := plus p49 p51
  let p53 := prodP (pc (4*(k:Int))) px
  let p54 := prodP p53 py
  let p55 := plus p39 p54
  let p56 := plus p55 p43
  let p57 := prodP p56 p35
  let p58 := prodP p41 p47
  let p59 := plus p57 p58
  let p60 := prodP (pc (-(k:Int)^2)) p5
  let p61 := prodP (pc (4*(k:Int)^2)) p7
  let p62 := prodP p61 py
  let p63 := plus p60 p62
  let p64 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p65 := prodP p64 p12
  let p66 := plus p63 p65
  let p67 := plus p66 p17
  let p68 := plus p67 p20
  let p69 := prodP p1 p33
  let p70 := prodP p4 p44
  let p71 := minus p69 p70
  let p72 := prodP p68 p71
  let p73 := plus p59 p72
  let p74 := prodP p73 p71
  let p75 := plus p52 p74
  p75

theorem projectT21010 (k : Nat) (w : Five) :
    Projected k w T2 ⟨true,false,true,false⟩ 12 (packetT21010 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT210100 k w x y).at3 X Y 1=0 := by
    simp [eT210100,Conic.at3] <;> grind
  have h1 : (eT210101 k w x y).at3 X Y 1=0 := by
    simp [eT210101,Line.at3] <;> grind
  have h2 : (eT210102 k w x y).at3 X Y 1=0 := by
    simp [eT210102,Line.at3] <;> grind
  have root := twoLines (by decide : (1:Int)≠0) h1 h2 h0
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (4*(k:Int))) b0
  have b2 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tq b0
  have b6 := tm (tc x y (-5*(k:Int)^2)) b5
  have b7 := tm b0 (tx x y)
  have b8 := tm (tc x y (20*(k:Int)^2)) b7
  have b9 := tm b8 (ty x y)
  have b10 := ta b6 b9
  have b11 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 24*(k:Int)*(w.top:Int))) b0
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
  have b39 := tm (tc x y (-2*(k:Int))) b0
  have b40 := tm (tc x y (8*(k:Int))) (tx x y)
  have b41 := tm b40 (ty x y)
  have b42 := ta b39 b41
  have b43 := tm (tc x y (-12*(w.center:Int))) b12
  have b44 := ta b42 b43
  have b45 := tm b29 b44
  have b46 := tm b1 b21
  have b47 := ts b45 b46
  have b48 := tm b38 b47
  have b49 := ta b37 b48
  have b50 := tq b47
  have b51 := tm (tc x y (1)) b50
  have b52 := ta b49 b51
  have b53 := tm (tc x y (4*(k:Int))) (tx x y)
  have b54 := tm b53 (ty x y)
  have b55 := ta b39 b54
  have b56 := ta b55 b43
  have b57 := tm b56 b35
  have b58 := tm b41 b47
  have b59 := ta b57 b58
  have b60 := tm (tc x y (-(k:Int)^2)) b5
  have b61 := tm (tc x y (4*(k:Int)^2)) b7
  have b62 := tm b61 (ty x y)
  have b63 := ta b60 b62
  have b64 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b65 := tm b64 b12
  have b66 := ta b63 b65
  have b67 := ta b66 b17
  have b68 := ta b67 b20
  have b69 := tm b1 b33
  have b70 := tm b4 b44
  have b71 := ts b69 b70
  have b72 := tm b68 b71
  have b73 := ta b59 b72
  have b74 := tm b73 b71
  have b75 := ta b52 b74
  rw [← root]
  exact b75
#print axioms projectT21010

end Gate66
