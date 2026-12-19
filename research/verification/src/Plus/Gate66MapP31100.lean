import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP311000 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((8*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((-24*(w.center:Int))*(y^2))),
    ((0)*(y^2)),
    ((((((-16*(k:Int)^2)*((x^2)*x))*y)+(((48*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eP311001 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*(x^2))+(((4*(k:Int))*x)*y)),
    (((-4*(k:Int))*(x^2))+(((16*(k:Int))*x)*y)),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((24*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eP311002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((8*(k:Int))*(x^2)),
    (((-16*(k:Int))*x)*y),
    ((((-16*(k:Int)^2)*((x^2)*x))*y)+(((48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP311003 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    ((((4*(k:Int))*x)*y)+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    (((((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetP31100 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-8*(k:Int))) p0
  let p2 := prodP (pc (4*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := sqP py
  let p6 := prodP (pc (0)) p5
  let p7 := prodP p4 p6
  let p8 := prodP (pc (-4*(k:Int))) p0
  let p9 := prodP (pc (16*(k:Int))) px
  let p10 := prodP p9 py
  let p11 := plus p8 p10
  let p12 := prodP (pc (8*(k:Int))) p0
  let p13 := prodP (pc (8*(k:Int))) px
  let p14 := prodP p13 py
  let p15 := plus p12 p14
  let p16 := prodP (pc (-24*(w.center:Int))) p5
  let p17 := plus p15 p16
  let p18 := minus p11 p17
  let p19 := prodP p18 p11
  let p20 := plus p7 p19
  let p21 := prodP (pc (-16*(k:Int))) px
  let p22 := prodP p21 py
  let p23 := prodP p6 p22
  let p24 := minus p20 p23
  let p25 := prodP p0 px
  let p26 := prodP (pc (-16*(k:Int)^2)) p25
  let p27 := prodP p26 py
  let p28 := prodP (pc (48*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p0
  let p29 := prodP p28 p5
  let p30 := plus p27 p29
  let p31 := prodP (pc (48*(w.center:Int)*(k:Int))) px
  let p32 := prodP p5 py
  let p33 := prodP p31 p32
  let p34 := plus p30 p33
  let p35 := sqP p5
  let p36 := prodP (pc (-72*(w.center:Int)^2)) p35
  let p37 := plus p34 p36
  let p38 := prodP (pc (2)) p37
  let p39 := minus p24 p38
  let p40 := prodP p12 p37
  let p41 := minus p22 p4
  let p42 := sqP p0
  let p43 := prodP (pc (-4*(k:Int)^2)) p42
  let p44 := prodP (pc (24*(k:Int)^2)) p25
  let p45 := prodP p44 py
  let p46 := plus p43 p45
  let p47 := prodP (pc (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) p0
  let p48 := prodP p47 p5
  let p49 := plus p46 p48
  let p50 := prodP p41 p49
  let p51 := plus p40 p50
  let p52 := prodP (pc (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p0
  let p53 := prodP p52 p5
  let p54 := plus p27 p53
  let p55 := prodP p11 p54
  let p56 := minus p51 p55
  let p57 := prodP p39 p56
  let p58 := prodP p4 p37
  let p59 := prodP p18 p49
  let p60 := plus p58 p59
  let p61 := prodP p6 p54
  let p62 := minus p60 p61
  let p63 := prodP p12 p6
  let p64 := prodP p41 p11
  let p65 := plus p63 p64
  let p66 := prodP p11 p22
  let p67 := minus p65 p66
  let p68 := prodP (pc (2)) p49
  let p69 := minus p67 p68
  let p70 := prodP p62 p69
  let p71 := minus p57 p70
  let p72 := sqP p71
  let p73 := prodP (pc (-1)) p72
  let p74 := prodP (pc (0)) p71
  let p75 := prodP p12 p17
  let p76 := prodP p41 p4
  let p77 := plus p75 p76
  let p78 := prodP p11 p12
  let p79 := minus p77 p78
  let p80 := prodP (pc (2)) p54
  let p81 := plus p79 p80
  let p82 := prodP p62 p81
  let p83 := prodP p4 p17
  let p84 := prodP p18 p4
  let p85 := plus p83 p84
  let p86 := prodP p6 p12
  let p87 := minus p85 p86
  let p88 := plus p87 p68
  let p89 := prodP p88 p56
  let p90 := minus p82 p89
  let p91 := prodP p74 p90
  let p92 := plus p73 p91
  let p93 := sqP p90
  let p94 := prodP (pc (1)) p93
  let p95 := plus p92 p94
  let p96 := prodP (pc (-12*(w.center:Int))) p5
  let p97 := plus p3 p96
  let p98 := prodP p97 p71
  let p99 := prodP p14 p90
  let p100 := plus p98 p99
  let p101 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p102 := prodP p101 p5
  let p103 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p104 := prodP p103 p32
  let p105 := plus p102 p104
  let p106 := prodP (pc (-36*(w.center:Int)^2)) p35
  let p107 := plus p105 p106
  let p108 := prodP p88 p69
  let p109 := prodP p39 p81
  let p110 := minus p108 p109
  let p111 := prodP p107 p110
  let p112 := plus p100 p111
  let p113 := prodP p112 p110
  let p114 := plus p95 p113
  p114

theorem projectP31100 (k : Nat) (w : Five) :
    Projected k w P3 ⟨true,true,false,false⟩ 20 (packetP31100 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP311000 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eP311000,Line.at3] <;> grind
  have h1 : (eP311001 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eP311001,Line.at3] <;> grind
  have h2 : (eP311002 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eP311002,Line.at3] <;> grind
  have h3 : (eP311003 k w x y).at3 X Y 1=0 := by
    simp [eP311003,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-8*(k:Int))) b0
  have b2 := tm (tc x y (4*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tq (ty x y)
  have b6 := tm (tc x y (0)) b5
  have b7 := tm b4 b6
  have b8 := tm (tc x y (-4*(k:Int))) b0
  have b9 := tm (tc x y (16*(k:Int))) (tx x y)
  have b10 := tm b9 (ty x y)
  have b11 := ta b8 b10
  have b12 := tm (tc x y (8*(k:Int))) b0
  have b13 := tm (tc x y (8*(k:Int))) (tx x y)
  have b14 := tm b13 (ty x y)
  have b15 := ta b12 b14
  have b16 := tm (tc x y (-24*(w.center:Int))) b5
  have b17 := ta b15 b16
  have b18 := ts b11 b17
  have b19 := tm b18 b11
  have b20 := ta b7 b19
  have b21 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b22 := tm b21 (ty x y)
  have b23 := tm b6 b22
  have b24 := ts b20 b23
  have b25 := tm b0 (tx x y)
  have b26 := tm (tc x y (-16*(k:Int)^2)) b25
  have b27 := tm b26 (ty x y)
  have b28 := tm (tc x y (48*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b0
  have b29 := tm b28 b5
  have b30 := ta b27 b29
  have b31 := tm (tc x y (48*(w.center:Int)*(k:Int))) (tx x y)
  have b32 := tm b5 (ty x y)
  have b33 := tm b31 b32
  have b34 := ta b30 b33
  have b35 := tq b5
  have b36 := tm (tc x y (-72*(w.center:Int)^2)) b35
  have b37 := ta b34 b36
  have b38 := tm (tc x y (2)) b37
  have b39 := ts b24 b38
  have b40 := tm b12 b37
  have b41 := ts b22 b4
  have b42 := tq b0
  have b43 := tm (tc x y (-4*(k:Int)^2)) b42
  have b44 := tm (tc x y (24*(k:Int)^2)) b25
  have b45 := tm b44 (ty x y)
  have b46 := ta b43 b45
  have b47 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) b0
  have b48 := tm b47 b5
  have b49 := ta b46 b48
  have b50 := tm b41 b49
  have b51 := ta b40 b50
  have b52 := tm (tc x y (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b0
  have b53 := tm b52 b5
  have b54 := ta b27 b53
  have b55 := tm b11 b54
  have b56 := ts b51 b55
  have b57 := tm b39 b56
  have b58 := tm b4 b37
  have b59 := tm b18 b49
  have b60 := ta b58 b59
  have b61 := tm b6 b54
  have b62 := ts b60 b61
  have b63 := tm b12 b6
  have b64 := tm b41 b11
  have b65 := ta b63 b64
  have b66 := tm b11 b22
  have b67 := ts b65 b66
  have b68 := tm (tc x y (2)) b49
  have b69 := ts b67 b68
  have b70 := tm b62 b69
  have b71 := ts b57 b70
  have b72 := tq b71
  have b73 := tm (tc x y (-1)) b72
  have b74 := tm (tc x y (0)) b71
  have b75 := tm b12 b17
  have b76 := tm b41 b4
  have b77 := ta b75 b76
  have b78 := tm b11 b12
  have b79 := ts b77 b78
  have b80 := tm (tc x y (2)) b54
  have b81 := ta b79 b80
  have b82 := tm b62 b81
  have b83 := tm b4 b17
  have b84 := tm b18 b4
  have b85 := ta b83 b84
  have b86 := tm b6 b12
  have b87 := ts b85 b86
  have b88 := ta b87 b68
  have b89 := tm b88 b56
  have b90 := ts b82 b89
  have b91 := tm b74 b90
  have b92 := ta b73 b91
  have b93 := tq b90
  have b94 := tm (tc x y (1)) b93
  have b95 := ta b92 b94
  have b96 := tm (tc x y (-12*(w.center:Int))) b5
  have b97 := ta b3 b96
  have b98 := tm b97 b71
  have b99 := tm b14 b90
  have b100 := ta b98 b99
  have b101 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b102 := tm b101 b5
  have b103 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b104 := tm b103 b32
  have b105 := ta b102 b104
  have b106 := tm (tc x y (-36*(w.center:Int)^2)) b35
  have b107 := ta b105 b106
  have b108 := tm b88 b69
  have b109 := tm b39 b81
  have b110 := ts b108 b109
  have b111 := tm b107 b110
  have b112 := ta b100 b111
  have b113 := tm b112 b110
  have b114 := ta b95 b113
  rw [← root]
  exact b114
#print axioms projectP31100

end Gate66
