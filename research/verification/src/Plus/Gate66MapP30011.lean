import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP300110 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((0)*(y^2)),
    ((((-16*(k:Int)^2)*((x^2)*x))*y)+(((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eP300111 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    ((((4*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 20*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP300112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((-8*(k:Int))*(x^2)),
    (((-8*(k:Int))*(x^2))+(((16*(k:Int))*x)*y)),
    ((((-8*(k:Int)^2)*((x^2)^2))+(((16*(k:Int)^2)*((x^2)*x))*y))+(((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP300113 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (1),
    (((4*(k:Int))*x)*y),
    ((((8*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetP30011 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (4*(k:Int))) p0
  let p2 := prodP (pc (-4*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := sqP py
  let p6 := prodP (pc (0)) p5
  let p7 := prodP p4 p6
  let p8 := prodP (pc (-16*(k:Int))) px
  let p9 := prodP p8 py
  let p10 := plus p1 p9
  let p11 := prodP (pc (-12*(w.center:Int))) p5
  let p12 := plus p10 p11
  let p13 := prodP (pc (-8*(k:Int))) p0
  let p14 := prodP (pc (-8*(k:Int))) px
  let p15 := prodP p14 py
  let p16 := plus p13 p15
  let p17 := minus p12 p16
  let p18 := prodP p17 p12
  let p19 := plus p7 p18
  let p20 := prodP (pc (16*(k:Int))) px
  let p21 := prodP p20 py
  let p22 := plus p13 p21
  let p23 := prodP p6 p22
  let p24 := minus p19 p23
  let p25 := prodP p0 px
  let p26 := prodP (pc (-16*(k:Int)^2)) p25
  let p27 := prodP p26 py
  let p28 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) p0
  let p29 := prodP p28 p5
  let p30 := plus p27 p29
  let p31 := prodP (pc (2)) p30
  let p32 := minus p24 p31
  let p33 := prodP p13 p30
  let p34 := minus p22 p4
  let p35 := sqP p0
  let p36 := prodP (pc (4*(k:Int)^2)) p35
  let p37 := prodP (pc (-8*(k:Int)^2)) p25
  let p38 := prodP p37 py
  let p39 := plus p36 p38
  let p40 := prodP (pc (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 20*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p0
  let p41 := prodP p40 p5
  let p42 := plus p39 p41
  let p43 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p44 := prodP p5 py
  let p45 := prodP p43 p44
  let p46 := plus p42 p45
  let p47 := prodP p34 p46
  let p48 := plus p33 p47
  let p49 := prodP (pc (-8*(k:Int)^2)) p35
  let p50 := prodP (pc (16*(k:Int)^2)) p25
  let p51 := prodP p50 py
  let p52 := plus p49 p51
  let p53 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) p0
  let p54 := prodP p53 p5
  let p55 := plus p52 p54
  let p56 := prodP p12 p55
  let p57 := minus p48 p56
  let p58 := prodP p32 p57
  let p59 := prodP p4 p30
  let p60 := prodP p17 p46
  let p61 := plus p59 p60
  let p62 := prodP p6 p55
  let p63 := minus p61 p62
  let p64 := prodP p13 p6
  let p65 := prodP p34 p12
  let p66 := plus p64 p65
  let p67 := prodP p12 p22
  let p68 := minus p66 p67
  let p69 := prodP (pc (2)) p46
  let p70 := minus p68 p69
  let p71 := prodP p63 p70
  let p72 := minus p58 p71
  let p73 := sqP p72
  let p74 := prodP (pc (0)) p73
  let p75 := prodP (pc (2)) p72
  let p76 := prodP p13 p16
  let p77 := prodP p34 p4
  let p78 := plus p76 p77
  let p79 := prodP p12 p13
  let p80 := minus p78 p79
  let p81 := prodP (pc (2)) p55
  let p82 := plus p80 p81
  let p83 := prodP p63 p82
  let p84 := prodP p4 p16
  let p85 := prodP p17 p4
  let p86 := plus p84 p85
  let p87 := prodP p6 p13
  let p88 := minus p86 p87
  let p89 := plus p88 p69
  let p90 := prodP p89 p57
  let p91 := minus p83 p90
  let p92 := prodP p75 p91
  let p93 := plus p74 p92
  let p94 := sqP p91
  let p95 := prodP (pc (1)) p94
  let p96 := plus p93 p95
  let p97 := prodP (pc (4*(k:Int))) px
  let p98 := prodP p97 py
  let p99 := prodP p98 p72
  let p100 := prodP (pc (8*(k:Int))) px
  let p101 := prodP p100 py
  let p102 := prodP (pc (12*(w.center:Int))) p5
  let p103 := plus p101 p102
  let p104 := prodP p103 p91
  let p105 := plus p99 p104
  let p106 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p107 := prodP p106 p5
  let p108 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p109 := prodP p108 p44
  let p110 := plus p107 p109
  let p111 := prodP p89 p70
  let p112 := prodP p32 p82
  let p113 := minus p111 p112
  let p114 := prodP p110 p113
  let p115 := plus p105 p114
  let p116 := prodP p115 p113
  let p117 := plus p96 p116
  p117

theorem projectP30011 (k : Nat) (w : Five) :
    Projected k w P3 ⟨false,false,true,true⟩ 20 (packetP30011 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP300110 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eP300110,Line.at3] <;> grind
  have h1 : (eP300111 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eP300111,Line.at3] <;> grind
  have h2 : (eP300112 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eP300112,Line.at3] <;> grind
  have h3 : (eP300113 k w x y).at3 X Y 1=0 := by
    simp [eP300113,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (4*(k:Int))) b0
  have b2 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tq (ty x y)
  have b6 := tm (tc x y (0)) b5
  have b7 := tm b4 b6
  have b8 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b9 := tm b8 (ty x y)
  have b10 := ta b1 b9
  have b11 := tm (tc x y (-12*(w.center:Int))) b5
  have b12 := ta b10 b11
  have b13 := tm (tc x y (-8*(k:Int))) b0
  have b14 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b15 := tm b14 (ty x y)
  have b16 := ta b13 b15
  have b17 := ts b12 b16
  have b18 := tm b17 b12
  have b19 := ta b7 b18
  have b20 := tm (tc x y (16*(k:Int))) (tx x y)
  have b21 := tm b20 (ty x y)
  have b22 := ta b13 b21
  have b23 := tm b6 b22
  have b24 := ts b19 b23
  have b25 := tm b0 (tx x y)
  have b26 := tm (tc x y (-16*(k:Int)^2)) b25
  have b27 := tm b26 (ty x y)
  have b28 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) b0
  have b29 := tm b28 b5
  have b30 := ta b27 b29
  have b31 := tm (tc x y (2)) b30
  have b32 := ts b24 b31
  have b33 := tm b13 b30
  have b34 := ts b22 b4
  have b35 := tq b0
  have b36 := tm (tc x y (4*(k:Int)^2)) b35
  have b37 := tm (tc x y (-8*(k:Int)^2)) b25
  have b38 := tm b37 (ty x y)
  have b39 := ta b36 b38
  have b40 := tm (tc x y (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 20*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b0
  have b41 := tm b40 b5
  have b42 := ta b39 b41
  have b43 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b44 := tm b5 (ty x y)
  have b45 := tm b43 b44
  have b46 := ta b42 b45
  have b47 := tm b34 b46
  have b48 := ta b33 b47
  have b49 := tm (tc x y (-8*(k:Int)^2)) b35
  have b50 := tm (tc x y (16*(k:Int)^2)) b25
  have b51 := tm b50 (ty x y)
  have b52 := ta b49 b51
  have b53 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) b0
  have b54 := tm b53 b5
  have b55 := ta b52 b54
  have b56 := tm b12 b55
  have b57 := ts b48 b56
  have b58 := tm b32 b57
  have b59 := tm b4 b30
  have b60 := tm b17 b46
  have b61 := ta b59 b60
  have b62 := tm b6 b55
  have b63 := ts b61 b62
  have b64 := tm b13 b6
  have b65 := tm b34 b12
  have b66 := ta b64 b65
  have b67 := tm b12 b22
  have b68 := ts b66 b67
  have b69 := tm (tc x y (2)) b46
  have b70 := ts b68 b69
  have b71 := tm b63 b70
  have b72 := ts b58 b71
  have b73 := tq b72
  have b74 := tm (tc x y (0)) b73
  have b75 := tm (tc x y (2)) b72
  have b76 := tm b13 b16
  have b77 := tm b34 b4
  have b78 := ta b76 b77
  have b79 := tm b12 b13
  have b80 := ts b78 b79
  have b81 := tm (tc x y (2)) b55
  have b82 := ta b80 b81
  have b83 := tm b63 b82
  have b84 := tm b4 b16
  have b85 := tm b17 b4
  have b86 := ta b84 b85
  have b87 := tm b6 b13
  have b88 := ts b86 b87
  have b89 := ta b88 b69
  have b90 := tm b89 b57
  have b91 := ts b83 b90
  have b92 := tm b75 b91
  have b93 := ta b74 b92
  have b94 := tq b91
  have b95 := tm (tc x y (1)) b94
  have b96 := ta b93 b95
  have b97 := tm (tc x y (4*(k:Int))) (tx x y)
  have b98 := tm b97 (ty x y)
  have b99 := tm b98 b72
  have b100 := tm (tc x y (8*(k:Int))) (tx x y)
  have b101 := tm b100 (ty x y)
  have b102 := tm (tc x y (12*(w.center:Int))) b5
  have b103 := ta b101 b102
  have b104 := tm b103 b91
  have b105 := ta b99 b104
  have b106 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b107 := tm b106 b5
  have b108 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b109 := tm b108 b44
  have b110 := ta b107 b109
  have b111 := tm b89 b70
  have b112 := tm b32 b82
  have b113 := ts b111 b112
  have b114 := tm b110 b113
  have b115 := ta b105 b114
  have b116 := tm b115 b113
  have b117 := ta b96 b116
  rw [← root]
  exact b117
#print axioms projectP30011

end Gate66
