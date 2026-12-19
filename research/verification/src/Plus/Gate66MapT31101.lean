import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT311010 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*(x^2))+((24*(w.center:Int))*(y^2))),
    (((-4*(k:Int))*(x^2))+((24*(w.center:Int))*(y^2))),
    ((((((-6*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT311011 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-12*(k:Int))*x)*y),
    (((-2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((((-4*(k:Int)^2)*((x^2)*x))*y)+(((-48*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT311012 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((16*(k:Int))*x)*y),
    ((((4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((24*(w.center:Int))*(y^2))),
    (((((8*(k:Int)^2)*((x^2)*x))*y)+(((48*(w.center:Int)*(k:Int) - 16*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT311013 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (2),
    (((4*(k:Int))*x)*y),
    ((((2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetT31101 (k : Nat) (w : Five) : Packet :=
  let p0 := prodP (pc (-12*(k:Int))) px
  let p1 := prodP p0 py
  let p2 := sqP px
  let p3 := prodP (pc (-4*(k:Int))) p2
  let p4 := sqP py
  let p5 := prodP (pc (24*(w.center:Int))) p4
  let p6 := plus p3 p5
  let p7 := prodP p1 p6
  let p8 := prodP (pc (-2*(k:Int))) p2
  let p9 := prodP (pc (-12*(w.center:Int))) p4
  let p10 := plus p8 p9
  let p11 := minus p10 p6
  let p12 := prodP p11 p10
  let p13 := plus p7 p12
  let p14 := prodP (pc (4*(k:Int))) p2
  let p15 := prodP (pc (8*(k:Int))) px
  let p16 := prodP p15 py
  let p17 := plus p14 p16
  let p18 := plus p17 p5
  let p19 := prodP p6 p18
  let p20 := minus p13 p19
  let p21 := sqP p2
  let p22 := prodP (pc (-6*(k:Int)^2)) p21
  let p23 := prodP p2 px
  let p24 := prodP (pc (8*(k:Int)^2)) p23
  let p25 := prodP p24 py
  let p26 := plus p22 p25
  let p27 := prodP (pc (24*(w.center:Int)*(k:Int) + 48*(k:Int)*(w.top:Int))) p2
  let p28 := prodP p27 p4
  let p29 := plus p26 p28
  let p30 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p31 := prodP p4 py
  let p32 := prodP p30 p31
  let p33 := plus p29 p32
  let p34 := sqP p4
  let p35 := prodP (pc (72*(w.center:Int)^2)) p34
  let p36 := plus p33 p35
  let p37 := prodP (pc (-2)) p36
  let p38 := minus p20 p37
  let p39 := prodP (pc (16*(k:Int))) px
  let p40 := prodP p39 py
  let p41 := prodP p40 p36
  let p42 := minus p18 p1
  let p43 := prodP (pc (-4*(k:Int)^2)) p23
  let p44 := prodP p43 py
  let p45 := prodP (pc (-48*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) p2
  let p46 := prodP p45 p4
  let p47 := plus p44 p46
  let p48 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p49 := prodP p48 p31
  let p50 := plus p47 p49
  let p51 := prodP p42 p50
  let p52 := plus p41 p51
  let p53 := prodP (pc (48*(w.center:Int)*(k:Int) - 16*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) p2
  let p54 := prodP p53 p4
  let p55 := plus p25 p54
  let p56 := prodP (pc (48*(w.center:Int)*(k:Int))) px
  let p57 := prodP p56 p31
  let p58 := plus p55 p57
  let p59 := prodP p10 p58
  let p60 := minus p52 p59
  let p61 := prodP p38 p60
  let p62 := prodP p1 p36
  let p63 := prodP p11 p50
  let p64 := plus p62 p63
  let p65 := prodP p6 p58
  let p66 := minus p64 p65
  let p67 := prodP p40 p6
  let p68 := prodP p42 p10
  let p69 := plus p67 p68
  let p70 := prodP p10 p18
  let p71 := minus p69 p70
  let p72 := prodP (pc (-2)) p50
  let p73 := minus p71 p72
  let p74 := prodP p66 p73
  let p75 := minus p61 p74
  let p76 := sqP p75
  let p77 := prodP (pc (0)) p76
  let p78 := prodP (pc (2)) p75
  let p79 := prodP p42 p1
  let p80 := plus p67 p79
  let p81 := prodP p10 p40
  let p82 := minus p80 p81
  let p83 := prodP (pc (-2)) p58
  let p84 := plus p82 p83
  let p85 := prodP p66 p84
  let p86 := prodP p11 p1
  let p87 := plus p7 p86
  let p88 := prodP p6 p40
  let p89 := minus p87 p88
  let p90 := plus p89 p72
  let p91 := prodP p90 p60
  let p92 := minus p85 p91
  let p93 := prodP p78 p92
  let p94 := plus p77 p93
  let p95 := sqP p92
  let p96 := prodP (pc (2)) p95
  let p97 := plus p94 p96
  let p98 := prodP (pc (4*(k:Int))) px
  let p99 := prodP p98 py
  let p100 := prodP p99 p75
  let p101 := prodP (pc (2*(k:Int))) p2
  let p102 := plus p101 p16
  let p103 := prodP (pc (12*(w.center:Int))) p4
  let p104 := plus p102 p103
  let p105 := prodP p104 p92
  let p106 := plus p100 p105
  let p107 := prodP (pc (4*(k:Int)^2)) p23
  let p108 := prodP p107 py
  let p109 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p2
  let p110 := prodP p109 p4
  let p111 := plus p108 p110
  let p112 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p113 := prodP p112 p31
  let p114 := plus p111 p113
  let p115 := prodP p90 p73
  let p116 := prodP p38 p84
  let p117 := minus p115 p116
  let p118 := prodP p114 p117
  let p119 := plus p106 p118
  let p120 := prodP p119 p117
  let p121 := plus p97 p120
  p121

theorem projectT31101 (k : Nat) (w : Five) :
    Projected k w T3 ⟨true,true,false,true⟩ 20 (packetT31101 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT311010 k w x y).at3 X Y 1*1=(-2)*X^2 := by
    simp [eT311010,Line.at3] <;> grind
  have h1 : (eT311011 k w x y).at3 X Y 1*1=(-2)*X*Y := by
    simp [eT311011,Line.at3] <;> grind
  have h2 : (eT311012 k w x y).at3 X Y 1*1=(-2)*Y^2 := by
    simp [eT311012,Line.at3] <;> grind
  have h3 : (eT311013 k w x y).at3 X Y 1=0 := by
    simp [eT311013,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tm (tc x y (-12*(k:Int))) (tx x y)
  have b1 := tm b0 (ty x y)
  have b2 := tq (tx x y)
  have b3 := tm (tc x y (-4*(k:Int))) b2
  have b4 := tq (ty x y)
  have b5 := tm (tc x y (24*(w.center:Int))) b4
  have b6 := ta b3 b5
  have b7 := tm b1 b6
  have b8 := tm (tc x y (-2*(k:Int))) b2
  have b9 := tm (tc x y (-12*(w.center:Int))) b4
  have b10 := ta b8 b9
  have b11 := ts b10 b6
  have b12 := tm b11 b10
  have b13 := ta b7 b12
  have b14 := tm (tc x y (4*(k:Int))) b2
  have b15 := tm (tc x y (8*(k:Int))) (tx x y)
  have b16 := tm b15 (ty x y)
  have b17 := ta b14 b16
  have b18 := ta b17 b5
  have b19 := tm b6 b18
  have b20 := ts b13 b19
  have b21 := tq b2
  have b22 := tm (tc x y (-6*(k:Int)^2)) b21
  have b23 := tm b2 (tx x y)
  have b24 := tm (tc x y (8*(k:Int)^2)) b23
  have b25 := tm b24 (ty x y)
  have b26 := ta b22 b25
  have b27 := tm (tc x y (24*(w.center:Int)*(k:Int) + 48*(k:Int)*(w.top:Int))) b2
  have b28 := tm b27 b4
  have b29 := ta b26 b28
  have b30 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b31 := tm b4 (ty x y)
  have b32 := tm b30 b31
  have b33 := ta b29 b32
  have b34 := tq b4
  have b35 := tm (tc x y (72*(w.center:Int)^2)) b34
  have b36 := ta b33 b35
  have b37 := tm (tc x y (-2)) b36
  have b38 := ts b20 b37
  have b39 := tm (tc x y (16*(k:Int))) (tx x y)
  have b40 := tm b39 (ty x y)
  have b41 := tm b40 b36
  have b42 := ts b18 b1
  have b43 := tm (tc x y (-4*(k:Int)^2)) b23
  have b44 := tm b43 (ty x y)
  have b45 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) b2
  have b46 := tm b45 b4
  have b47 := ta b44 b46
  have b48 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b49 := tm b48 b31
  have b50 := ta b47 b49
  have b51 := tm b42 b50
  have b52 := ta b41 b51
  have b53 := tm (tc x y (48*(w.center:Int)*(k:Int) - 16*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) b2
  have b54 := tm b53 b4
  have b55 := ta b25 b54
  have b56 := tm (tc x y (48*(w.center:Int)*(k:Int))) (tx x y)
  have b57 := tm b56 b31
  have b58 := ta b55 b57
  have b59 := tm b10 b58
  have b60 := ts b52 b59
  have b61 := tm b38 b60
  have b62 := tm b1 b36
  have b63 := tm b11 b50
  have b64 := ta b62 b63
  have b65 := tm b6 b58
  have b66 := ts b64 b65
  have b67 := tm b40 b6
  have b68 := tm b42 b10
  have b69 := ta b67 b68
  have b70 := tm b10 b18
  have b71 := ts b69 b70
  have b72 := tm (tc x y (-2)) b50
  have b73 := ts b71 b72
  have b74 := tm b66 b73
  have b75 := ts b61 b74
  have b76 := tq b75
  have b77 := tm (tc x y (0)) b76
  have b78 := tm (tc x y (2)) b75
  have b79 := tm b42 b1
  have b80 := ta b67 b79
  have b81 := tm b10 b40
  have b82 := ts b80 b81
  have b83 := tm (tc x y (-2)) b58
  have b84 := ta b82 b83
  have b85 := tm b66 b84
  have b86 := tm b11 b1
  have b87 := ta b7 b86
  have b88 := tm b6 b40
  have b89 := ts b87 b88
  have b90 := ta b89 b72
  have b91 := tm b90 b60
  have b92 := ts b85 b91
  have b93 := tm b78 b92
  have b94 := ta b77 b93
  have b95 := tq b92
  have b96 := tm (tc x y (2)) b95
  have b97 := ta b94 b96
  have b98 := tm (tc x y (4*(k:Int))) (tx x y)
  have b99 := tm b98 (ty x y)
  have b100 := tm b99 b75
  have b101 := tm (tc x y (2*(k:Int))) b2
  have b102 := ta b101 b16
  have b103 := tm (tc x y (12*(w.center:Int))) b4
  have b104 := ta b102 b103
  have b105 := tm b104 b92
  have b106 := ta b100 b105
  have b107 := tm (tc x y (4*(k:Int)^2)) b23
  have b108 := tm b107 (ty x y)
  have b109 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b2
  have b110 := tm b109 b4
  have b111 := ta b108 b110
  have b112 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b113 := tm b112 b31
  have b114 := ta b111 b113
  have b115 := tm b90 b73
  have b116 := tm b38 b84
  have b117 := ts b115 b116
  have b118 := tm b114 b117
  have b119 := ta b106 b118
  have b120 := tm b119 b117
  have b121 := ta b97 b120
  rw [← root]
  exact b121
#print axioms projectT31101

end Gate66
