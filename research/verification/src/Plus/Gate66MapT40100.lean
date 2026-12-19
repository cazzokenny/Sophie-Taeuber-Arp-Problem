import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT401000 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((-4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((-24*(w.center:Int))*(y^2))),
    (((16*(k:Int))*x)*y),
    ((((((-2*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2)*(x^2))*(y^2)))+(((48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT401001 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((4*(k:Int))*x)*y),
    ((((2*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT401002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((0)*(y^2)),
    ((((-12*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((24*(w.center:Int))*(y^2))),
    (((((-16*(k:Int)^2)*((x^2)^2))+(((24*(k:Int)^2)*((x^2)*x))*y))+(((48*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT401003 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (0),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT40100 (k : Nat) (w : Five) : Packet :=
  let p0 := prodP (pc (4*(k:Int))) px
  let p1 := prodP p0 py
  let p2 := prodP (pc (16*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := prodP p1 p3
  let p5 := sqP px
  let p6 := prodP (pc (2*(k:Int))) p5
  let p7 := prodP (pc (-4*(k:Int))) px
  let p8 := prodP p7 py
  let p9 := plus p6 p8
  let p10 := sqP py
  let p11 := prodP (pc (-12*(w.center:Int))) p10
  let p12 := plus p9 p11
  let p13 := prodP (pc (-4*(k:Int))) p5
  let p14 := prodP (pc (8*(k:Int))) px
  let p15 := prodP p14 py
  let p16 := plus p13 p15
  let p17 := prodP (pc (-24*(w.center:Int))) p10
  let p18 := plus p16 p17
  let p19 := minus p12 p18
  let p20 := prodP p19 p12
  let p21 := plus p4 p20
  let p22 := prodP (pc (-12*(k:Int))) p5
  let p23 := plus p22 p15
  let p24 := prodP (pc (24*(w.center:Int))) p10
  let p25 := plus p23 p24
  let p26 := prodP p3 p25
  let p27 := minus p21 p26
  let p28 := sqP p5
  let p29 := prodP (pc (-2*(k:Int)^2)) p28
  let p30 := prodP p5 px
  let p31 := prodP (pc (8*(k:Int)^2)) p30
  let p32 := prodP p31 py
  let p33 := plus p29 p32
  let p34 := prodP (pc (-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2)) p5
  let p35 := prodP p34 p10
  let p36 := plus p33 p35
  let p37 := prodP (pc (48*(w.center:Int)*(k:Int))) px
  let p38 := prodP p10 py
  let p39 := prodP p37 p38
  let p40 := plus p36 p39
  let p41 := sqP p10
  let p42 := prodP (pc (-72*(w.center:Int)^2)) p41
  let p43 := plus p40 p42
  let p44 := prodP (pc (2)) p43
  let p45 := minus p27 p44
  let p46 := prodP (pc (0)) p10
  let p47 := prodP p46 p43
  let p48 := minus p25 p1
  let p49 := prodP (pc (4*(k:Int)^2)) p28
  let p50 := prodP (pc (-4*(k:Int)^2)) p30
  let p51 := prodP p50 py
  let p52 := plus p49 p51
  let p53 := prodP (pc (24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p5
  let p54 := prodP p53 p10
  let p55 := plus p52 p54
  let p56 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p57 := prodP p56 p38
  let p58 := plus p55 p57
  let p59 := prodP p48 p58
  let p60 := plus p47 p59
  let p61 := prodP (pc (-16*(k:Int)^2)) p28
  let p62 := prodP (pc (24*(k:Int)^2)) p30
  let p63 := prodP p62 py
  let p64 := plus p61 p63
  let p65 := prodP (pc (48*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 48*(k:Int)*(w.top:Int))) p5
  let p66 := prodP p65 p10
  let p67 := plus p64 p66
  let p68 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p69 := prodP p68 p38
  let p70 := plus p67 p69
  let p71 := prodP p12 p70
  let p72 := minus p60 p71
  let p73 := prodP p45 p72
  let p74 := prodP p1 p43
  let p75 := prodP p19 p58
  let p76 := plus p74 p75
  let p77 := prodP p3 p70
  let p78 := minus p76 p77
  let p79 := prodP p46 p3
  let p80 := prodP p48 p12
  let p81 := plus p79 p80
  let p82 := prodP p12 p25
  let p83 := minus p81 p82
  let p84 := prodP (pc (2)) p58
  let p85 := minus p83 p84
  let p86 := prodP p78 p85
  let p87 := minus p73 p86
  let p88 := sqP p87
  let p89 := prodP (pc (-1)) p88
  let p90 := prodP (pc (0)) p87
  let p91 := prodP p46 p18
  let p92 := prodP p48 p1
  let p93 := plus p91 p92
  let p94 := prodP p12 p46
  let p95 := minus p93 p94
  let p96 := prodP (pc (2)) p70
  let p97 := plus p95 p96
  let p98 := prodP p78 p97
  let p99 := prodP p1 p18
  let p100 := prodP p19 p1
  let p101 := plus p99 p100
  let p102 := prodP p3 p46
  let p103 := minus p101 p102
  let p104 := plus p103 p84
  let p105 := prodP p104 p72
  let p106 := minus p98 p105
  let p107 := prodP p90 p106
  let p108 := plus p89 p107
  let p109 := sqP p106
  let p110 := prodP (pc (0)) p109
  let p111 := plus p108 p110
  let p112 := prodP (pc (-2*(k:Int))) p5
  let p113 := plus p112 p1
  let p114 := plus p113 p11
  let p115 := prodP p114 p87
  let p116 := prodP p15 p106
  let p117 := plus p115 p116
  let p118 := prodP (pc (-(k:Int)^2)) p28
  let p119 := prodP (pc (4*(k:Int)^2)) p30
  let p120 := prodP p119 py
  let p121 := plus p118 p120
  let p122 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p5
  let p123 := prodP p122 p10
  let p124 := plus p121 p123
  let p125 := plus p124 p57
  let p126 := prodP (pc (-36*(w.center:Int)^2)) p41
  let p127 := plus p125 p126
  let p128 := prodP p104 p85
  let p129 := prodP p45 p97
  let p130 := minus p128 p129
  let p131 := prodP p127 p130
  let p132 := plus p117 p131
  let p133 := prodP p132 p130
  let p134 := plus p111 p133
  p134

theorem projectT40100 (k : Nat) (w : Five) :
    Projected k w T4 ⟨false,true,false,false⟩ 20 (packetT40100 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT401000 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eT401000,Line.at3] <;> grind
  have h1 : (eT401001 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eT401001,Line.at3] <;> grind
  have h2 : (eT401002 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eT401002,Line.at3] <;> grind
  have h3 : (eT401003 k w x y).at3 X Y 1=0 := by
    simp [eT401003,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tm (tc x y (4*(k:Int))) (tx x y)
  have b1 := tm b0 (ty x y)
  have b2 := tm (tc x y (16*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := tm b1 b3
  have b5 := tq (tx x y)
  have b6 := tm (tc x y (2*(k:Int))) b5
  have b7 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b8 := tm b7 (ty x y)
  have b9 := ta b6 b8
  have b10 := tq (ty x y)
  have b11 := tm (tc x y (-12*(w.center:Int))) b10
  have b12 := ta b9 b11
  have b13 := tm (tc x y (-4*(k:Int))) b5
  have b14 := tm (tc x y (8*(k:Int))) (tx x y)
  have b15 := tm b14 (ty x y)
  have b16 := ta b13 b15
  have b17 := tm (tc x y (-24*(w.center:Int))) b10
  have b18 := ta b16 b17
  have b19 := ts b12 b18
  have b20 := tm b19 b12
  have b21 := ta b4 b20
  have b22 := tm (tc x y (-12*(k:Int))) b5
  have b23 := ta b22 b15
  have b24 := tm (tc x y (24*(w.center:Int))) b10
  have b25 := ta b23 b24
  have b26 := tm b3 b25
  have b27 := ts b21 b26
  have b28 := tq b5
  have b29 := tm (tc x y (-2*(k:Int)^2)) b28
  have b30 := tm b5 (tx x y)
  have b31 := tm (tc x y (8*(k:Int)^2)) b30
  have b32 := tm b31 (ty x y)
  have b33 := ta b29 b32
  have b34 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2)) b5
  have b35 := tm b34 b10
  have b36 := ta b33 b35
  have b37 := tm (tc x y (48*(w.center:Int)*(k:Int))) (tx x y)
  have b38 := tm b10 (ty x y)
  have b39 := tm b37 b38
  have b40 := ta b36 b39
  have b41 := tq b10
  have b42 := tm (tc x y (-72*(w.center:Int)^2)) b41
  have b43 := ta b40 b42
  have b44 := tm (tc x y (2)) b43
  have b45 := ts b27 b44
  have b46 := tm (tc x y (0)) b10
  have b47 := tm b46 b43
  have b48 := ts b25 b1
  have b49 := tm (tc x y (4*(k:Int)^2)) b28
  have b50 := tm (tc x y (-4*(k:Int)^2)) b30
  have b51 := tm b50 (ty x y)
  have b52 := ta b49 b51
  have b53 := tm (tc x y (24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b5
  have b54 := tm b53 b10
  have b55 := ta b52 b54
  have b56 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b57 := tm b56 b38
  have b58 := ta b55 b57
  have b59 := tm b48 b58
  have b60 := ta b47 b59
  have b61 := tm (tc x y (-16*(k:Int)^2)) b28
  have b62 := tm (tc x y (24*(k:Int)^2)) b30
  have b63 := tm b62 (ty x y)
  have b64 := ta b61 b63
  have b65 := tm (tc x y (48*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 48*(k:Int)*(w.top:Int))) b5
  have b66 := tm b65 b10
  have b67 := ta b64 b66
  have b68 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b69 := tm b68 b38
  have b70 := ta b67 b69
  have b71 := tm b12 b70
  have b72 := ts b60 b71
  have b73 := tm b45 b72
  have b74 := tm b1 b43
  have b75 := tm b19 b58
  have b76 := ta b74 b75
  have b77 := tm b3 b70
  have b78 := ts b76 b77
  have b79 := tm b46 b3
  have b80 := tm b48 b12
  have b81 := ta b79 b80
  have b82 := tm b12 b25
  have b83 := ts b81 b82
  have b84 := tm (tc x y (2)) b58
  have b85 := ts b83 b84
  have b86 := tm b78 b85
  have b87 := ts b73 b86
  have b88 := tq b87
  have b89 := tm (tc x y (-1)) b88
  have b90 := tm (tc x y (0)) b87
  have b91 := tm b46 b18
  have b92 := tm b48 b1
  have b93 := ta b91 b92
  have b94 := tm b12 b46
  have b95 := ts b93 b94
  have b96 := tm (tc x y (2)) b70
  have b97 := ta b95 b96
  have b98 := tm b78 b97
  have b99 := tm b1 b18
  have b100 := tm b19 b1
  have b101 := ta b99 b100
  have b102 := tm b3 b46
  have b103 := ts b101 b102
  have b104 := ta b103 b84
  have b105 := tm b104 b72
  have b106 := ts b98 b105
  have b107 := tm b90 b106
  have b108 := ta b89 b107
  have b109 := tq b106
  have b110 := tm (tc x y (0)) b109
  have b111 := ta b108 b110
  have b112 := tm (tc x y (-2*(k:Int))) b5
  have b113 := ta b112 b1
  have b114 := ta b113 b11
  have b115 := tm b114 b87
  have b116 := tm b15 b106
  have b117 := ta b115 b116
  have b118 := tm (tc x y (-(k:Int)^2)) b28
  have b119 := tm (tc x y (4*(k:Int)^2)) b30
  have b120 := tm b119 (ty x y)
  have b121 := ta b118 b120
  have b122 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b5
  have b123 := tm b122 b10
  have b124 := ta b121 b123
  have b125 := ta b124 b57
  have b126 := tm (tc x y (-36*(w.center:Int)^2)) b41
  have b127 := ta b125 b126
  have b128 := tm b104 b85
  have b129 := tm b45 b97
  have b130 := ts b128 b129
  have b131 := tm b127 b130
  have b132 := ta b117 b131
  have b133 := tm b132 b130
  have b134 := ta b111 b133
  rw [← root]
  exact b134
#print axioms projectT40100

end Gate66
