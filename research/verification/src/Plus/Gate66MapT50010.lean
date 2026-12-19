import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT500100 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (0),
    ((((2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    ((((((3*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((12*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT500101 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (0),
    (((4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y)),
    ((((2*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT500102 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((12*(k:Int)^2)*((x^2)*x))*y))+(((12*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT50010 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (0)) (pc (0))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := sqP p2
  let p4 := prodP (pc (3*(k:Int)^2)) p3
  let p5 := prodP p2 px
  let p6 := prodP (pc (-4*(k:Int)^2)) p5
  let p7 := prodP p6 py
  let p8 := plus p4 p7
  let p9 := prodP (pc (12*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p10 := sqP py
  let p11 := prodP p9 p10
  let p12 := plus p8 p11
  let p13 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p14 := prodP p10 py
  let p15 := prodP p13 p14
  let p16 := plus p12 p15
  let p17 := sqP p10
  let p18 := prodP (pc (-36*(w.center:Int)^2)) p17
  let p19 := plus p16 p18
  let p20 := prodP (pc (4*(k:Int)^2)) p3
  let p21 := prodP (pc (-8*(k:Int)^2)) p5
  let p22 := prodP p21 py
  let p23 := plus p20 p22
  let p24 := prodP (pc (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p25 := prodP p24 p10
  let p26 := plus p23 p25
  let p27 := plus p19 p26
  let p28 := prodP p1 p27
  let p29 := prodP (pc (2*(k:Int))) p2
  let p30 := prodP (pc (-12*(w.center:Int))) p10
  let p31 := plus p29 p30
  let p32 := prodP (pc (-4*(k:Int))) px
  let p33 := prodP p32 py
  let p34 := plus p29 p33
  let p35 := plus p34 p30
  let p36 := plus p31 p35
  let p37 := sqP p36
  let p38 := minus p28 p37
  let p39 := prodP (pc (8*(k:Int))) px
  let p40 := prodP p39 py
  let p41 := plus p29 p40
  let p42 := plus p41 p30
  let p43 := sqP p42
  let p44 := prodP p38 p43
  let p45 := prodP (pc (4*(k:Int))) p2
  let p46 := plus p45 p40
  let p47 := plus p42 p46
  let p48 := prodP p47 p36
  let p49 := plus (pc (0)) (pc (2))
  let p50 := prodP (pc (2)) p49
  let p51 := prodP p50 p27
  let p52 := minus p48 p51
  let p53 := prodP (pc (2)) p52
  let p54 := prodP p53 p42
  let p55 := prodP p54 p40
  let p56 := plus p44 p55
  let p57 := plus (pc (-1)) (pc (0))
  let p58 := prodP (pc (4)) p57
  let p59 := prodP p58 p27
  let p60 := sqP p47
  let p61 := minus p59 p60
  let p62 := sqP p40
  let p63 := prodP p61 p62
  let p64 := plus p56 p63
  let p65 := prodP p49 p36
  let p66 := prodP (pc (2)) p0
  let p67 := prodP p66 p47
  let p68 := minus p65 p67
  let p69 := prodP (pc (2)) p68
  let p70 := prodP p69 p42
  let p71 := prodP (pc (-(k:Int)^2)) p3
  let p72 := prodP (pc (12*(k:Int)^2)) p5
  let p73 := prodP p72 py
  let p74 := plus p71 p73
  let p75 := prodP (pc (12*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) p2
  let p76 := prodP p75 p10
  let p77 := plus p74 p76
  let p78 := plus p77 p15
  let p79 := plus p78 p18
  let p80 := prodP p70 p79
  let p81 := plus p64 p80
  let p82 := prodP p49 p47
  let p83 := prodP (pc (2)) p57
  let p84 := prodP p83 p36
  let p85 := minus p82 p84
  let p86 := prodP (pc (2)) p85
  let p87 := prodP p86 p40
  let p88 := prodP p87 p79
  let p89 := plus p81 p88
  let p90 := prodP p58 p0
  let p91 := sqP p49
  let p92 := minus p90 p91
  let p93 := sqP p79
  let p94 := prodP p92 p93
  let p95 := plus p89 p94
  let p96 := prodP (pc (4)) (pc (0))
  let p97 := prodP p96 p19
  let p98 := sqP p31
  let p99 := minus p97 p98
  let p100 := prodP p99 p43
  let p101 := prodP p42 p31
  let p102 := prodP (pc (2)) (pc (0))
  let p103 := prodP p102 p19
  let p104 := minus p101 p103
  let p105 := prodP (pc (2)) p104
  let p106 := prodP p105 p42
  let p107 := prodP p106 p40
  let p108 := plus p100 p107
  let p109 := prodP (pc (4)) (pc (-1))
  let p110 := prodP p109 p19
  let p111 := minus p110 p43
  let p112 := prodP p111 p62
  let p113 := plus p108 p112
  let p114 := prodP (pc (0)) p31
  let p115 := prodP p102 p42
  let p116 := minus p114 p115
  let p117 := prodP (pc (2)) p116
  let p118 := prodP p117 p42
  let p119 := prodP p118 p79
  let p120 := plus p113 p119
  let p121 := prodP (pc (0)) p42
  let p122 := prodP (pc (2)) (pc (-1))
  let p123 := prodP p122 p31
  let p124 := minus p121 p123
  let p125 := prodP (pc (2)) p124
  let p126 := prodP p125 p40
  let p127 := prodP p126 p79
  let p128 := plus p120 p127
  let p129 := prodP p109 (pc (0))
  let p130 := sqP (pc (0))
  let p131 := minus p129 p130
  let p132 := prodP p131 p93
  let p133 := plus p128 p132
  let p134 := minus p95 p133
  let p135 := prodP p96 p26
  let p136 := sqP p35
  let p137 := minus p135 p136
  let p138 := prodP p137 p43
  let p139 := prodP p46 p35
  let p140 := prodP (pc (2)) (pc (2))
  let p141 := prodP p140 p26
  let p142 := minus p139 p141
  let p143 := prodP (pc (2)) p142
  let p144 := prodP p143 p42
  let p145 := prodP p144 p40
  let p146 := plus p138 p145
  let p147 := sqP p46
  let p148 := minus p135 p147
  let p149 := prodP p148 p62
  let p150 := plus p146 p149
  let p151 := prodP (pc (2)) p35
  let p152 := prodP p102 p46
  let p153 := minus p151 p152
  let p154 := prodP (pc (2)) p153
  let p155 := prodP p154 p42
  let p156 := prodP p155 p79
  let p157 := plus p150 p156
  let p158 := prodP (pc (2)) p46
  let p159 := prodP p102 p35
  let p160 := minus p158 p159
  let p161 := prodP (pc (2)) p160
  let p162 := prodP p161 p40
  let p163 := prodP p162 p79
  let p164 := plus p157 p163
  let p165 := prodP p96 (pc (0))
  let p166 := sqP (pc (2))
  let p167 := minus p165 p166
  let p168 := prodP p167 p93
  let p169 := plus p164 p168
  let p170 := minus p134 p169
  let p171 := sqP p170
  let p172 := prodP (pc (4)) p133
  let p173 := prodP p172 p169
  let p174 := minus p171 p173
  p174

theorem projectT50010 (k : Nat) (w : Five) :
    Projected k w T5 ⟨false,false,true,false⟩ 16 (packetT50010 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT500100 k w x y).at3 X Y 1=0 := by
    simp [eT500100,Conic.at3] <;> grind
  have h1 : (eT500101 k w x y).at3 X Y 1=0 := by
    simp [eT500101,Conic.at3] <;> grind
  have h2 : (eT500102 k w x y).at3 X Y 1=0 := by
    simp [eT500102,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (0)) (tc x y (0))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tq b2
  have b4 := tm (tc x y (3*(k:Int)^2)) b3
  have b5 := tm b2 (tx x y)
  have b6 := tm (tc x y (-4*(k:Int)^2)) b5
  have b7 := tm b6 (ty x y)
  have b8 := ta b4 b7
  have b9 := tm (tc x y (12*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b10 := tq (ty x y)
  have b11 := tm b9 b10
  have b12 := ta b8 b11
  have b13 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b14 := tm b10 (ty x y)
  have b15 := tm b13 b14
  have b16 := ta b12 b15
  have b17 := tq b10
  have b18 := tm (tc x y (-36*(w.center:Int)^2)) b17
  have b19 := ta b16 b18
  have b20 := tm (tc x y (4*(k:Int)^2)) b3
  have b21 := tm (tc x y (-8*(k:Int)^2)) b5
  have b22 := tm b21 (ty x y)
  have b23 := ta b20 b22
  have b24 := tm (tc x y (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b25 := tm b24 b10
  have b26 := ta b23 b25
  have b27 := ta b19 b26
  have b28 := tm b1 b27
  have b29 := tm (tc x y (2*(k:Int))) b2
  have b30 := tm (tc x y (-12*(w.center:Int))) b10
  have b31 := ta b29 b30
  have b32 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b33 := tm b32 (ty x y)
  have b34 := ta b29 b33
  have b35 := ta b34 b30
  have b36 := ta b31 b35
  have b37 := tq b36
  have b38 := ts b28 b37
  have b39 := tm (tc x y (8*(k:Int))) (tx x y)
  have b40 := tm b39 (ty x y)
  have b41 := ta b29 b40
  have b42 := ta b41 b30
  have b43 := tq b42
  have b44 := tm b38 b43
  have b45 := tm (tc x y (4*(k:Int))) b2
  have b46 := ta b45 b40
  have b47 := ta b42 b46
  have b48 := tm b47 b36
  have b49 := ta (tc x y (0)) (tc x y (2))
  have b50 := tm (tc x y (2)) b49
  have b51 := tm b50 b27
  have b52 := ts b48 b51
  have b53 := tm (tc x y (2)) b52
  have b54 := tm b53 b42
  have b55 := tm b54 b40
  have b56 := ta b44 b55
  have b57 := ta (tc x y (-1)) (tc x y (0))
  have b58 := tm (tc x y (4)) b57
  have b59 := tm b58 b27
  have b60 := tq b47
  have b61 := ts b59 b60
  have b62 := tq b40
  have b63 := tm b61 b62
  have b64 := ta b56 b63
  have b65 := tm b49 b36
  have b66 := tm (tc x y (2)) b0
  have b67 := tm b66 b47
  have b68 := ts b65 b67
  have b69 := tm (tc x y (2)) b68
  have b70 := tm b69 b42
  have b71 := tm (tc x y (-(k:Int)^2)) b3
  have b72 := tm (tc x y (12*(k:Int)^2)) b5
  have b73 := tm b72 (ty x y)
  have b74 := ta b71 b73
  have b75 := tm (tc x y (12*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) b2
  have b76 := tm b75 b10
  have b77 := ta b74 b76
  have b78 := ta b77 b15
  have b79 := ta b78 b18
  have b80 := tm b70 b79
  have b81 := ta b64 b80
  have b82 := tm b49 b47
  have b83 := tm (tc x y (2)) b57
  have b84 := tm b83 b36
  have b85 := ts b82 b84
  have b86 := tm (tc x y (2)) b85
  have b87 := tm b86 b40
  have b88 := tm b87 b79
  have b89 := ta b81 b88
  have b90 := tm b58 b0
  have b91 := tq b49
  have b92 := ts b90 b91
  have b93 := tq b79
  have b94 := tm b92 b93
  have b95 := ta b89 b94
  have b96 := tm (tc x y (4)) (tc x y (0))
  have b97 := tm b96 b19
  have b98 := tq b31
  have b99 := ts b97 b98
  have b100 := tm b99 b43
  have b101 := tm b42 b31
  have b102 := tm (tc x y (2)) (tc x y (0))
  have b103 := tm b102 b19
  have b104 := ts b101 b103
  have b105 := tm (tc x y (2)) b104
  have b106 := tm b105 b42
  have b107 := tm b106 b40
  have b108 := ta b100 b107
  have b109 := tm (tc x y (4)) (tc x y (-1))
  have b110 := tm b109 b19
  have b111 := ts b110 b43
  have b112 := tm b111 b62
  have b113 := ta b108 b112
  have b114 := tm (tc x y (0)) b31
  have b115 := tm b102 b42
  have b116 := ts b114 b115
  have b117 := tm (tc x y (2)) b116
  have b118 := tm b117 b42
  have b119 := tm b118 b79
  have b120 := ta b113 b119
  have b121 := tm (tc x y (0)) b42
  have b122 := tm (tc x y (2)) (tc x y (-1))
  have b123 := tm b122 b31
  have b124 := ts b121 b123
  have b125 := tm (tc x y (2)) b124
  have b126 := tm b125 b40
  have b127 := tm b126 b79
  have b128 := ta b120 b127
  have b129 := tm b109 (tc x y (0))
  have b130 := tq (tc x y (0))
  have b131 := ts b129 b130
  have b132 := tm b131 b93
  have b133 := ta b128 b132
  have b134 := ts b95 b133
  have b135 := tm b96 b26
  have b136 := tq b35
  have b137 := ts b135 b136
  have b138 := tm b137 b43
  have b139 := tm b46 b35
  have b140 := tm (tc x y (2)) (tc x y (2))
  have b141 := tm b140 b26
  have b142 := ts b139 b141
  have b143 := tm (tc x y (2)) b142
  have b144 := tm b143 b42
  have b145 := tm b144 b40
  have b146 := ta b138 b145
  have b147 := tq b46
  have b148 := ts b135 b147
  have b149 := tm b148 b62
  have b150 := ta b146 b149
  have b151 := tm (tc x y (2)) b35
  have b152 := tm b102 b46
  have b153 := ts b151 b152
  have b154 := tm (tc x y (2)) b153
  have b155 := tm b154 b42
  have b156 := tm b155 b79
  have b157 := ta b150 b156
  have b158 := tm (tc x y (2)) b46
  have b159 := tm b102 b35
  have b160 := ts b158 b159
  have b161 := tm (tc x y (2)) b160
  have b162 := tm b161 b40
  have b163 := tm b162 b79
  have b164 := ta b157 b163
  have b165 := tm b96 (tc x y (0))
  have b166 := tq (tc x y (2))
  have b167 := ts b165 b166
  have b168 := tm b167 b93
  have b169 := ta b164 b168
  have b170 := ts b134 b169
  have b171 := tq b170
  have b172 := tm (tc x y (4)) b133
  have b173 := tm b172 b169
  have b174 := ts b171 b173
  rw [← root]
  exact b174
#print axioms projectT50010

end Gate66
