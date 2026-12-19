import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT210110 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    (((-4*(k:Int))*x)*y),
    (((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((8*(k:Int)^2 - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eT210111 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (-2),
    (-2),
    (((-4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    (((-6*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((((-4*(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT210112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((4*(k:Int))*(x^2)),
    (((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩

def packetT21011 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (1)) (pc (-2))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := sqP p2
  let p4 := prodP (pc (4*(k:Int)^2)) p3
  let p5 := prodP p2 px
  let p6 := prodP (pc (-16*(k:Int)^2)) p5
  let p7 := prodP p6 py
  let p8 := plus p4 p7
  let p9 := prodP (pc (8*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) p2
  let p10 := sqP py
  let p11 := prodP p9 p10
  let p12 := plus p8 p11
  let p13 := prodP (pc (-4*(k:Int)^2)) p3
  let p14 := prodP (pc (4*(k:Int)^2)) p5
  let p15 := prodP p14 py
  let p16 := plus p13 p15
  let p17 := prodP (pc (-24*(w.center:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p2
  let p18 := prodP p17 p10
  let p19 := plus p16 p18
  let p20 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p21 := prodP p10 py
  let p22 := prodP p20 p21
  let p23 := plus p19 p22
  let p24 := plus p12 p23
  let p25 := prodP p1 p24
  let p26 := prodP (pc (4*(k:Int))) p2
  let p27 := prodP (pc (-8*(k:Int))) px
  let p28 := prodP p27 py
  let p29 := plus p26 p28
  let p30 := prodP (pc (-6*(k:Int))) p2
  let p31 := prodP (pc (-12*(w.center:Int))) p10
  let p32 := plus p30 p31
  let p33 := plus p29 p32
  let p34 := sqP p33
  let p35 := minus p25 p34
  let p36 := sqP p26
  let p37 := prodP p35 p36
  let p38 := prodP (pc (-4*(k:Int))) px
  let p39 := prodP p38 py
  let p40 := prodP (pc (-4*(k:Int))) p2
  let p41 := plus p40 p39
  let p42 := plus p39 p41
  let p43 := prodP p42 p33
  let p44 := plus (pc (0)) (pc (-2))
  let p45 := prodP (pc (2)) p44
  let p46 := prodP p45 p24
  let p47 := minus p43 p46
  let p48 := prodP (pc (2)) p47
  let p49 := prodP p48 p26
  let p50 := prodP p49 p29
  let p51 := plus p37 p50
  let p52 := plus (pc (-1)) (pc (0))
  let p53 := prodP (pc (4)) p52
  let p54 := prodP p53 p24
  let p55 := sqP p42
  let p56 := minus p54 p55
  let p57 := sqP p29
  let p58 := prodP p56 p57
  let p59 := plus p51 p58
  let p60 := prodP p44 p33
  let p61 := prodP (pc (2)) p0
  let p62 := prodP p61 p42
  let p63 := minus p60 p62
  let p64 := prodP (pc (2)) p63
  let p65 := prodP p64 p26
  let p66 := prodP (pc (-8*(k:Int)^2)) p5
  let p67 := prodP p66 py
  let p68 := plus p4 p67
  let p69 := prodP (pc (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p70 := prodP p69 p10
  let p71 := plus p68 p70
  let p72 := prodP p65 p71
  let p73 := plus p59 p72
  let p74 := prodP p44 p42
  let p75 := prodP (pc (2)) p52
  let p76 := prodP p75 p33
  let p77 := minus p74 p76
  let p78 := prodP (pc (2)) p77
  let p79 := prodP p78 p29
  let p80 := prodP p79 p71
  let p81 := plus p73 p80
  let p82 := prodP p53 p0
  let p83 := sqP p44
  let p84 := minus p82 p83
  let p85 := sqP p71
  let p86 := prodP p84 p85
  let p87 := plus p81 p86
  let p88 := prodP (pc (4)) (pc (1))
  let p89 := prodP p88 p12
  let p90 := minus p89 p57
  let p91 := prodP p90 p36
  let p92 := prodP p39 p29
  let p93 := prodP (pc (2)) (pc (0))
  let p94 := prodP p93 p12
  let p95 := minus p92 p94
  let p96 := prodP (pc (2)) p95
  let p97 := prodP p96 p26
  let p98 := prodP p97 p29
  let p99 := plus p91 p98
  let p100 := prodP (pc (4)) (pc (-1))
  let p101 := prodP p100 p12
  let p102 := sqP p39
  let p103 := minus p101 p102
  let p104 := prodP p103 p57
  let p105 := plus p99 p104
  let p106 := prodP (pc (0)) p29
  let p107 := prodP (pc (2)) (pc (1))
  let p108 := prodP p107 p39
  let p109 := minus p106 p108
  let p110 := prodP (pc (2)) p109
  let p111 := prodP p110 p26
  let p112 := prodP p111 p71
  let p113 := plus p105 p112
  let p114 := prodP (pc (0)) p39
  let p115 := prodP (pc (2)) (pc (-1))
  let p116 := prodP p115 p29
  let p117 := minus p114 p116
  let p118 := prodP (pc (2)) p117
  let p119 := prodP p118 p29
  let p120 := prodP p119 p71
  let p121 := plus p113 p120
  let p122 := prodP p100 (pc (1))
  let p123 := sqP (pc (0))
  let p124 := minus p122 p123
  let p125 := prodP p124 p85
  let p126 := plus p121 p125
  let p127 := minus p87 p126
  let p128 := prodP (pc (4)) (pc (-2))
  let p129 := prodP p128 p23
  let p130 := sqP p32
  let p131 := minus p129 p130
  let p132 := prodP p131 p36
  let p133 := prodP p41 p32
  let p134 := prodP (pc (2)) (pc (-2))
  let p135 := prodP p134 p23
  let p136 := minus p133 p135
  let p137 := prodP (pc (2)) p136
  let p138 := prodP p137 p26
  let p139 := prodP p138 p29
  let p140 := plus p132 p139
  let p141 := prodP (pc (4)) (pc (0))
  let p142 := prodP p141 p23
  let p143 := sqP p41
  let p144 := minus p142 p143
  let p145 := prodP p144 p57
  let p146 := plus p140 p145
  let p147 := prodP (pc (-2)) p32
  let p148 := prodP p134 p41
  let p149 := minus p147 p148
  let p150 := prodP (pc (2)) p149
  let p151 := prodP p150 p26
  let p152 := prodP p151 p71
  let p153 := plus p146 p152
  let p154 := prodP (pc (-2)) p41
  let p155 := prodP p93 p32
  let p156 := minus p154 p155
  let p157 := prodP (pc (2)) p156
  let p158 := prodP p157 p29
  let p159 := prodP p158 p71
  let p160 := plus p153 p159
  let p161 := prodP p141 (pc (-2))
  let p162 := sqP (pc (-2))
  let p163 := minus p161 p162
  let p164 := prodP p163 p85
  let p165 := plus p160 p164
  let p166 := minus p127 p165
  let p167 := sqP p166
  let p168 := prodP (pc (4)) p126
  let p169 := prodP p168 p165
  let p170 := minus p167 p169
  p170

theorem projectT21011 (k : Nat) (w : Five) :
    Projected k w T2 ⟨true,false,true,true⟩ 16 (packetT21011 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT210110 k w x y).at3 X Y 1=0 := by
    simp [eT210110,Conic.at3] <;> grind
  have h1 : (eT210111 k w x y).at3 X Y 1=0 := by
    simp [eT210111,Conic.at3] <;> grind
  have h2 : (eT210112 k w x y).at3 X Y 1=0 := by
    simp [eT210112,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (1)) (tc x y (-2))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tq b2
  have b4 := tm (tc x y (4*(k:Int)^2)) b3
  have b5 := tm b2 (tx x y)
  have b6 := tm (tc x y (-16*(k:Int)^2)) b5
  have b7 := tm b6 (ty x y)
  have b8 := ta b4 b7
  have b9 := tm (tc x y (8*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) b2
  have b10 := tq (ty x y)
  have b11 := tm b9 b10
  have b12 := ta b8 b11
  have b13 := tm (tc x y (-4*(k:Int)^2)) b3
  have b14 := tm (tc x y (4*(k:Int)^2)) b5
  have b15 := tm b14 (ty x y)
  have b16 := ta b13 b15
  have b17 := tm (tc x y (-24*(w.center:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b2
  have b18 := tm b17 b10
  have b19 := ta b16 b18
  have b20 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b21 := tm b10 (ty x y)
  have b22 := tm b20 b21
  have b23 := ta b19 b22
  have b24 := ta b12 b23
  have b25 := tm b1 b24
  have b26 := tm (tc x y (4*(k:Int))) b2
  have b27 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b28 := tm b27 (ty x y)
  have b29 := ta b26 b28
  have b30 := tm (tc x y (-6*(k:Int))) b2
  have b31 := tm (tc x y (-12*(w.center:Int))) b10
  have b32 := ta b30 b31
  have b33 := ta b29 b32
  have b34 := tq b33
  have b35 := ts b25 b34
  have b36 := tq b26
  have b37 := tm b35 b36
  have b38 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b39 := tm b38 (ty x y)
  have b40 := tm (tc x y (-4*(k:Int))) b2
  have b41 := ta b40 b39
  have b42 := ta b39 b41
  have b43 := tm b42 b33
  have b44 := ta (tc x y (0)) (tc x y (-2))
  have b45 := tm (tc x y (2)) b44
  have b46 := tm b45 b24
  have b47 := ts b43 b46
  have b48 := tm (tc x y (2)) b47
  have b49 := tm b48 b26
  have b50 := tm b49 b29
  have b51 := ta b37 b50
  have b52 := ta (tc x y (-1)) (tc x y (0))
  have b53 := tm (tc x y (4)) b52
  have b54 := tm b53 b24
  have b55 := tq b42
  have b56 := ts b54 b55
  have b57 := tq b29
  have b58 := tm b56 b57
  have b59 := ta b51 b58
  have b60 := tm b44 b33
  have b61 := tm (tc x y (2)) b0
  have b62 := tm b61 b42
  have b63 := ts b60 b62
  have b64 := tm (tc x y (2)) b63
  have b65 := tm b64 b26
  have b66 := tm (tc x y (-8*(k:Int)^2)) b5
  have b67 := tm b66 (ty x y)
  have b68 := ta b4 b67
  have b69 := tm (tc x y (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b70 := tm b69 b10
  have b71 := ta b68 b70
  have b72 := tm b65 b71
  have b73 := ta b59 b72
  have b74 := tm b44 b42
  have b75 := tm (tc x y (2)) b52
  have b76 := tm b75 b33
  have b77 := ts b74 b76
  have b78 := tm (tc x y (2)) b77
  have b79 := tm b78 b29
  have b80 := tm b79 b71
  have b81 := ta b73 b80
  have b82 := tm b53 b0
  have b83 := tq b44
  have b84 := ts b82 b83
  have b85 := tq b71
  have b86 := tm b84 b85
  have b87 := ta b81 b86
  have b88 := tm (tc x y (4)) (tc x y (1))
  have b89 := tm b88 b12
  have b90 := ts b89 b57
  have b91 := tm b90 b36
  have b92 := tm b39 b29
  have b93 := tm (tc x y (2)) (tc x y (0))
  have b94 := tm b93 b12
  have b95 := ts b92 b94
  have b96 := tm (tc x y (2)) b95
  have b97 := tm b96 b26
  have b98 := tm b97 b29
  have b99 := ta b91 b98
  have b100 := tm (tc x y (4)) (tc x y (-1))
  have b101 := tm b100 b12
  have b102 := tq b39
  have b103 := ts b101 b102
  have b104 := tm b103 b57
  have b105 := ta b99 b104
  have b106 := tm (tc x y (0)) b29
  have b107 := tm (tc x y (2)) (tc x y (1))
  have b108 := tm b107 b39
  have b109 := ts b106 b108
  have b110 := tm (tc x y (2)) b109
  have b111 := tm b110 b26
  have b112 := tm b111 b71
  have b113 := ta b105 b112
  have b114 := tm (tc x y (0)) b39
  have b115 := tm (tc x y (2)) (tc x y (-1))
  have b116 := tm b115 b29
  have b117 := ts b114 b116
  have b118 := tm (tc x y (2)) b117
  have b119 := tm b118 b29
  have b120 := tm b119 b71
  have b121 := ta b113 b120
  have b122 := tm b100 (tc x y (1))
  have b123 := tq (tc x y (0))
  have b124 := ts b122 b123
  have b125 := tm b124 b85
  have b126 := ta b121 b125
  have b127 := ts b87 b126
  have b128 := tm (tc x y (4)) (tc x y (-2))
  have b129 := tm b128 b23
  have b130 := tq b32
  have b131 := ts b129 b130
  have b132 := tm b131 b36
  have b133 := tm b41 b32
  have b134 := tm (tc x y (2)) (tc x y (-2))
  have b135 := tm b134 b23
  have b136 := ts b133 b135
  have b137 := tm (tc x y (2)) b136
  have b138 := tm b137 b26
  have b139 := tm b138 b29
  have b140 := ta b132 b139
  have b141 := tm (tc x y (4)) (tc x y (0))
  have b142 := tm b141 b23
  have b143 := tq b41
  have b144 := ts b142 b143
  have b145 := tm b144 b57
  have b146 := ta b140 b145
  have b147 := tm (tc x y (-2)) b32
  have b148 := tm b134 b41
  have b149 := ts b147 b148
  have b150 := tm (tc x y (2)) b149
  have b151 := tm b150 b26
  have b152 := tm b151 b71
  have b153 := ta b146 b152
  have b154 := tm (tc x y (-2)) b41
  have b155 := tm b93 b32
  have b156 := ts b154 b155
  have b157 := tm (tc x y (2)) b156
  have b158 := tm b157 b29
  have b159 := tm b158 b71
  have b160 := ta b153 b159
  have b161 := tm b141 (tc x y (-2))
  have b162 := tq (tc x y (-2))
  have b163 := ts b161 b162
  have b164 := tm b163 b85
  have b165 := ta b160 b164
  have b166 := ts b127 b165
  have b167 := tq b166
  have b168 := tm (tc x y (4)) b126
  have b169 := tm b168 b165
  have b170 := ts b167 b169
  rw [← root]
  exact b170
#print axioms projectT21011

end Gate66
