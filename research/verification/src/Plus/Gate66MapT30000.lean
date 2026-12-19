import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT300000 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (0),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT300001 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (-2),
    (0),
    ((4*(k:Int))*(x^2)),
    ((((2*(k:Int))*(x^2))+(((-12*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT300002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    ((((((3*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT30000 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (0)) (pc (0))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := sqP p2
  let p4 := prodP (pc (-(k:Int)^2)) p3
  let p5 := prodP p2 px
  let p6 := prodP (pc (4*(k:Int)^2)) p5
  let p7 := prodP p6 py
  let p8 := plus p4 p7
  let p9 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p2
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
  let p24 := prodP (pc (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p25 := prodP p24 p10
  let p26 := plus p23 p25
  let p27 := plus p19 p26
  let p28 := prodP p1 p27
  let p29 := prodP (pc (8*(k:Int))) px
  let p30 := prodP p29 py
  let p31 := prodP (pc (2*(k:Int))) p2
  let p32 := prodP (pc (-12*(k:Int))) px
  let p33 := prodP p32 py
  let p34 := plus p31 p33
  let p35 := prodP (pc (-12*(w.center:Int))) p10
  let p36 := plus p34 p35
  let p37 := plus p30 p36
  let p38 := sqP p37
  let p39 := minus p28 p38
  let p40 := plus p31 p35
  let p41 := sqP p40
  let p42 := prodP p39 p41
  let p43 := prodP (pc (-2*(k:Int))) p2
  let p44 := prodP (pc (4*(k:Int))) px
  let p45 := prodP p44 py
  let p46 := plus p43 p45
  let p47 := plus p46 p35
  let p48 := prodP (pc (4*(k:Int))) p2
  let p49 := plus p47 p48
  let p50 := prodP p49 p37
  let p51 := plus (pc (0)) (pc (-2))
  let p52 := prodP (pc (2)) p51
  let p53 := prodP p52 p27
  let p54 := minus p50 p53
  let p55 := prodP (pc (2)) p54
  let p56 := prodP p55 p40
  let p57 := prodP p56 p40
  let p58 := plus p42 p57
  let p59 := plus (pc (-1)) (pc (0))
  let p60 := prodP (pc (4)) p59
  let p61 := prodP p60 p27
  let p62 := sqP p49
  let p63 := minus p61 p62
  let p64 := prodP p63 p41
  let p65 := plus p58 p64
  let p66 := prodP p51 p37
  let p67 := prodP (pc (2)) p0
  let p68 := prodP p67 p49
  let p69 := minus p66 p68
  let p70 := prodP (pc (2)) p69
  let p71 := prodP p70 p40
  let p72 := prodP (pc (3*(k:Int)^2)) p3
  let p73 := prodP (pc (-4*(k:Int)^2)) p5
  let p74 := prodP p73 py
  let p75 := plus p72 p74
  let p76 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))) p2
  let p77 := prodP p76 p10
  let p78 := plus p75 p77
  let p79 := plus p78 p15
  let p80 := plus p79 p18
  let p81 := prodP p71 p80
  let p82 := plus p65 p81
  let p83 := prodP p51 p49
  let p84 := prodP (pc (2)) p59
  let p85 := prodP p84 p37
  let p86 := minus p83 p85
  let p87 := prodP (pc (2)) p86
  let p88 := prodP p87 p40
  let p89 := prodP p88 p80
  let p90 := plus p82 p89
  let p91 := prodP p60 p0
  let p92 := sqP p51
  let p93 := minus p91 p92
  let p94 := sqP p80
  let p95 := prodP p93 p94
  let p96 := plus p90 p95
  let p97 := prodP (pc (4)) (pc (0))
  let p98 := prodP p97 p19
  let p99 := sqP p30
  let p100 := minus p98 p99
  let p101 := prodP p100 p41
  let p102 := prodP p47 p30
  let p103 := prodP (pc (2)) (pc (0))
  let p104 := prodP p103 p19
  let p105 := minus p102 p104
  let p106 := prodP (pc (2)) p105
  let p107 := prodP p106 p40
  let p108 := prodP p107 p40
  let p109 := plus p101 p108
  let p110 := prodP (pc (4)) (pc (-1))
  let p111 := prodP p110 p19
  let p112 := sqP p47
  let p113 := minus p111 p112
  let p114 := prodP p113 p41
  let p115 := plus p109 p114
  let p116 := prodP (pc (0)) p30
  let p117 := prodP p103 p47
  let p118 := minus p116 p117
  let p119 := prodP (pc (2)) p118
  let p120 := prodP p119 p40
  let p121 := prodP p120 p80
  let p122 := plus p115 p121
  let p123 := prodP (pc (0)) p47
  let p124 := prodP (pc (2)) (pc (-1))
  let p125 := prodP p124 p30
  let p126 := minus p123 p125
  let p127 := prodP (pc (2)) p126
  let p128 := prodP p127 p40
  let p129 := prodP p128 p80
  let p130 := plus p122 p129
  let p131 := prodP p110 (pc (0))
  let p132 := sqP (pc (0))
  let p133 := minus p131 p132
  let p134 := prodP p133 p94
  let p135 := plus p130 p134
  let p136 := minus p96 p135
  let p137 := prodP p97 p26
  let p138 := sqP p36
  let p139 := minus p137 p138
  let p140 := prodP p139 p41
  let p141 := prodP p48 p36
  let p142 := prodP (pc (2)) (pc (-2))
  let p143 := prodP p142 p26
  let p144 := minus p141 p143
  let p145 := prodP (pc (2)) p144
  let p146 := prodP p145 p40
  let p147 := prodP p146 p40
  let p148 := plus p140 p147
  let p149 := sqP p48
  let p150 := minus p137 p149
  let p151 := prodP p150 p41
  let p152 := plus p148 p151
  let p153 := prodP (pc (-2)) p36
  let p154 := prodP p103 p48
  let p155 := minus p153 p154
  let p156 := prodP (pc (2)) p155
  let p157 := prodP p156 p40
  let p158 := prodP p157 p80
  let p159 := plus p152 p158
  let p160 := prodP (pc (-2)) p48
  let p161 := prodP p103 p36
  let p162 := minus p160 p161
  let p163 := prodP (pc (2)) p162
  let p164 := prodP p163 p40
  let p165 := prodP p164 p80
  let p166 := plus p159 p165
  let p167 := prodP p97 (pc (0))
  let p168 := sqP (pc (-2))
  let p169 := minus p167 p168
  let p170 := prodP p169 p94
  let p171 := plus p166 p170
  let p172 := minus p136 p171
  let p173 := sqP p172
  let p174 := prodP (pc (4)) p135
  let p175 := prodP p174 p171
  let p176 := minus p173 p175
  p176

theorem projectT30000 (k : Nat) (w : Five) :
    Projected k w T3 ⟨false,false,false,false⟩ 16 (packetT30000 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT300000 k w x y).at3 X Y 1=0 := by
    simp [eT300000,Conic.at3] <;> grind
  have h1 : (eT300001 k w x y).at3 X Y 1=0 := by
    simp [eT300001,Conic.at3] <;> grind
  have h2 : (eT300002 k w x y).at3 X Y 1=0 := by
    simp [eT300002,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (0)) (tc x y (0))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tq b2
  have b4 := tm (tc x y (-(k:Int)^2)) b3
  have b5 := tm b2 (tx x y)
  have b6 := tm (tc x y (4*(k:Int)^2)) b5
  have b7 := tm b6 (ty x y)
  have b8 := ta b4 b7
  have b9 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b2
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
  have b24 := tm (tc x y (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b25 := tm b24 b10
  have b26 := ta b23 b25
  have b27 := ta b19 b26
  have b28 := tm b1 b27
  have b29 := tm (tc x y (8*(k:Int))) (tx x y)
  have b30 := tm b29 (ty x y)
  have b31 := tm (tc x y (2*(k:Int))) b2
  have b32 := tm (tc x y (-12*(k:Int))) (tx x y)
  have b33 := tm b32 (ty x y)
  have b34 := ta b31 b33
  have b35 := tm (tc x y (-12*(w.center:Int))) b10
  have b36 := ta b34 b35
  have b37 := ta b30 b36
  have b38 := tq b37
  have b39 := ts b28 b38
  have b40 := ta b31 b35
  have b41 := tq b40
  have b42 := tm b39 b41
  have b43 := tm (tc x y (-2*(k:Int))) b2
  have b44 := tm (tc x y (4*(k:Int))) (tx x y)
  have b45 := tm b44 (ty x y)
  have b46 := ta b43 b45
  have b47 := ta b46 b35
  have b48 := tm (tc x y (4*(k:Int))) b2
  have b49 := ta b47 b48
  have b50 := tm b49 b37
  have b51 := ta (tc x y (0)) (tc x y (-2))
  have b52 := tm (tc x y (2)) b51
  have b53 := tm b52 b27
  have b54 := ts b50 b53
  have b55 := tm (tc x y (2)) b54
  have b56 := tm b55 b40
  have b57 := tm b56 b40
  have b58 := ta b42 b57
  have b59 := ta (tc x y (-1)) (tc x y (0))
  have b60 := tm (tc x y (4)) b59
  have b61 := tm b60 b27
  have b62 := tq b49
  have b63 := ts b61 b62
  have b64 := tm b63 b41
  have b65 := ta b58 b64
  have b66 := tm b51 b37
  have b67 := tm (tc x y (2)) b0
  have b68 := tm b67 b49
  have b69 := ts b66 b68
  have b70 := tm (tc x y (2)) b69
  have b71 := tm b70 b40
  have b72 := tm (tc x y (3*(k:Int)^2)) b3
  have b73 := tm (tc x y (-4*(k:Int)^2)) b5
  have b74 := tm b73 (ty x y)
  have b75 := ta b72 b74
  have b76 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))) b2
  have b77 := tm b76 b10
  have b78 := ta b75 b77
  have b79 := ta b78 b15
  have b80 := ta b79 b18
  have b81 := tm b71 b80
  have b82 := ta b65 b81
  have b83 := tm b51 b49
  have b84 := tm (tc x y (2)) b59
  have b85 := tm b84 b37
  have b86 := ts b83 b85
  have b87 := tm (tc x y (2)) b86
  have b88 := tm b87 b40
  have b89 := tm b88 b80
  have b90 := ta b82 b89
  have b91 := tm b60 b0
  have b92 := tq b51
  have b93 := ts b91 b92
  have b94 := tq b80
  have b95 := tm b93 b94
  have b96 := ta b90 b95
  have b97 := tm (tc x y (4)) (tc x y (0))
  have b98 := tm b97 b19
  have b99 := tq b30
  have b100 := ts b98 b99
  have b101 := tm b100 b41
  have b102 := tm b47 b30
  have b103 := tm (tc x y (2)) (tc x y (0))
  have b104 := tm b103 b19
  have b105 := ts b102 b104
  have b106 := tm (tc x y (2)) b105
  have b107 := tm b106 b40
  have b108 := tm b107 b40
  have b109 := ta b101 b108
  have b110 := tm (tc x y (4)) (tc x y (-1))
  have b111 := tm b110 b19
  have b112 := tq b47
  have b113 := ts b111 b112
  have b114 := tm b113 b41
  have b115 := ta b109 b114
  have b116 := tm (tc x y (0)) b30
  have b117 := tm b103 b47
  have b118 := ts b116 b117
  have b119 := tm (tc x y (2)) b118
  have b120 := tm b119 b40
  have b121 := tm b120 b80
  have b122 := ta b115 b121
  have b123 := tm (tc x y (0)) b47
  have b124 := tm (tc x y (2)) (tc x y (-1))
  have b125 := tm b124 b30
  have b126 := ts b123 b125
  have b127 := tm (tc x y (2)) b126
  have b128 := tm b127 b40
  have b129 := tm b128 b80
  have b130 := ta b122 b129
  have b131 := tm b110 (tc x y (0))
  have b132 := tq (tc x y (0))
  have b133 := ts b131 b132
  have b134 := tm b133 b94
  have b135 := ta b130 b134
  have b136 := ts b96 b135
  have b137 := tm b97 b26
  have b138 := tq b36
  have b139 := ts b137 b138
  have b140 := tm b139 b41
  have b141 := tm b48 b36
  have b142 := tm (tc x y (2)) (tc x y (-2))
  have b143 := tm b142 b26
  have b144 := ts b141 b143
  have b145 := tm (tc x y (2)) b144
  have b146 := tm b145 b40
  have b147 := tm b146 b40
  have b148 := ta b140 b147
  have b149 := tq b48
  have b150 := ts b137 b149
  have b151 := tm b150 b41
  have b152 := ta b148 b151
  have b153 := tm (tc x y (-2)) b36
  have b154 := tm b103 b48
  have b155 := ts b153 b154
  have b156 := tm (tc x y (2)) b155
  have b157 := tm b156 b40
  have b158 := tm b157 b80
  have b159 := ta b152 b158
  have b160 := tm (tc x y (-2)) b48
  have b161 := tm b103 b36
  have b162 := ts b160 b161
  have b163 := tm (tc x y (2)) b162
  have b164 := tm b163 b40
  have b165 := tm b164 b80
  have b166 := ta b159 b165
  have b167 := tm b97 (tc x y (0))
  have b168 := tq (tc x y (-2))
  have b169 := ts b167 b168
  have b170 := tm b169 b94
  have b171 := ta b166 b170
  have b172 := ts b136 b171
  have b173 := tq b172
  have b174 := tm (tc x y (4)) b135
  have b175 := tm b174 b171
  have b176 := ts b173 b175
  rw [← root]
  exact b176
#print axioms projectT30000

end Gate66
