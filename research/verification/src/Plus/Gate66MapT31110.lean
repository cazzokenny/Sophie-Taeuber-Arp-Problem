import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT311100 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT311101 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (-2),
    (-1),
    (((4*(k:Int))*x)*y),
    ((((2*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT311102 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((0)*(y^2)),
    (((2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetT31110 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (1)) (pc (-1))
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
  let p21 := prodP (pc (-4*(k:Int)^2)) p5
  let p22 := prodP p21 py
  let p23 := plus p20 p22
  let p24 := prodP (pc (24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p25 := prodP p24 p10
  let p26 := plus p23 p25
  let p27 := plus p26 p15
  let p28 := plus p19 p27
  let p29 := prodP p1 p28
  let p30 := prodP (pc (8*(k:Int))) px
  let p31 := prodP p30 py
  let p32 := prodP (pc (2*(k:Int))) p2
  let p33 := prodP (pc (-4*(k:Int))) px
  let p34 := prodP p33 py
  let p35 := plus p32 p34
  let p36 := prodP (pc (-12*(w.center:Int))) p10
  let p37 := plus p35 p36
  let p38 := plus p31 p37
  let p39 := sqP p38
  let p40 := minus p29 p39
  let p41 := prodP (pc (0)) p10
  let p42 := sqP p41
  let p43 := prodP p40 p42
  let p44 := prodP (pc (-2*(k:Int))) p2
  let p45 := prodP (pc (4*(k:Int))) px
  let p46 := prodP p45 py
  let p47 := plus p44 p46
  let p48 := plus p47 p36
  let p49 := plus p48 p46
  let p50 := prodP p49 p38
  let p51 := plus (pc (0)) (pc (-2))
  let p52 := prodP (pc (2)) p51
  let p53 := prodP p52 p28
  let p54 := minus p50 p53
  let p55 := prodP (pc (2)) p54
  let p56 := prodP p55 p41
  let p57 := plus p32 p36
  let p58 := prodP p56 p57
  let p59 := plus p43 p58
  let p60 := plus (pc (-1)) (pc (0))
  let p61 := prodP (pc (4)) p60
  let p62 := prodP p61 p28
  let p63 := sqP p49
  let p64 := minus p62 p63
  let p65 := sqP p57
  let p66 := prodP p64 p65
  let p67 := plus p59 p66
  let p68 := prodP p51 p38
  let p69 := prodP (pc (2)) p0
  let p70 := prodP p69 p49
  let p71 := minus p68 p70
  let p72 := prodP (pc (2)) p71
  let p73 := prodP p72 p41
  let p74 := prodP (pc (-24*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))) p2
  let p75 := prodP p74 p10
  let p76 := plus p23 p75
  let p77 := plus p76 p15
  let p78 := prodP p73 p77
  let p79 := plus p67 p78
  let p80 := prodP p51 p49
  let p81 := prodP (pc (2)) p60
  let p82 := prodP p81 p38
  let p83 := minus p80 p82
  let p84 := prodP (pc (2)) p83
  let p85 := prodP p84 p57
  let p86 := prodP p85 p77
  let p87 := plus p79 p86
  let p88 := prodP p61 p0
  let p89 := sqP p51
  let p90 := minus p88 p89
  let p91 := sqP p77
  let p92 := prodP p90 p91
  let p93 := plus p87 p92
  let p94 := prodP (pc (4)) (pc (1))
  let p95 := prodP p94 p19
  let p96 := sqP p31
  let p97 := minus p95 p96
  let p98 := prodP p97 p42
  let p99 := prodP p48 p31
  let p100 := prodP (pc (2)) (pc (0))
  let p101 := prodP p100 p19
  let p102 := minus p99 p101
  let p103 := prodP (pc (2)) p102
  let p104 := prodP p103 p41
  let p105 := prodP p104 p57
  let p106 := plus p98 p105
  let p107 := prodP (pc (4)) (pc (-1))
  let p108 := prodP p107 p19
  let p109 := sqP p48
  let p110 := minus p108 p109
  let p111 := prodP p110 p65
  let p112 := plus p106 p111
  let p113 := prodP (pc (0)) p31
  let p114 := prodP (pc (2)) (pc (1))
  let p115 := prodP p114 p48
  let p116 := minus p113 p115
  let p117 := prodP (pc (2)) p116
  let p118 := prodP p117 p41
  let p119 := prodP p118 p77
  let p120 := plus p112 p119
  let p121 := prodP (pc (0)) p48
  let p122 := prodP (pc (2)) (pc (-1))
  let p123 := prodP p122 p31
  let p124 := minus p121 p123
  let p125 := prodP (pc (2)) p124
  let p126 := prodP p125 p57
  let p127 := prodP p126 p77
  let p128 := plus p120 p127
  let p129 := prodP p107 (pc (1))
  let p130 := sqP (pc (0))
  let p131 := minus p129 p130
  let p132 := prodP p131 p91
  let p133 := plus p128 p132
  let p134 := minus p93 p133
  let p135 := prodP p107 p27
  let p136 := sqP p37
  let p137 := minus p135 p136
  let p138 := prodP p137 p42
  let p139 := prodP p46 p37
  let p140 := prodP (pc (2)) (pc (-2))
  let p141 := prodP p140 p27
  let p142 := minus p139 p141
  let p143 := prodP (pc (2)) p142
  let p144 := prodP p143 p41
  let p145 := prodP p144 p57
  let p146 := plus p138 p145
  let p147 := prodP (pc (4)) (pc (0))
  let p148 := prodP p147 p27
  let p149 := sqP p46
  let p150 := minus p148 p149
  let p151 := prodP p150 p65
  let p152 := plus p146 p151
  let p153 := prodP (pc (-2)) p37
  let p154 := prodP p122 p46
  let p155 := minus p153 p154
  let p156 := prodP (pc (2)) p155
  let p157 := prodP p156 p41
  let p158 := prodP p157 p77
  let p159 := plus p152 p158
  let p160 := prodP (pc (-2)) p46
  let p161 := prodP p100 p37
  let p162 := minus p160 p161
  let p163 := prodP (pc (2)) p162
  let p164 := prodP p163 p57
  let p165 := prodP p164 p77
  let p166 := plus p159 p165
  let p167 := prodP p147 (pc (-1))
  let p168 := sqP (pc (-2))
  let p169 := minus p167 p168
  let p170 := prodP p169 p91
  let p171 := plus p166 p170
  let p172 := minus p134 p171
  let p173 := sqP p172
  let p174 := prodP (pc (4)) p133
  let p175 := prodP p174 p171
  let p176 := minus p173 p175
  p176

theorem projectT31110 (k : Nat) (w : Five) :
    Projected k w T3 ⟨true,true,true,false⟩ 16 (packetT31110 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT311100 k w x y).at3 X Y 1=0 := by
    simp [eT311100,Conic.at3] <;> grind
  have h1 : (eT311101 k w x y).at3 X Y 1=0 := by
    simp [eT311101,Conic.at3] <;> grind
  have h2 : (eT311102 k w x y).at3 X Y 1=0 := by
    simp [eT311102,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (1)) (tc x y (-1))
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
  have b21 := tm (tc x y (-4*(k:Int)^2)) b5
  have b22 := tm b21 (ty x y)
  have b23 := ta b20 b22
  have b24 := tm (tc x y (24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b25 := tm b24 b10
  have b26 := ta b23 b25
  have b27 := ta b26 b15
  have b28 := ta b19 b27
  have b29 := tm b1 b28
  have b30 := tm (tc x y (8*(k:Int))) (tx x y)
  have b31 := tm b30 (ty x y)
  have b32 := tm (tc x y (2*(k:Int))) b2
  have b33 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b34 := tm b33 (ty x y)
  have b35 := ta b32 b34
  have b36 := tm (tc x y (-12*(w.center:Int))) b10
  have b37 := ta b35 b36
  have b38 := ta b31 b37
  have b39 := tq b38
  have b40 := ts b29 b39
  have b41 := tm (tc x y (0)) b10
  have b42 := tq b41
  have b43 := tm b40 b42
  have b44 := tm (tc x y (-2*(k:Int))) b2
  have b45 := tm (tc x y (4*(k:Int))) (tx x y)
  have b46 := tm b45 (ty x y)
  have b47 := ta b44 b46
  have b48 := ta b47 b36
  have b49 := ta b48 b46
  have b50 := tm b49 b38
  have b51 := ta (tc x y (0)) (tc x y (-2))
  have b52 := tm (tc x y (2)) b51
  have b53 := tm b52 b28
  have b54 := ts b50 b53
  have b55 := tm (tc x y (2)) b54
  have b56 := tm b55 b41
  have b57 := ta b32 b36
  have b58 := tm b56 b57
  have b59 := ta b43 b58
  have b60 := ta (tc x y (-1)) (tc x y (0))
  have b61 := tm (tc x y (4)) b60
  have b62 := tm b61 b28
  have b63 := tq b49
  have b64 := ts b62 b63
  have b65 := tq b57
  have b66 := tm b64 b65
  have b67 := ta b59 b66
  have b68 := tm b51 b38
  have b69 := tm (tc x y (2)) b0
  have b70 := tm b69 b49
  have b71 := ts b68 b70
  have b72 := tm (tc x y (2)) b71
  have b73 := tm b72 b41
  have b74 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))) b2
  have b75 := tm b74 b10
  have b76 := ta b23 b75
  have b77 := ta b76 b15
  have b78 := tm b73 b77
  have b79 := ta b67 b78
  have b80 := tm b51 b49
  have b81 := tm (tc x y (2)) b60
  have b82 := tm b81 b38
  have b83 := ts b80 b82
  have b84 := tm (tc x y (2)) b83
  have b85 := tm b84 b57
  have b86 := tm b85 b77
  have b87 := ta b79 b86
  have b88 := tm b61 b0
  have b89 := tq b51
  have b90 := ts b88 b89
  have b91 := tq b77
  have b92 := tm b90 b91
  have b93 := ta b87 b92
  have b94 := tm (tc x y (4)) (tc x y (1))
  have b95 := tm b94 b19
  have b96 := tq b31
  have b97 := ts b95 b96
  have b98 := tm b97 b42
  have b99 := tm b48 b31
  have b100 := tm (tc x y (2)) (tc x y (0))
  have b101 := tm b100 b19
  have b102 := ts b99 b101
  have b103 := tm (tc x y (2)) b102
  have b104 := tm b103 b41
  have b105 := tm b104 b57
  have b106 := ta b98 b105
  have b107 := tm (tc x y (4)) (tc x y (-1))
  have b108 := tm b107 b19
  have b109 := tq b48
  have b110 := ts b108 b109
  have b111 := tm b110 b65
  have b112 := ta b106 b111
  have b113 := tm (tc x y (0)) b31
  have b114 := tm (tc x y (2)) (tc x y (1))
  have b115 := tm b114 b48
  have b116 := ts b113 b115
  have b117 := tm (tc x y (2)) b116
  have b118 := tm b117 b41
  have b119 := tm b118 b77
  have b120 := ta b112 b119
  have b121 := tm (tc x y (0)) b48
  have b122 := tm (tc x y (2)) (tc x y (-1))
  have b123 := tm b122 b31
  have b124 := ts b121 b123
  have b125 := tm (tc x y (2)) b124
  have b126 := tm b125 b57
  have b127 := tm b126 b77
  have b128 := ta b120 b127
  have b129 := tm b107 (tc x y (1))
  have b130 := tq (tc x y (0))
  have b131 := ts b129 b130
  have b132 := tm b131 b91
  have b133 := ta b128 b132
  have b134 := ts b93 b133
  have b135 := tm b107 b27
  have b136 := tq b37
  have b137 := ts b135 b136
  have b138 := tm b137 b42
  have b139 := tm b46 b37
  have b140 := tm (tc x y (2)) (tc x y (-2))
  have b141 := tm b140 b27
  have b142 := ts b139 b141
  have b143 := tm (tc x y (2)) b142
  have b144 := tm b143 b41
  have b145 := tm b144 b57
  have b146 := ta b138 b145
  have b147 := tm (tc x y (4)) (tc x y (0))
  have b148 := tm b147 b27
  have b149 := tq b46
  have b150 := ts b148 b149
  have b151 := tm b150 b65
  have b152 := ta b146 b151
  have b153 := tm (tc x y (-2)) b37
  have b154 := tm b122 b46
  have b155 := ts b153 b154
  have b156 := tm (tc x y (2)) b155
  have b157 := tm b156 b41
  have b158 := tm b157 b77
  have b159 := ta b152 b158
  have b160 := tm (tc x y (-2)) b46
  have b161 := tm b100 b37
  have b162 := ts b160 b161
  have b163 := tm (tc x y (2)) b162
  have b164 := tm b163 b57
  have b165 := tm b164 b77
  have b166 := ta b159 b165
  have b167 := tm b147 (tc x y (-1))
  have b168 := tq (tc x y (-2))
  have b169 := ts b167 b168
  have b170 := tm b169 b91
  have b171 := ta b166 b170
  have b172 := ts b134 b171
  have b173 := tq b172
  have b174 := tm (tc x y (4)) b133
  have b175 := tm b174 b171
  have b176 := ts b173 b175
  rw [← root]
  exact b176
#print axioms projectT31110

end Gate66
