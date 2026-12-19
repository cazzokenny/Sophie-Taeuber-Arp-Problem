import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT310000 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (0),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT310001 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (-2),
    (0),
    ((4*(k:Int))*(x^2)),
    ((((2*(k:Int))*(x^2))+(((-12*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT310002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*(x^2))+(((4*(k:Int))*x)*y)),
    ((((-2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2 + 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩

def packetT31000 (k : Nat) (w : Five) : Packet :=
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
  let p40 := prodP (pc (-4*(k:Int))) p2
  let p41 := prodP (pc (4*(k:Int))) px
  let p42 := prodP p41 py
  let p43 := plus p40 p42
  let p44 := sqP p43
  let p45 := prodP p39 p44
  let p46 := prodP (pc (-2*(k:Int))) p2
  let p47 := plus p46 p42
  let p48 := plus p47 p35
  let p49 := prodP (pc (4*(k:Int))) p2
  let p50 := plus p48 p49
  let p51 := prodP p50 p37
  let p52 := plus (pc (0)) (pc (-2))
  let p53 := prodP (pc (2)) p52
  let p54 := prodP p53 p27
  let p55 := minus p51 p54
  let p56 := prodP (pc (2)) p55
  let p57 := prodP p56 p43
  let p58 := plus p46 p30
  let p59 := prodP (pc (12*(w.center:Int))) p10
  let p60 := plus p58 p59
  let p61 := prodP p57 p60
  let p62 := plus p45 p61
  let p63 := plus (pc (-1)) (pc (0))
  let p64 := prodP (pc (4)) p63
  let p65 := prodP p64 p27
  let p66 := sqP p50
  let p67 := minus p65 p66
  let p68 := sqP p60
  let p69 := prodP p67 p68
  let p70 := plus p62 p69
  let p71 := prodP p52 p37
  let p72 := prodP (pc (2)) p0
  let p73 := prodP p72 p50
  let p74 := minus p71 p73
  let p75 := prodP (pc (2)) p74
  let p76 := prodP p75 p43
  let p77 := prodP (pc (-4*(k:Int)^2)) p3
  let p78 := prodP (pc (8*(k:Int)^2)) p5
  let p79 := prodP p78 py
  let p80 := plus p77 p79
  let p81 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2 + 24*(k:Int)*(w.top:Int))) p2
  let p82 := prodP p81 p10
  let p83 := plus p80 p82
  let p84 := prodP p76 p83
  let p85 := plus p70 p84
  let p86 := prodP p52 p50
  let p87 := prodP (pc (2)) p63
  let p88 := prodP p87 p37
  let p89 := minus p86 p88
  let p90 := prodP (pc (2)) p89
  let p91 := prodP p90 p60
  let p92 := prodP p91 p83
  let p93 := plus p85 p92
  let p94 := prodP p64 p0
  let p95 := sqP p52
  let p96 := minus p94 p95
  let p97 := sqP p83
  let p98 := prodP p96 p97
  let p99 := plus p93 p98
  let p100 := prodP (pc (4)) (pc (0))
  let p101 := prodP p100 p19
  let p102 := sqP p30
  let p103 := minus p101 p102
  let p104 := prodP p103 p44
  let p105 := prodP p48 p30
  let p106 := prodP (pc (2)) (pc (0))
  let p107 := prodP p106 p19
  let p108 := minus p105 p107
  let p109 := prodP (pc (2)) p108
  let p110 := prodP p109 p43
  let p111 := prodP p110 p60
  let p112 := plus p104 p111
  let p113 := prodP (pc (4)) (pc (-1))
  let p114 := prodP p113 p19
  let p115 := sqP p48
  let p116 := minus p114 p115
  let p117 := prodP p116 p68
  let p118 := plus p112 p117
  let p119 := prodP (pc (0)) p30
  let p120 := prodP p106 p48
  let p121 := minus p119 p120
  let p122 := prodP (pc (2)) p121
  let p123 := prodP p122 p43
  let p124 := prodP p123 p83
  let p125 := plus p118 p124
  let p126 := prodP (pc (0)) p48
  let p127 := prodP (pc (2)) (pc (-1))
  let p128 := prodP p127 p30
  let p129 := minus p126 p128
  let p130 := prodP (pc (2)) p129
  let p131 := prodP p130 p60
  let p132 := prodP p131 p83
  let p133 := plus p125 p132
  let p134 := prodP p113 (pc (0))
  let p135 := sqP (pc (0))
  let p136 := minus p134 p135
  let p137 := prodP p136 p97
  let p138 := plus p133 p137
  let p139 := minus p99 p138
  let p140 := prodP p100 p26
  let p141 := sqP p36
  let p142 := minus p140 p141
  let p143 := prodP p142 p44
  let p144 := prodP p49 p36
  let p145 := prodP (pc (2)) (pc (-2))
  let p146 := prodP p145 p26
  let p147 := minus p144 p146
  let p148 := prodP (pc (2)) p147
  let p149 := prodP p148 p43
  let p150 := prodP p149 p60
  let p151 := plus p143 p150
  let p152 := sqP p49
  let p153 := minus p140 p152
  let p154 := prodP p153 p68
  let p155 := plus p151 p154
  let p156 := prodP (pc (-2)) p36
  let p157 := prodP p106 p49
  let p158 := minus p156 p157
  let p159 := prodP (pc (2)) p158
  let p160 := prodP p159 p43
  let p161 := prodP p160 p83
  let p162 := plus p155 p161
  let p163 := prodP (pc (-2)) p49
  let p164 := prodP p106 p36
  let p165 := minus p163 p164
  let p166 := prodP (pc (2)) p165
  let p167 := prodP p166 p60
  let p168 := prodP p167 p83
  let p169 := plus p162 p168
  let p170 := prodP p100 (pc (0))
  let p171 := sqP (pc (-2))
  let p172 := minus p170 p171
  let p173 := prodP p172 p97
  let p174 := plus p169 p173
  let p175 := minus p139 p174
  let p176 := sqP p175
  let p177 := prodP (pc (4)) p138
  let p178 := prodP p177 p174
  let p179 := minus p176 p178
  p179

theorem projectT31000 (k : Nat) (w : Five) :
    Projected k w T3 ⟨true,false,false,false⟩ 16 (packetT31000 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT310000 k w x y).at3 X Y 1=0 := by
    simp [eT310000,Conic.at3] <;> grind
  have h1 : (eT310001 k w x y).at3 X Y 1=0 := by
    simp [eT310001,Conic.at3] <;> grind
  have h2 : (eT310002 k w x y).at3 X Y 1=0 := by
    simp [eT310002,Line.at3] <;> grind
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
  have b40 := tm (tc x y (-4*(k:Int))) b2
  have b41 := tm (tc x y (4*(k:Int))) (tx x y)
  have b42 := tm b41 (ty x y)
  have b43 := ta b40 b42
  have b44 := tq b43
  have b45 := tm b39 b44
  have b46 := tm (tc x y (-2*(k:Int))) b2
  have b47 := ta b46 b42
  have b48 := ta b47 b35
  have b49 := tm (tc x y (4*(k:Int))) b2
  have b50 := ta b48 b49
  have b51 := tm b50 b37
  have b52 := ta (tc x y (0)) (tc x y (-2))
  have b53 := tm (tc x y (2)) b52
  have b54 := tm b53 b27
  have b55 := ts b51 b54
  have b56 := tm (tc x y (2)) b55
  have b57 := tm b56 b43
  have b58 := ta b46 b30
  have b59 := tm (tc x y (12*(w.center:Int))) b10
  have b60 := ta b58 b59
  have b61 := tm b57 b60
  have b62 := ta b45 b61
  have b63 := ta (tc x y (-1)) (tc x y (0))
  have b64 := tm (tc x y (4)) b63
  have b65 := tm b64 b27
  have b66 := tq b50
  have b67 := ts b65 b66
  have b68 := tq b60
  have b69 := tm b67 b68
  have b70 := ta b62 b69
  have b71 := tm b52 b37
  have b72 := tm (tc x y (2)) b0
  have b73 := tm b72 b50
  have b74 := ts b71 b73
  have b75 := tm (tc x y (2)) b74
  have b76 := tm b75 b43
  have b77 := tm (tc x y (-4*(k:Int)^2)) b3
  have b78 := tm (tc x y (8*(k:Int)^2)) b5
  have b79 := tm b78 (ty x y)
  have b80 := ta b77 b79
  have b81 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2 + 24*(k:Int)*(w.top:Int))) b2
  have b82 := tm b81 b10
  have b83 := ta b80 b82
  have b84 := tm b76 b83
  have b85 := ta b70 b84
  have b86 := tm b52 b50
  have b87 := tm (tc x y (2)) b63
  have b88 := tm b87 b37
  have b89 := ts b86 b88
  have b90 := tm (tc x y (2)) b89
  have b91 := tm b90 b60
  have b92 := tm b91 b83
  have b93 := ta b85 b92
  have b94 := tm b64 b0
  have b95 := tq b52
  have b96 := ts b94 b95
  have b97 := tq b83
  have b98 := tm b96 b97
  have b99 := ta b93 b98
  have b100 := tm (tc x y (4)) (tc x y (0))
  have b101 := tm b100 b19
  have b102 := tq b30
  have b103 := ts b101 b102
  have b104 := tm b103 b44
  have b105 := tm b48 b30
  have b106 := tm (tc x y (2)) (tc x y (0))
  have b107 := tm b106 b19
  have b108 := ts b105 b107
  have b109 := tm (tc x y (2)) b108
  have b110 := tm b109 b43
  have b111 := tm b110 b60
  have b112 := ta b104 b111
  have b113 := tm (tc x y (4)) (tc x y (-1))
  have b114 := tm b113 b19
  have b115 := tq b48
  have b116 := ts b114 b115
  have b117 := tm b116 b68
  have b118 := ta b112 b117
  have b119 := tm (tc x y (0)) b30
  have b120 := tm b106 b48
  have b121 := ts b119 b120
  have b122 := tm (tc x y (2)) b121
  have b123 := tm b122 b43
  have b124 := tm b123 b83
  have b125 := ta b118 b124
  have b126 := tm (tc x y (0)) b48
  have b127 := tm (tc x y (2)) (tc x y (-1))
  have b128 := tm b127 b30
  have b129 := ts b126 b128
  have b130 := tm (tc x y (2)) b129
  have b131 := tm b130 b60
  have b132 := tm b131 b83
  have b133 := ta b125 b132
  have b134 := tm b113 (tc x y (0))
  have b135 := tq (tc x y (0))
  have b136 := ts b134 b135
  have b137 := tm b136 b97
  have b138 := ta b133 b137
  have b139 := ts b99 b138
  have b140 := tm b100 b26
  have b141 := tq b36
  have b142 := ts b140 b141
  have b143 := tm b142 b44
  have b144 := tm b49 b36
  have b145 := tm (tc x y (2)) (tc x y (-2))
  have b146 := tm b145 b26
  have b147 := ts b144 b146
  have b148 := tm (tc x y (2)) b147
  have b149 := tm b148 b43
  have b150 := tm b149 b60
  have b151 := ta b143 b150
  have b152 := tq b49
  have b153 := ts b140 b152
  have b154 := tm b153 b68
  have b155 := ta b151 b154
  have b156 := tm (tc x y (-2)) b36
  have b157 := tm b106 b49
  have b158 := ts b156 b157
  have b159 := tm (tc x y (2)) b158
  have b160 := tm b159 b43
  have b161 := tm b160 b83
  have b162 := ta b155 b161
  have b163 := tm (tc x y (-2)) b49
  have b164 := tm b106 b36
  have b165 := ts b163 b164
  have b166 := tm (tc x y (2)) b165
  have b167 := tm b166 b60
  have b168 := tm b167 b83
  have b169 := ta b162 b168
  have b170 := tm b100 (tc x y (0))
  have b171 := tq (tc x y (-2))
  have b172 := ts b170 b171
  have b173 := tm b172 b97
  have b174 := ta b169 b173
  have b175 := ts b139 b174
  have b176 := tq b175
  have b177 := tm (tc x y (4)) b138
  have b178 := tm b177 b174
  have b179 := ts b176 b178
  rw [← root]
  exact b179
#print axioms projectT31000

end Gate66
