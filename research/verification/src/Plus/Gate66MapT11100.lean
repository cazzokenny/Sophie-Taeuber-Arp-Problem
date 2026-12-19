import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT111000 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT111001 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (1),
    (((4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    (((4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((4*(k:Int)^2 - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eT111002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((4*(k:Int))*(x^2)),
    (((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩

def packetT11100 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (1)) (pc (1))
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
  let p24 := prodP (pc (4*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) p2
  let p25 := prodP p24 p10
  let p26 := plus p23 p25
  let p27 := plus p19 p26
  let p28 := prodP p1 p27
  let p29 := prodP (pc (8*(k:Int))) px
  let p30 := prodP p29 py
  let p31 := prodP (pc (4*(k:Int))) p2
  let p32 := prodP (pc (-4*(k:Int))) px
  let p33 := prodP p32 py
  let p34 := plus p31 p33
  let p35 := plus p30 p34
  let p36 := sqP p35
  let p37 := minus p28 p36
  let p38 := sqP p31
  let p39 := prodP p37 p38
  let p40 := prodP (pc (-2*(k:Int))) p2
  let p41 := prodP (pc (4*(k:Int))) px
  let p42 := prodP p41 py
  let p43 := plus p40 p42
  let p44 := prodP (pc (-12*(w.center:Int))) p10
  let p45 := plus p43 p44
  let p46 := plus p45 p34
  let p47 := prodP p46 p35
  let p48 := plus (pc (0)) (pc (2))
  let p49 := prodP (pc (2)) p48
  let p50 := prodP p49 p27
  let p51 := minus p47 p50
  let p52 := prodP (pc (2)) p51
  let p53 := prodP p52 p31
  let p54 := prodP (pc (-8*(k:Int))) px
  let p55 := prodP p54 py
  let p56 := plus p31 p55
  let p57 := prodP p53 p56
  let p58 := plus p39 p57
  let p59 := plus (pc (-1)) (pc (0))
  let p60 := prodP (pc (4)) p59
  let p61 := prodP p60 p27
  let p62 := sqP p46
  let p63 := minus p61 p62
  let p64 := sqP p56
  let p65 := prodP p63 p64
  let p66 := plus p58 p65
  let p67 := prodP p48 p35
  let p68 := prodP (pc (2)) p0
  let p69 := prodP p68 p46
  let p70 := minus p67 p69
  let p71 := prodP (pc (2)) p70
  let p72 := prodP p71 p31
  let p73 := prodP (pc (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p74 := prodP p73 p10
  let p75 := plus p23 p74
  let p76 := prodP p72 p75
  let p77 := plus p66 p76
  let p78 := prodP p48 p46
  let p79 := prodP (pc (2)) p59
  let p80 := prodP p79 p35
  let p81 := minus p78 p80
  let p82 := prodP (pc (2)) p81
  let p83 := prodP p82 p56
  let p84 := prodP p83 p75
  let p85 := plus p77 p84
  let p86 := prodP p60 p0
  let p87 := sqP p48
  let p88 := minus p86 p87
  let p89 := sqP p75
  let p90 := prodP p88 p89
  let p91 := plus p85 p90
  let p92 := prodP (pc (4)) (pc (1))
  let p93 := prodP p92 p19
  let p94 := sqP p30
  let p95 := minus p93 p94
  let p96 := prodP p95 p38
  let p97 := prodP p45 p30
  let p98 := prodP (pc (2)) (pc (0))
  let p99 := prodP p98 p19
  let p100 := minus p97 p99
  let p101 := prodP (pc (2)) p100
  let p102 := prodP p101 p31
  let p103 := prodP p102 p56
  let p104 := plus p96 p103
  let p105 := prodP (pc (4)) (pc (-1))
  let p106 := prodP p105 p19
  let p107 := sqP p45
  let p108 := minus p106 p107
  let p109 := prodP p108 p64
  let p110 := plus p104 p109
  let p111 := prodP (pc (0)) p30
  let p112 := prodP (pc (2)) (pc (1))
  let p113 := prodP p112 p45
  let p114 := minus p111 p113
  let p115 := prodP (pc (2)) p114
  let p116 := prodP p115 p31
  let p117 := prodP p116 p75
  let p118 := plus p110 p117
  let p119 := prodP (pc (0)) p45
  let p120 := prodP (pc (2)) (pc (-1))
  let p121 := prodP p120 p30
  let p122 := minus p119 p121
  let p123 := prodP (pc (2)) p122
  let p124 := prodP p123 p56
  let p125 := prodP p124 p75
  let p126 := plus p118 p125
  let p127 := prodP p105 (pc (1))
  let p128 := sqP (pc (0))
  let p129 := minus p127 p128
  let p130 := prodP p129 p89
  let p131 := plus p126 p130
  let p132 := minus p91 p131
  let p133 := prodP p92 p26
  let p134 := sqP p34
  let p135 := minus p133 p134
  let p136 := prodP p135 p38
  let p137 := prodP p34 p34
  let p138 := prodP (pc (2)) (pc (2))
  let p139 := prodP p138 p26
  let p140 := minus p137 p139
  let p141 := prodP (pc (2)) p140
  let p142 := prodP p141 p31
  let p143 := prodP p142 p56
  let p144 := plus p136 p143
  let p145 := prodP (pc (4)) (pc (0))
  let p146 := prodP p145 p26
  let p147 := minus p146 p134
  let p148 := prodP p147 p64
  let p149 := plus p144 p148
  let p150 := prodP (pc (2)) p34
  let p151 := prodP p112 p34
  let p152 := minus p150 p151
  let p153 := prodP (pc (2)) p152
  let p154 := prodP p153 p31
  let p155 := prodP p154 p75
  let p156 := plus p149 p155
  let p157 := prodP p98 p34
  let p158 := minus p150 p157
  let p159 := prodP (pc (2)) p158
  let p160 := prodP p159 p56
  let p161 := prodP p160 p75
  let p162 := plus p156 p161
  let p163 := prodP p145 (pc (1))
  let p164 := sqP (pc (2))
  let p165 := minus p163 p164
  let p166 := prodP p165 p89
  let p167 := plus p162 p166
  let p168 := minus p132 p167
  let p169 := sqP p168
  let p170 := prodP (pc (4)) p131
  let p171 := prodP p170 p167
  let p172 := minus p169 p171
  p172

theorem projectT11100 (k : Nat) (w : Five) :
    Projected k w T1 ⟨true,true,false,false⟩ 16 (packetT11100 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT111000 k w x y).at3 X Y 1=0 := by
    simp [eT111000,Conic.at3] <;> grind
  have h1 : (eT111001 k w x y).at3 X Y 1=0 := by
    simp [eT111001,Conic.at3] <;> grind
  have h2 : (eT111002 k w x y).at3 X Y 1=0 := by
    simp [eT111002,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (1)) (tc x y (1))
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
  have b24 := tm (tc x y (4*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) b2
  have b25 := tm b24 b10
  have b26 := ta b23 b25
  have b27 := ta b19 b26
  have b28 := tm b1 b27
  have b29 := tm (tc x y (8*(k:Int))) (tx x y)
  have b30 := tm b29 (ty x y)
  have b31 := tm (tc x y (4*(k:Int))) b2
  have b32 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b33 := tm b32 (ty x y)
  have b34 := ta b31 b33
  have b35 := ta b30 b34
  have b36 := tq b35
  have b37 := ts b28 b36
  have b38 := tq b31
  have b39 := tm b37 b38
  have b40 := tm (tc x y (-2*(k:Int))) b2
  have b41 := tm (tc x y (4*(k:Int))) (tx x y)
  have b42 := tm b41 (ty x y)
  have b43 := ta b40 b42
  have b44 := tm (tc x y (-12*(w.center:Int))) b10
  have b45 := ta b43 b44
  have b46 := ta b45 b34
  have b47 := tm b46 b35
  have b48 := ta (tc x y (0)) (tc x y (2))
  have b49 := tm (tc x y (2)) b48
  have b50 := tm b49 b27
  have b51 := ts b47 b50
  have b52 := tm (tc x y (2)) b51
  have b53 := tm b52 b31
  have b54 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b55 := tm b54 (ty x y)
  have b56 := ta b31 b55
  have b57 := tm b53 b56
  have b58 := ta b39 b57
  have b59 := ta (tc x y (-1)) (tc x y (0))
  have b60 := tm (tc x y (4)) b59
  have b61 := tm b60 b27
  have b62 := tq b46
  have b63 := ts b61 b62
  have b64 := tq b56
  have b65 := tm b63 b64
  have b66 := ta b58 b65
  have b67 := tm b48 b35
  have b68 := tm (tc x y (2)) b0
  have b69 := tm b68 b46
  have b70 := ts b67 b69
  have b71 := tm (tc x y (2)) b70
  have b72 := tm b71 b31
  have b73 := tm (tc x y (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b74 := tm b73 b10
  have b75 := ta b23 b74
  have b76 := tm b72 b75
  have b77 := ta b66 b76
  have b78 := tm b48 b46
  have b79 := tm (tc x y (2)) b59
  have b80 := tm b79 b35
  have b81 := ts b78 b80
  have b82 := tm (tc x y (2)) b81
  have b83 := tm b82 b56
  have b84 := tm b83 b75
  have b85 := ta b77 b84
  have b86 := tm b60 b0
  have b87 := tq b48
  have b88 := ts b86 b87
  have b89 := tq b75
  have b90 := tm b88 b89
  have b91 := ta b85 b90
  have b92 := tm (tc x y (4)) (tc x y (1))
  have b93 := tm b92 b19
  have b94 := tq b30
  have b95 := ts b93 b94
  have b96 := tm b95 b38
  have b97 := tm b45 b30
  have b98 := tm (tc x y (2)) (tc x y (0))
  have b99 := tm b98 b19
  have b100 := ts b97 b99
  have b101 := tm (tc x y (2)) b100
  have b102 := tm b101 b31
  have b103 := tm b102 b56
  have b104 := ta b96 b103
  have b105 := tm (tc x y (4)) (tc x y (-1))
  have b106 := tm b105 b19
  have b107 := tq b45
  have b108 := ts b106 b107
  have b109 := tm b108 b64
  have b110 := ta b104 b109
  have b111 := tm (tc x y (0)) b30
  have b112 := tm (tc x y (2)) (tc x y (1))
  have b113 := tm b112 b45
  have b114 := ts b111 b113
  have b115 := tm (tc x y (2)) b114
  have b116 := tm b115 b31
  have b117 := tm b116 b75
  have b118 := ta b110 b117
  have b119 := tm (tc x y (0)) b45
  have b120 := tm (tc x y (2)) (tc x y (-1))
  have b121 := tm b120 b30
  have b122 := ts b119 b121
  have b123 := tm (tc x y (2)) b122
  have b124 := tm b123 b56
  have b125 := tm b124 b75
  have b126 := ta b118 b125
  have b127 := tm b105 (tc x y (1))
  have b128 := tq (tc x y (0))
  have b129 := ts b127 b128
  have b130 := tm b129 b89
  have b131 := ta b126 b130
  have b132 := ts b91 b131
  have b133 := tm b92 b26
  have b134 := tq b34
  have b135 := ts b133 b134
  have b136 := tm b135 b38
  have b137 := tm b34 b34
  have b138 := tm (tc x y (2)) (tc x y (2))
  have b139 := tm b138 b26
  have b140 := ts b137 b139
  have b141 := tm (tc x y (2)) b140
  have b142 := tm b141 b31
  have b143 := tm b142 b56
  have b144 := ta b136 b143
  have b145 := tm (tc x y (4)) (tc x y (0))
  have b146 := tm b145 b26
  have b147 := ts b146 b134
  have b148 := tm b147 b64
  have b149 := ta b144 b148
  have b150 := tm (tc x y (2)) b34
  have b151 := tm b112 b34
  have b152 := ts b150 b151
  have b153 := tm (tc x y (2)) b152
  have b154 := tm b153 b31
  have b155 := tm b154 b75
  have b156 := ta b149 b155
  have b157 := tm b98 b34
  have b158 := ts b150 b157
  have b159 := tm (tc x y (2)) b158
  have b160 := tm b159 b56
  have b161 := tm b160 b75
  have b162 := ta b156 b161
  have b163 := tm b145 (tc x y (1))
  have b164 := tq (tc x y (2))
  have b165 := ts b163 b164
  have b166 := tm b165 b89
  have b167 := ta b162 b166
  have b168 := ts b132 b167
  have b169 := tq b168
  have b170 := tm (tc x y (4)) b131
  have b171 := tm b170 b167
  have b172 := ts b169 b171
  rw [← root]
  exact b172
#print axioms projectT11100

end Gate66
