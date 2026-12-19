import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP210100 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (0),
    (((4*(k:Int))*(x^2))+(((4*(k:Int))*x)*y)),
    ((((-4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    (((((-8*(k:Int)^2)*((x^2)*x))*y)+(((24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP210101 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (0),
    (1),
    ((-4*(k:Int))*(x^2)),
    (((8*(k:Int))*x)*y),
    ((((8*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP210102 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int))*(x^2))+(((-12*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetP21010 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (0)) (pc (1))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := prodP p2 px
  let p4 := prodP (pc (-8*(k:Int)^2)) p3
  let p5 := prodP p4 py
  let p6 := prodP (pc (24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p7 := sqP py
  let p8 := prodP p6 p7
  let p9 := plus p5 p8
  let p10 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p11 := prodP p7 py
  let p12 := prodP p10 p11
  let p13 := plus p9 p12
  let p14 := prodP (pc (8*(k:Int)^2)) p3
  let p15 := prodP p14 py
  let p16 := prodP (pc (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p2
  let p17 := prodP p16 p7
  let p18 := plus p15 p17
  let p19 := plus p13 p18
  let p20 := prodP p1 p19
  let p21 := prodP (pc (-4*(k:Int))) px
  let p22 := prodP p21 py
  let p23 := prodP (pc (12*(w.center:Int))) p7
  let p24 := plus p22 p23
  let p25 := prodP (pc (8*(k:Int))) px
  let p26 := prodP p25 py
  let p27 := plus p24 p26
  let p28 := sqP p27
  let p29 := minus p20 p28
  let p30 := prodP (pc (4*(k:Int))) p2
  let p31 := prodP (pc (-8*(k:Int))) px
  let p32 := prodP p31 py
  let p33 := plus p30 p32
  let p34 := sqP p33
  let p35 := prodP p29 p34
  let p36 := prodP (pc (4*(k:Int))) px
  let p37 := prodP p36 py
  let p38 := plus p30 p37
  let p39 := prodP (pc (-4*(k:Int))) p2
  let p40 := plus p38 p39
  let p41 := prodP p40 p27
  let p42 := plus (pc (2)) (pc (0))
  let p43 := prodP (pc (2)) p42
  let p44 := prodP p43 p19
  let p45 := minus p41 p44
  let p46 := prodP (pc (2)) p45
  let p47 := prodP p46 p33
  let p48 := prodP (pc (-12*(k:Int))) px
  let p49 := prodP p48 py
  let p50 := plus p30 p49
  let p51 := prodP (pc (-12*(w.center:Int))) p7
  let p52 := plus p50 p51
  let p53 := prodP p47 p52
  let p54 := plus p35 p53
  let p55 := plus (pc (0)) (pc (0))
  let p56 := prodP (pc (4)) p55
  let p57 := prodP p56 p19
  let p58 := sqP p40
  let p59 := minus p57 p58
  let p60 := sqP p52
  let p61 := prodP p59 p60
  let p62 := plus p54 p61
  let p63 := prodP p42 p27
  let p64 := prodP (pc (2)) p0
  let p65 := prodP p64 p40
  let p66 := minus p63 p65
  let p67 := prodP (pc (2)) p66
  let p68 := prodP p67 p33
  let p69 := sqP p2
  let p70 := prodP (pc (4*(k:Int)^2)) p69
  let p71 := prodP (pc (-16*(k:Int)^2)) p3
  let p72 := prodP p71 py
  let p73 := plus p70 p72
  let p74 := prodP (pc (24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) p2
  let p75 := prodP p74 p7
  let p76 := plus p73 p75
  let p77 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p78 := prodP p77 p11
  let p79 := plus p76 p78
  let p80 := prodP p68 p79
  let p81 := plus p62 p80
  let p82 := prodP p42 p40
  let p83 := prodP (pc (2)) p55
  let p84 := prodP p83 p27
  let p85 := minus p82 p84
  let p86 := prodP (pc (2)) p85
  let p87 := prodP p86 p52
  let p88 := prodP p87 p79
  let p89 := plus p81 p88
  let p90 := prodP p56 p0
  let p91 := sqP p42
  let p92 := minus p90 p91
  let p93 := sqP p79
  let p94 := prodP p92 p93
  let p95 := plus p89 p94
  let p96 := prodP (pc (4)) (pc (0))
  let p97 := prodP p96 p13
  let p98 := sqP p24
  let p99 := minus p97 p98
  let p100 := prodP p99 p34
  let p101 := prodP p38 p24
  let p102 := prodP (pc (2)) (pc (2))
  let p103 := prodP p102 p13
  let p104 := minus p101 p103
  let p105 := prodP (pc (2)) p104
  let p106 := prodP p105 p33
  let p107 := prodP p106 p52
  let p108 := plus p100 p107
  let p109 := sqP p38
  let p110 := minus p97 p109
  let p111 := prodP p110 p60
  let p112 := plus p108 p111
  let p113 := prodP (pc (2)) p24
  let p114 := prodP (pc (2)) (pc (0))
  let p115 := prodP p114 p38
  let p116 := minus p113 p115
  let p117 := prodP (pc (2)) p116
  let p118 := prodP p117 p33
  let p119 := prodP p118 p79
  let p120 := plus p112 p119
  let p121 := prodP (pc (2)) p38
  let p122 := prodP p114 p24
  let p123 := minus p121 p122
  let p124 := prodP (pc (2)) p123
  let p125 := prodP p124 p52
  let p126 := prodP p125 p79
  let p127 := plus p120 p126
  let p128 := prodP p96 (pc (0))
  let p129 := sqP (pc (2))
  let p130 := minus p128 p129
  let p131 := prodP p130 p93
  let p132 := plus p127 p131
  let p133 := minus p95 p132
  let p134 := prodP (pc (4)) (pc (1))
  let p135 := prodP p134 p18
  let p136 := sqP p26
  let p137 := minus p135 p136
  let p138 := prodP p137 p34
  let p139 := prodP p39 p26
  let p140 := prodP p114 p18
  let p141 := minus p139 p140
  let p142 := prodP (pc (2)) p141
  let p143 := prodP p142 p33
  let p144 := prodP p143 p52
  let p145 := plus p138 p144
  let p146 := prodP p96 p18
  let p147 := sqP p39
  let p148 := minus p146 p147
  let p149 := prodP p148 p60
  let p150 := plus p145 p149
  let p151 := prodP (pc (0)) p26
  let p152 := prodP (pc (2)) (pc (1))
  let p153 := prodP p152 p39
  let p154 := minus p151 p153
  let p155 := prodP (pc (2)) p154
  let p156 := prodP p155 p33
  let p157 := prodP p156 p79
  let p158 := plus p150 p157
  let p159 := prodP (pc (0)) p39
  let p160 := prodP p114 p26
  let p161 := minus p159 p160
  let p162 := prodP (pc (2)) p161
  let p163 := prodP p162 p52
  let p164 := prodP p163 p79
  let p165 := plus p158 p164
  let p166 := prodP p96 (pc (1))
  let p167 := sqP (pc (0))
  let p168 := minus p166 p167
  let p169 := prodP p168 p93
  let p170 := plus p165 p169
  let p171 := minus p133 p170
  let p172 := sqP p171
  let p173 := prodP (pc (4)) p132
  let p174 := prodP p173 p170
  let p175 := minus p172 p174
  p175

theorem projectP21010 (k : Nat) (w : Five) :
    Projected k w P2 ⟨true,false,true,false⟩ 16 (packetP21010 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP210100 k w x y).at3 X Y 1=0 := by
    simp [eP210100,Conic.at3] <;> grind
  have h1 : (eP210101 k w x y).at3 X Y 1=0 := by
    simp [eP210101,Conic.at3] <;> grind
  have h2 : (eP210102 k w x y).at3 X Y 1=0 := by
    simp [eP210102,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (0)) (tc x y (1))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tm b2 (tx x y)
  have b4 := tm (tc x y (-8*(k:Int)^2)) b3
  have b5 := tm b4 (ty x y)
  have b6 := tm (tc x y (24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b7 := tq (ty x y)
  have b8 := tm b6 b7
  have b9 := ta b5 b8
  have b10 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b11 := tm b7 (ty x y)
  have b12 := tm b10 b11
  have b13 := ta b9 b12
  have b14 := tm (tc x y (8*(k:Int)^2)) b3
  have b15 := tm b14 (ty x y)
  have b16 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b2
  have b17 := tm b16 b7
  have b18 := ta b15 b17
  have b19 := ta b13 b18
  have b20 := tm b1 b19
  have b21 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b22 := tm b21 (ty x y)
  have b23 := tm (tc x y (12*(w.center:Int))) b7
  have b24 := ta b22 b23
  have b25 := tm (tc x y (8*(k:Int))) (tx x y)
  have b26 := tm b25 (ty x y)
  have b27 := ta b24 b26
  have b28 := tq b27
  have b29 := ts b20 b28
  have b30 := tm (tc x y (4*(k:Int))) b2
  have b31 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b32 := tm b31 (ty x y)
  have b33 := ta b30 b32
  have b34 := tq b33
  have b35 := tm b29 b34
  have b36 := tm (tc x y (4*(k:Int))) (tx x y)
  have b37 := tm b36 (ty x y)
  have b38 := ta b30 b37
  have b39 := tm (tc x y (-4*(k:Int))) b2
  have b40 := ta b38 b39
  have b41 := tm b40 b27
  have b42 := ta (tc x y (2)) (tc x y (0))
  have b43 := tm (tc x y (2)) b42
  have b44 := tm b43 b19
  have b45 := ts b41 b44
  have b46 := tm (tc x y (2)) b45
  have b47 := tm b46 b33
  have b48 := tm (tc x y (-12*(k:Int))) (tx x y)
  have b49 := tm b48 (ty x y)
  have b50 := ta b30 b49
  have b51 := tm (tc x y (-12*(w.center:Int))) b7
  have b52 := ta b50 b51
  have b53 := tm b47 b52
  have b54 := ta b35 b53
  have b55 := ta (tc x y (0)) (tc x y (0))
  have b56 := tm (tc x y (4)) b55
  have b57 := tm b56 b19
  have b58 := tq b40
  have b59 := ts b57 b58
  have b60 := tq b52
  have b61 := tm b59 b60
  have b62 := ta b54 b61
  have b63 := tm b42 b27
  have b64 := tm (tc x y (2)) b0
  have b65 := tm b64 b40
  have b66 := ts b63 b65
  have b67 := tm (tc x y (2)) b66
  have b68 := tm b67 b33
  have b69 := tq b2
  have b70 := tm (tc x y (4*(k:Int)^2)) b69
  have b71 := tm (tc x y (-16*(k:Int)^2)) b3
  have b72 := tm b71 (ty x y)
  have b73 := ta b70 b72
  have b74 := tm (tc x y (24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) b2
  have b75 := tm b74 b7
  have b76 := ta b73 b75
  have b77 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b78 := tm b77 b11
  have b79 := ta b76 b78
  have b80 := tm b68 b79
  have b81 := ta b62 b80
  have b82 := tm b42 b40
  have b83 := tm (tc x y (2)) b55
  have b84 := tm b83 b27
  have b85 := ts b82 b84
  have b86 := tm (tc x y (2)) b85
  have b87 := tm b86 b52
  have b88 := tm b87 b79
  have b89 := ta b81 b88
  have b90 := tm b56 b0
  have b91 := tq b42
  have b92 := ts b90 b91
  have b93 := tq b79
  have b94 := tm b92 b93
  have b95 := ta b89 b94
  have b96 := tm (tc x y (4)) (tc x y (0))
  have b97 := tm b96 b13
  have b98 := tq b24
  have b99 := ts b97 b98
  have b100 := tm b99 b34
  have b101 := tm b38 b24
  have b102 := tm (tc x y (2)) (tc x y (2))
  have b103 := tm b102 b13
  have b104 := ts b101 b103
  have b105 := tm (tc x y (2)) b104
  have b106 := tm b105 b33
  have b107 := tm b106 b52
  have b108 := ta b100 b107
  have b109 := tq b38
  have b110 := ts b97 b109
  have b111 := tm b110 b60
  have b112 := ta b108 b111
  have b113 := tm (tc x y (2)) b24
  have b114 := tm (tc x y (2)) (tc x y (0))
  have b115 := tm b114 b38
  have b116 := ts b113 b115
  have b117 := tm (tc x y (2)) b116
  have b118 := tm b117 b33
  have b119 := tm b118 b79
  have b120 := ta b112 b119
  have b121 := tm (tc x y (2)) b38
  have b122 := tm b114 b24
  have b123 := ts b121 b122
  have b124 := tm (tc x y (2)) b123
  have b125 := tm b124 b52
  have b126 := tm b125 b79
  have b127 := ta b120 b126
  have b128 := tm b96 (tc x y (0))
  have b129 := tq (tc x y (2))
  have b130 := ts b128 b129
  have b131 := tm b130 b93
  have b132 := ta b127 b131
  have b133 := ts b95 b132
  have b134 := tm (tc x y (4)) (tc x y (1))
  have b135 := tm b134 b18
  have b136 := tq b26
  have b137 := ts b135 b136
  have b138 := tm b137 b34
  have b139 := tm b39 b26
  have b140 := tm b114 b18
  have b141 := ts b139 b140
  have b142 := tm (tc x y (2)) b141
  have b143 := tm b142 b33
  have b144 := tm b143 b52
  have b145 := ta b138 b144
  have b146 := tm b96 b18
  have b147 := tq b39
  have b148 := ts b146 b147
  have b149 := tm b148 b60
  have b150 := ta b145 b149
  have b151 := tm (tc x y (0)) b26
  have b152 := tm (tc x y (2)) (tc x y (1))
  have b153 := tm b152 b39
  have b154 := ts b151 b153
  have b155 := tm (tc x y (2)) b154
  have b156 := tm b155 b33
  have b157 := tm b156 b79
  have b158 := ta b150 b157
  have b159 := tm (tc x y (0)) b39
  have b160 := tm b114 b26
  have b161 := ts b159 b160
  have b162 := tm (tc x y (2)) b161
  have b163 := tm b162 b52
  have b164 := tm b163 b79
  have b165 := ta b158 b164
  have b166 := tm b96 (tc x y (1))
  have b167 := tq (tc x y (0))
  have b168 := ts b166 b167
  have b169 := tm b168 b93
  have b170 := ta b165 b169
  have b171 := ts b133 b170
  have b172 := tq b171
  have b173 := tm (tc x y (4)) b132
  have b174 := tm b173 b170
  have b175 := ts b172 b174
  rw [← root]
  exact b175
#print axioms projectP21010

end Gate66
