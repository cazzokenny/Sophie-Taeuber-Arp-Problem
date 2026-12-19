import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP210010 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    (((-4*(k:Int))*x)*y),
    (((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((8*(k:Int)^2 - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eP210011 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (-2),
    (-1),
    (((-4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    ((((-4*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) + 8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP210012 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((4*(k:Int))*(x^2)),
    (((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩

def packetP21001 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (1)) (pc (-1))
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
  let p14 := prodP (pc (8*(k:Int)^2)) p5
  let p15 := prodP p14 py
  let p16 := plus p13 p15
  let p17 := prodP (pc (-24*(w.center:Int)*(k:Int) + 8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p2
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
  let p30 := prodP (pc (-4*(k:Int))) p2
  let p31 := prodP (pc (4*(k:Int))) px
  let p32 := prodP p31 py
  let p33 := plus p30 p32
  let p34 := prodP (pc (-12*(w.center:Int))) p10
  let p35 := plus p33 p34
  let p36 := plus p29 p35
  let p37 := sqP p36
  let p38 := minus p25 p37
  let p39 := sqP p26
  let p40 := prodP p38 p39
  let p41 := prodP (pc (-4*(k:Int))) px
  let p42 := prodP p41 py
  let p43 := plus p30 p42
  let p44 := plus p42 p43
  let p45 := prodP p44 p36
  let p46 := plus (pc (0)) (pc (-2))
  let p47 := prodP (pc (2)) p46
  let p48 := prodP p47 p24
  let p49 := minus p45 p48
  let p50 := prodP (pc (2)) p49
  let p51 := prodP p50 p26
  let p52 := prodP p51 p29
  let p53 := plus p40 p52
  let p54 := plus (pc (-1)) (pc (0))
  let p55 := prodP (pc (4)) p54
  let p56 := prodP p55 p24
  let p57 := sqP p44
  let p58 := minus p56 p57
  let p59 := sqP p29
  let p60 := prodP p58 p59
  let p61 := plus p53 p60
  let p62 := prodP p46 p36
  let p63 := prodP (pc (2)) p0
  let p64 := prodP p63 p44
  let p65 := minus p62 p64
  let p66 := prodP (pc (2)) p65
  let p67 := prodP p66 p26
  let p68 := prodP (pc (-8*(k:Int)^2)) p5
  let p69 := prodP p68 py
  let p70 := plus p4 p69
  let p71 := prodP (pc (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p72 := prodP p71 p10
  let p73 := plus p70 p72
  let p74 := prodP p67 p73
  let p75 := plus p61 p74
  let p76 := prodP p46 p44
  let p77 := prodP (pc (2)) p54
  let p78 := prodP p77 p36
  let p79 := minus p76 p78
  let p80 := prodP (pc (2)) p79
  let p81 := prodP p80 p29
  let p82 := prodP p81 p73
  let p83 := plus p75 p82
  let p84 := prodP p55 p0
  let p85 := sqP p46
  let p86 := minus p84 p85
  let p87 := sqP p73
  let p88 := prodP p86 p87
  let p89 := plus p83 p88
  let p90 := prodP (pc (4)) (pc (1))
  let p91 := prodP p90 p12
  let p92 := minus p91 p59
  let p93 := prodP p92 p39
  let p94 := prodP p42 p29
  let p95 := prodP (pc (2)) (pc (0))
  let p96 := prodP p95 p12
  let p97 := minus p94 p96
  let p98 := prodP (pc (2)) p97
  let p99 := prodP p98 p26
  let p100 := prodP p99 p29
  let p101 := plus p93 p100
  let p102 := prodP (pc (4)) (pc (-1))
  let p103 := prodP p102 p12
  let p104 := sqP p42
  let p105 := minus p103 p104
  let p106 := prodP p105 p59
  let p107 := plus p101 p106
  let p108 := prodP (pc (0)) p29
  let p109 := prodP (pc (2)) (pc (1))
  let p110 := prodP p109 p42
  let p111 := minus p108 p110
  let p112 := prodP (pc (2)) p111
  let p113 := prodP p112 p26
  let p114 := prodP p113 p73
  let p115 := plus p107 p114
  let p116 := prodP (pc (0)) p42
  let p117 := prodP (pc (2)) (pc (-1))
  let p118 := prodP p117 p29
  let p119 := minus p116 p118
  let p120 := prodP (pc (2)) p119
  let p121 := prodP p120 p29
  let p122 := prodP p121 p73
  let p123 := plus p115 p122
  let p124 := prodP p102 (pc (1))
  let p125 := sqP (pc (0))
  let p126 := minus p124 p125
  let p127 := prodP p126 p87
  let p128 := plus p123 p127
  let p129 := minus p89 p128
  let p130 := prodP p102 p23
  let p131 := sqP p35
  let p132 := minus p130 p131
  let p133 := prodP p132 p39
  let p134 := prodP p43 p35
  let p135 := prodP (pc (2)) (pc (-2))
  let p136 := prodP p135 p23
  let p137 := minus p134 p136
  let p138 := prodP (pc (2)) p137
  let p139 := prodP p138 p26
  let p140 := prodP p139 p29
  let p141 := plus p133 p140
  let p142 := prodP (pc (4)) (pc (0))
  let p143 := prodP p142 p23
  let p144 := sqP p43
  let p145 := minus p143 p144
  let p146 := prodP p145 p59
  let p147 := plus p141 p146
  let p148 := prodP (pc (-2)) p35
  let p149 := prodP p117 p43
  let p150 := minus p148 p149
  let p151 := prodP (pc (2)) p150
  let p152 := prodP p151 p26
  let p153 := prodP p152 p73
  let p154 := plus p147 p153
  let p155 := prodP (pc (-2)) p43
  let p156 := prodP p95 p35
  let p157 := minus p155 p156
  let p158 := prodP (pc (2)) p157
  let p159 := prodP p158 p29
  let p160 := prodP p159 p73
  let p161 := plus p154 p160
  let p162 := prodP p142 (pc (-1))
  let p163 := sqP (pc (-2))
  let p164 := minus p162 p163
  let p165 := prodP p164 p87
  let p166 := plus p161 p165
  let p167 := minus p129 p166
  let p168 := sqP p167
  let p169 := prodP (pc (4)) p128
  let p170 := prodP p169 p166
  let p171 := minus p168 p170
  p171

theorem projectP21001 (k : Nat) (w : Five) :
    Projected k w P2 ⟨true,false,false,true⟩ 16 (packetP21001 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP210010 k w x y).at3 X Y 1=0 := by
    simp [eP210010,Conic.at3] <;> grind
  have h1 : (eP210011 k w x y).at3 X Y 1=0 := by
    simp [eP210011,Conic.at3] <;> grind
  have h2 : (eP210012 k w x y).at3 X Y 1=0 := by
    simp [eP210012,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (1)) (tc x y (-1))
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
  have b14 := tm (tc x y (8*(k:Int)^2)) b5
  have b15 := tm b14 (ty x y)
  have b16 := ta b13 b15
  have b17 := tm (tc x y (-24*(w.center:Int)*(k:Int) + 8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b2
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
  have b30 := tm (tc x y (-4*(k:Int))) b2
  have b31 := tm (tc x y (4*(k:Int))) (tx x y)
  have b32 := tm b31 (ty x y)
  have b33 := ta b30 b32
  have b34 := tm (tc x y (-12*(w.center:Int))) b10
  have b35 := ta b33 b34
  have b36 := ta b29 b35
  have b37 := tq b36
  have b38 := ts b25 b37
  have b39 := tq b26
  have b40 := tm b38 b39
  have b41 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b42 := tm b41 (ty x y)
  have b43 := ta b30 b42
  have b44 := ta b42 b43
  have b45 := tm b44 b36
  have b46 := ta (tc x y (0)) (tc x y (-2))
  have b47 := tm (tc x y (2)) b46
  have b48 := tm b47 b24
  have b49 := ts b45 b48
  have b50 := tm (tc x y (2)) b49
  have b51 := tm b50 b26
  have b52 := tm b51 b29
  have b53 := ta b40 b52
  have b54 := ta (tc x y (-1)) (tc x y (0))
  have b55 := tm (tc x y (4)) b54
  have b56 := tm b55 b24
  have b57 := tq b44
  have b58 := ts b56 b57
  have b59 := tq b29
  have b60 := tm b58 b59
  have b61 := ta b53 b60
  have b62 := tm b46 b36
  have b63 := tm (tc x y (2)) b0
  have b64 := tm b63 b44
  have b65 := ts b62 b64
  have b66 := tm (tc x y (2)) b65
  have b67 := tm b66 b26
  have b68 := tm (tc x y (-8*(k:Int)^2)) b5
  have b69 := tm b68 (ty x y)
  have b70 := ta b4 b69
  have b71 := tm (tc x y (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b72 := tm b71 b10
  have b73 := ta b70 b72
  have b74 := tm b67 b73
  have b75 := ta b61 b74
  have b76 := tm b46 b44
  have b77 := tm (tc x y (2)) b54
  have b78 := tm b77 b36
  have b79 := ts b76 b78
  have b80 := tm (tc x y (2)) b79
  have b81 := tm b80 b29
  have b82 := tm b81 b73
  have b83 := ta b75 b82
  have b84 := tm b55 b0
  have b85 := tq b46
  have b86 := ts b84 b85
  have b87 := tq b73
  have b88 := tm b86 b87
  have b89 := ta b83 b88
  have b90 := tm (tc x y (4)) (tc x y (1))
  have b91 := tm b90 b12
  have b92 := ts b91 b59
  have b93 := tm b92 b39
  have b94 := tm b42 b29
  have b95 := tm (tc x y (2)) (tc x y (0))
  have b96 := tm b95 b12
  have b97 := ts b94 b96
  have b98 := tm (tc x y (2)) b97
  have b99 := tm b98 b26
  have b100 := tm b99 b29
  have b101 := ta b93 b100
  have b102 := tm (tc x y (4)) (tc x y (-1))
  have b103 := tm b102 b12
  have b104 := tq b42
  have b105 := ts b103 b104
  have b106 := tm b105 b59
  have b107 := ta b101 b106
  have b108 := tm (tc x y (0)) b29
  have b109 := tm (tc x y (2)) (tc x y (1))
  have b110 := tm b109 b42
  have b111 := ts b108 b110
  have b112 := tm (tc x y (2)) b111
  have b113 := tm b112 b26
  have b114 := tm b113 b73
  have b115 := ta b107 b114
  have b116 := tm (tc x y (0)) b42
  have b117 := tm (tc x y (2)) (tc x y (-1))
  have b118 := tm b117 b29
  have b119 := ts b116 b118
  have b120 := tm (tc x y (2)) b119
  have b121 := tm b120 b29
  have b122 := tm b121 b73
  have b123 := ta b115 b122
  have b124 := tm b102 (tc x y (1))
  have b125 := tq (tc x y (0))
  have b126 := ts b124 b125
  have b127 := tm b126 b87
  have b128 := ta b123 b127
  have b129 := ts b89 b128
  have b130 := tm b102 b23
  have b131 := tq b35
  have b132 := ts b130 b131
  have b133 := tm b132 b39
  have b134 := tm b43 b35
  have b135 := tm (tc x y (2)) (tc x y (-2))
  have b136 := tm b135 b23
  have b137 := ts b134 b136
  have b138 := tm (tc x y (2)) b137
  have b139 := tm b138 b26
  have b140 := tm b139 b29
  have b141 := ta b133 b140
  have b142 := tm (tc x y (4)) (tc x y (0))
  have b143 := tm b142 b23
  have b144 := tq b43
  have b145 := ts b143 b144
  have b146 := tm b145 b59
  have b147 := ta b141 b146
  have b148 := tm (tc x y (-2)) b35
  have b149 := tm b117 b43
  have b150 := ts b148 b149
  have b151 := tm (tc x y (2)) b150
  have b152 := tm b151 b26
  have b153 := tm b152 b73
  have b154 := ta b147 b153
  have b155 := tm (tc x y (-2)) b43
  have b156 := tm b95 b35
  have b157 := ts b155 b156
  have b158 := tm (tc x y (2)) b157
  have b159 := tm b158 b29
  have b160 := tm b159 b73
  have b161 := ta b154 b160
  have b162 := tm b142 (tc x y (-1))
  have b163 := tq (tc x y (-2))
  have b164 := ts b162 b163
  have b165 := tm b164 b87
  have b166 := ta b161 b165
  have b167 := ts b129 b166
  have b168 := tq b167
  have b169 := tm (tc x y (4)) b128
  have b170 := tm b169 b166
  have b171 := ts b168 b170
  rw [← root]
  exact b171
#print axioms projectP21001

end Gate66
