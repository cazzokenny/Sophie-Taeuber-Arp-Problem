import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP300010 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (-2),
    (0),
    (((4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    ((((4*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 20*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP300011 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (0),
    (-1),
    ((-4*(k:Int))*(x^2)),
    (((-4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y)),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP300012 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((8*(k:Int))*x)*y),
    ((((-4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetP30001 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (0)) (pc (-1))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := sqP p2
  let p4 := prodP (pc (4*(k:Int)^2)) p3
  let p5 := prodP p2 px
  let p6 := prodP (pc (-8*(k:Int)^2)) p5
  let p7 := prodP p6 py
  let p8 := plus p4 p7
  let p9 := prodP (pc (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 20*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p10 := sqP py
  let p11 := prodP p9 p10
  let p12 := plus p8 p11
  let p13 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p14 := prodP p10 py
  let p15 := prodP p13 p14
  let p16 := plus p12 p15
  let p17 := prodP (pc (-4*(k:Int)^2)) p3
  let p18 := prodP (pc (8*(k:Int)^2)) p5
  let p19 := prodP p18 py
  let p20 := plus p17 p19
  let p21 := prodP (pc (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p2
  let p22 := prodP p21 p10
  let p23 := plus p20 p22
  let p24 := plus p16 p23
  let p25 := prodP p1 p24
  let p26 := prodP (pc (4*(k:Int))) p2
  let p27 := prodP (pc (-16*(k:Int))) px
  let p28 := prodP p27 py
  let p29 := plus p26 p28
  let p30 := prodP (pc (-12*(w.center:Int))) p10
  let p31 := plus p29 p30
  let p32 := prodP (pc (-4*(k:Int))) p2
  let p33 := prodP (pc (8*(k:Int))) px
  let p34 := prodP p33 py
  let p35 := plus p32 p34
  let p36 := plus p31 p35
  let p37 := sqP p36
  let p38 := minus p25 p37
  let p39 := sqP p34
  let p40 := prodP p38 p39
  let p41 := prodP (pc (-4*(k:Int))) px
  let p42 := prodP p41 py
  let p43 := plus p26 p42
  let p44 := plus p43 p32
  let p45 := prodP p44 p36
  let p46 := plus (pc (-2)) (pc (0))
  let p47 := prodP (pc (2)) p46
  let p48 := prodP p47 p24
  let p49 := minus p45 p48
  let p50 := prodP (pc (2)) p49
  let p51 := prodP p50 p34
  let p52 := prodP (pc (12*(w.center:Int))) p10
  let p53 := plus p35 p52
  let p54 := prodP p51 p53
  let p55 := plus p40 p54
  let p56 := plus (pc (0)) (pc (0))
  let p57 := prodP (pc (4)) p56
  let p58 := prodP p57 p24
  let p59 := sqP p44
  let p60 := minus p58 p59
  let p61 := sqP p53
  let p62 := prodP p60 p61
  let p63 := plus p55 p62
  let p64 := prodP p46 p36
  let p65 := prodP (pc (2)) p0
  let p66 := prodP p65 p44
  let p67 := minus p64 p66
  let p68 := prodP (pc (2)) p67
  let p69 := prodP p68 p34
  let p70 := prodP (pc (24*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) p2
  let p71 := prodP p70 p10
  let p72 := plus p20 p71
  let p73 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p74 := prodP p73 p14
  let p75 := plus p72 p74
  let p76 := prodP p69 p75
  let p77 := plus p63 p76
  let p78 := prodP p46 p44
  let p79 := prodP (pc (2)) p56
  let p80 := prodP p79 p36
  let p81 := minus p78 p80
  let p82 := prodP (pc (2)) p81
  let p83 := prodP p82 p53
  let p84 := prodP p83 p75
  let p85 := plus p77 p84
  let p86 := prodP p57 p0
  let p87 := sqP p46
  let p88 := minus p86 p87
  let p89 := sqP p75
  let p90 := prodP p88 p89
  let p91 := plus p85 p90
  let p92 := prodP (pc (4)) (pc (0))
  let p93 := prodP p92 p16
  let p94 := sqP p31
  let p95 := minus p93 p94
  let p96 := prodP p95 p39
  let p97 := prodP p43 p31
  let p98 := prodP (pc (2)) (pc (-2))
  let p99 := prodP p98 p16
  let p100 := minus p97 p99
  let p101 := prodP (pc (2)) p100
  let p102 := prodP p101 p34
  let p103 := prodP p102 p53
  let p104 := plus p96 p103
  let p105 := sqP p43
  let p106 := minus p93 p105
  let p107 := prodP p106 p61
  let p108 := plus p104 p107
  let p109 := prodP (pc (-2)) p31
  let p110 := prodP (pc (2)) (pc (0))
  let p111 := prodP p110 p43
  let p112 := minus p109 p111
  let p113 := prodP (pc (2)) p112
  let p114 := prodP p113 p34
  let p115 := prodP p114 p75
  let p116 := plus p108 p115
  let p117 := prodP (pc (-2)) p43
  let p118 := prodP p110 p31
  let p119 := minus p117 p118
  let p120 := prodP (pc (2)) p119
  let p121 := prodP p120 p53
  let p122 := prodP p121 p75
  let p123 := plus p116 p122
  let p124 := prodP p92 (pc (0))
  let p125 := sqP (pc (-2))
  let p126 := minus p124 p125
  let p127 := prodP p126 p89
  let p128 := plus p123 p127
  let p129 := minus p91 p128
  let p130 := prodP (pc (4)) (pc (-1))
  let p131 := prodP p130 p23
  let p132 := sqP p35
  let p133 := minus p131 p132
  let p134 := prodP p133 p39
  let p135 := prodP p32 p35
  let p136 := prodP p110 p23
  let p137 := minus p135 p136
  let p138 := prodP (pc (2)) p137
  let p139 := prodP p138 p34
  let p140 := prodP p139 p53
  let p141 := plus p134 p140
  let p142 := prodP p92 p23
  let p143 := sqP p32
  let p144 := minus p142 p143
  let p145 := prodP p144 p61
  let p146 := plus p141 p145
  let p147 := prodP (pc (0)) p35
  let p148 := prodP (pc (2)) (pc (-1))
  let p149 := prodP p148 p32
  let p150 := minus p147 p149
  let p151 := prodP (pc (2)) p150
  let p152 := prodP p151 p34
  let p153 := prodP p152 p75
  let p154 := plus p146 p153
  let p155 := prodP (pc (0)) p32
  let p156 := prodP p110 p35
  let p157 := minus p155 p156
  let p158 := prodP (pc (2)) p157
  let p159 := prodP p158 p53
  let p160 := prodP p159 p75
  let p161 := plus p154 p160
  let p162 := prodP p92 (pc (-1))
  let p163 := sqP (pc (0))
  let p164 := minus p162 p163
  let p165 := prodP p164 p89
  let p166 := plus p161 p165
  let p167 := minus p129 p166
  let p168 := sqP p167
  let p169 := prodP (pc (4)) p128
  let p170 := prodP p169 p166
  let p171 := minus p168 p170
  p171

theorem projectP30001 (k : Nat) (w : Five) :
    Projected k w P3 ⟨false,false,false,true⟩ 16 (packetP30001 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP300010 k w x y).at3 X Y 1=0 := by
    simp [eP300010,Conic.at3] <;> grind
  have h1 : (eP300011 k w x y).at3 X Y 1=0 := by
    simp [eP300011,Conic.at3] <;> grind
  have h2 : (eP300012 k w x y).at3 X Y 1=0 := by
    simp [eP300012,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (0)) (tc x y (-1))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tq b2
  have b4 := tm (tc x y (4*(k:Int)^2)) b3
  have b5 := tm b2 (tx x y)
  have b6 := tm (tc x y (-8*(k:Int)^2)) b5
  have b7 := tm b6 (ty x y)
  have b8 := ta b4 b7
  have b9 := tm (tc x y (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 20*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b10 := tq (ty x y)
  have b11 := tm b9 b10
  have b12 := ta b8 b11
  have b13 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b14 := tm b10 (ty x y)
  have b15 := tm b13 b14
  have b16 := ta b12 b15
  have b17 := tm (tc x y (-4*(k:Int)^2)) b3
  have b18 := tm (tc x y (8*(k:Int)^2)) b5
  have b19 := tm b18 (ty x y)
  have b20 := ta b17 b19
  have b21 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b2
  have b22 := tm b21 b10
  have b23 := ta b20 b22
  have b24 := ta b16 b23
  have b25 := tm b1 b24
  have b26 := tm (tc x y (4*(k:Int))) b2
  have b27 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b28 := tm b27 (ty x y)
  have b29 := ta b26 b28
  have b30 := tm (tc x y (-12*(w.center:Int))) b10
  have b31 := ta b29 b30
  have b32 := tm (tc x y (-4*(k:Int))) b2
  have b33 := tm (tc x y (8*(k:Int))) (tx x y)
  have b34 := tm b33 (ty x y)
  have b35 := ta b32 b34
  have b36 := ta b31 b35
  have b37 := tq b36
  have b38 := ts b25 b37
  have b39 := tq b34
  have b40 := tm b38 b39
  have b41 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b42 := tm b41 (ty x y)
  have b43 := ta b26 b42
  have b44 := ta b43 b32
  have b45 := tm b44 b36
  have b46 := ta (tc x y (-2)) (tc x y (0))
  have b47 := tm (tc x y (2)) b46
  have b48 := tm b47 b24
  have b49 := ts b45 b48
  have b50 := tm (tc x y (2)) b49
  have b51 := tm b50 b34
  have b52 := tm (tc x y (12*(w.center:Int))) b10
  have b53 := ta b35 b52
  have b54 := tm b51 b53
  have b55 := ta b40 b54
  have b56 := ta (tc x y (0)) (tc x y (0))
  have b57 := tm (tc x y (4)) b56
  have b58 := tm b57 b24
  have b59 := tq b44
  have b60 := ts b58 b59
  have b61 := tq b53
  have b62 := tm b60 b61
  have b63 := ta b55 b62
  have b64 := tm b46 b36
  have b65 := tm (tc x y (2)) b0
  have b66 := tm b65 b44
  have b67 := ts b64 b66
  have b68 := tm (tc x y (2)) b67
  have b69 := tm b68 b34
  have b70 := tm (tc x y (24*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) b2
  have b71 := tm b70 b10
  have b72 := ta b20 b71
  have b73 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b74 := tm b73 b14
  have b75 := ta b72 b74
  have b76 := tm b69 b75
  have b77 := ta b63 b76
  have b78 := tm b46 b44
  have b79 := tm (tc x y (2)) b56
  have b80 := tm b79 b36
  have b81 := ts b78 b80
  have b82 := tm (tc x y (2)) b81
  have b83 := tm b82 b53
  have b84 := tm b83 b75
  have b85 := ta b77 b84
  have b86 := tm b57 b0
  have b87 := tq b46
  have b88 := ts b86 b87
  have b89 := tq b75
  have b90 := tm b88 b89
  have b91 := ta b85 b90
  have b92 := tm (tc x y (4)) (tc x y (0))
  have b93 := tm b92 b16
  have b94 := tq b31
  have b95 := ts b93 b94
  have b96 := tm b95 b39
  have b97 := tm b43 b31
  have b98 := tm (tc x y (2)) (tc x y (-2))
  have b99 := tm b98 b16
  have b100 := ts b97 b99
  have b101 := tm (tc x y (2)) b100
  have b102 := tm b101 b34
  have b103 := tm b102 b53
  have b104 := ta b96 b103
  have b105 := tq b43
  have b106 := ts b93 b105
  have b107 := tm b106 b61
  have b108 := ta b104 b107
  have b109 := tm (tc x y (-2)) b31
  have b110 := tm (tc x y (2)) (tc x y (0))
  have b111 := tm b110 b43
  have b112 := ts b109 b111
  have b113 := tm (tc x y (2)) b112
  have b114 := tm b113 b34
  have b115 := tm b114 b75
  have b116 := ta b108 b115
  have b117 := tm (tc x y (-2)) b43
  have b118 := tm b110 b31
  have b119 := ts b117 b118
  have b120 := tm (tc x y (2)) b119
  have b121 := tm b120 b53
  have b122 := tm b121 b75
  have b123 := ta b116 b122
  have b124 := tm b92 (tc x y (0))
  have b125 := tq (tc x y (-2))
  have b126 := ts b124 b125
  have b127 := tm b126 b89
  have b128 := ta b123 b127
  have b129 := ts b91 b128
  have b130 := tm (tc x y (4)) (tc x y (-1))
  have b131 := tm b130 b23
  have b132 := tq b35
  have b133 := ts b131 b132
  have b134 := tm b133 b39
  have b135 := tm b32 b35
  have b136 := tm b110 b23
  have b137 := ts b135 b136
  have b138 := tm (tc x y (2)) b137
  have b139 := tm b138 b34
  have b140 := tm b139 b53
  have b141 := ta b134 b140
  have b142 := tm b92 b23
  have b143 := tq b32
  have b144 := ts b142 b143
  have b145 := tm b144 b61
  have b146 := ta b141 b145
  have b147 := tm (tc x y (0)) b35
  have b148 := tm (tc x y (2)) (tc x y (-1))
  have b149 := tm b148 b32
  have b150 := ts b147 b149
  have b151 := tm (tc x y (2)) b150
  have b152 := tm b151 b34
  have b153 := tm b152 b75
  have b154 := ta b146 b153
  have b155 := tm (tc x y (0)) b32
  have b156 := tm b110 b35
  have b157 := ts b155 b156
  have b158 := tm (tc x y (2)) b157
  have b159 := tm b158 b53
  have b160 := tm b159 b75
  have b161 := ta b154 b160
  have b162 := tm b92 (tc x y (-1))
  have b163 := tq (tc x y (0))
  have b164 := ts b162 b163
  have b165 := tm b164 b89
  have b166 := ta b161 b165
  have b167 := ts b129 b166
  have b168 := tq b167
  have b169 := tm (tc x y (4)) b128
  have b170 := tm b169 b166
  have b171 := ts b168 b170
  rw [← root]
  exact b171
#print axioms projectP30001

end Gate66
