import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT110010 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (-2),
    (0),
    (((4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    ((((2*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-12*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 20*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT110011 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (0),
    (-1),
    ((-4*(k:Int))*(x^2)),
    (((-4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y)),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT110012 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((2*(k:Int))*(x^2))+(((-12*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-12*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.bottom:Int)*(k:Int) - 4*(k:Int)^2 - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetT11001 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (0)) (pc (-1))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := sqP p2
  let p4 := prodP (pc (4*(k:Int)^2)) p3
  let p5 := prodP p2 px
  let p6 := prodP (pc (-12*(k:Int)^2)) p5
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
  let p26 := prodP (pc (2*(k:Int))) p2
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
  let p39 := prodP (pc (4*(k:Int))) p2
  let p40 := prodP (pc (-8*(k:Int))) px
  let p41 := prodP p40 py
  let p42 := plus p39 p41
  let p43 := sqP p42
  let p44 := prodP p38 p43
  let p45 := prodP (pc (-4*(k:Int))) px
  let p46 := prodP p45 py
  let p47 := plus p39 p46
  let p48 := plus p47 p32
  let p49 := prodP p48 p36
  let p50 := plus (pc (-2)) (pc (0))
  let p51 := prodP (pc (2)) p50
  let p52 := prodP p51 p24
  let p53 := minus p49 p52
  let p54 := prodP (pc (2)) p53
  let p55 := prodP p54 p42
  let p56 := prodP (pc (-12*(k:Int))) px
  let p57 := prodP p56 py
  let p58 := plus p26 p57
  let p59 := plus p58 p30
  let p60 := prodP p55 p59
  let p61 := plus p44 p60
  let p62 := plus (pc (0)) (pc (0))
  let p63 := prodP (pc (4)) p62
  let p64 := prodP p63 p24
  let p65 := sqP p48
  let p66 := minus p64 p65
  let p67 := sqP p59
  let p68 := prodP p66 p67
  let p69 := plus p61 p68
  let p70 := prodP p50 p36
  let p71 := prodP (pc (2)) p0
  let p72 := prodP p71 p48
  let p73 := minus p70 p72
  let p74 := prodP (pc (2)) p73
  let p75 := prodP p74 p42
  let p76 := prodP (pc (24*(w.bottom:Int)*(k:Int) - 4*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) p2
  let p77 := prodP p76 p10
  let p78 := plus p8 p77
  let p79 := plus p78 p15
  let p80 := prodP p75 p79
  let p81 := plus p69 p80
  let p82 := prodP p50 p48
  let p83 := prodP (pc (2)) p62
  let p84 := prodP p83 p36
  let p85 := minus p82 p84
  let p86 := prodP (pc (2)) p85
  let p87 := prodP p86 p59
  let p88 := prodP p87 p79
  let p89 := plus p81 p88
  let p90 := prodP p63 p0
  let p91 := sqP p50
  let p92 := minus p90 p91
  let p93 := sqP p79
  let p94 := prodP p92 p93
  let p95 := plus p89 p94
  let p96 := prodP (pc (4)) (pc (0))
  let p97 := prodP p96 p16
  let p98 := sqP p31
  let p99 := minus p97 p98
  let p100 := prodP p99 p43
  let p101 := prodP p47 p31
  let p102 := prodP (pc (2)) (pc (-2))
  let p103 := prodP p102 p16
  let p104 := minus p101 p103
  let p105 := prodP (pc (2)) p104
  let p106 := prodP p105 p42
  let p107 := prodP p106 p59
  let p108 := plus p100 p107
  let p109 := sqP p47
  let p110 := minus p97 p109
  let p111 := prodP p110 p67
  let p112 := plus p108 p111
  let p113 := prodP (pc (-2)) p31
  let p114 := prodP (pc (2)) (pc (0))
  let p115 := prodP p114 p47
  let p116 := minus p113 p115
  let p117 := prodP (pc (2)) p116
  let p118 := prodP p117 p42
  let p119 := prodP p118 p79
  let p120 := plus p112 p119
  let p121 := prodP (pc (-2)) p47
  let p122 := prodP p114 p31
  let p123 := minus p121 p122
  let p124 := prodP (pc (2)) p123
  let p125 := prodP p124 p59
  let p126 := prodP p125 p79
  let p127 := plus p120 p126
  let p128 := prodP p96 (pc (0))
  let p129 := sqP (pc (-2))
  let p130 := minus p128 p129
  let p131 := prodP p130 p93
  let p132 := plus p127 p131
  let p133 := minus p95 p132
  let p134 := prodP (pc (4)) (pc (-1))
  let p135 := prodP p134 p23
  let p136 := sqP p35
  let p137 := minus p135 p136
  let p138 := prodP p137 p43
  let p139 := prodP p32 p35
  let p140 := prodP p114 p23
  let p141 := minus p139 p140
  let p142 := prodP (pc (2)) p141
  let p143 := prodP p142 p42
  let p144 := prodP p143 p59
  let p145 := plus p138 p144
  let p146 := prodP p96 p23
  let p147 := sqP p32
  let p148 := minus p146 p147
  let p149 := prodP p148 p67
  let p150 := plus p145 p149
  let p151 := prodP (pc (0)) p35
  let p152 := prodP (pc (2)) (pc (-1))
  let p153 := prodP p152 p32
  let p154 := minus p151 p153
  let p155 := prodP (pc (2)) p154
  let p156 := prodP p155 p42
  let p157 := prodP p156 p79
  let p158 := plus p150 p157
  let p159 := prodP (pc (0)) p32
  let p160 := prodP p114 p35
  let p161 := minus p159 p160
  let p162 := prodP (pc (2)) p161
  let p163 := prodP p162 p59
  let p164 := prodP p163 p79
  let p165 := plus p158 p164
  let p166 := prodP p96 (pc (-1))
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

theorem projectT11001 (k : Nat) (w : Five) :
    Projected k w T1 ⟨true,false,false,true⟩ 16 (packetT11001 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT110010 k w x y).at3 X Y 1=0 := by
    simp [eT110010,Conic.at3] <;> grind
  have h1 : (eT110011 k w x y).at3 X Y 1=0 := by
    simp [eT110011,Conic.at3] <;> grind
  have h2 : (eT110012 k w x y).at3 X Y 1=0 := by
    simp [eT110012,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (0)) (tc x y (-1))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tq b2
  have b4 := tm (tc x y (4*(k:Int)^2)) b3
  have b5 := tm b2 (tx x y)
  have b6 := tm (tc x y (-12*(k:Int)^2)) b5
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
  have b26 := tm (tc x y (2*(k:Int))) b2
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
  have b39 := tm (tc x y (4*(k:Int))) b2
  have b40 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b41 := tm b40 (ty x y)
  have b42 := ta b39 b41
  have b43 := tq b42
  have b44 := tm b38 b43
  have b45 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b46 := tm b45 (ty x y)
  have b47 := ta b39 b46
  have b48 := ta b47 b32
  have b49 := tm b48 b36
  have b50 := ta (tc x y (-2)) (tc x y (0))
  have b51 := tm (tc x y (2)) b50
  have b52 := tm b51 b24
  have b53 := ts b49 b52
  have b54 := tm (tc x y (2)) b53
  have b55 := tm b54 b42
  have b56 := tm (tc x y (-12*(k:Int))) (tx x y)
  have b57 := tm b56 (ty x y)
  have b58 := ta b26 b57
  have b59 := ta b58 b30
  have b60 := tm b55 b59
  have b61 := ta b44 b60
  have b62 := ta (tc x y (0)) (tc x y (0))
  have b63 := tm (tc x y (4)) b62
  have b64 := tm b63 b24
  have b65 := tq b48
  have b66 := ts b64 b65
  have b67 := tq b59
  have b68 := tm b66 b67
  have b69 := ta b61 b68
  have b70 := tm b50 b36
  have b71 := tm (tc x y (2)) b0
  have b72 := tm b71 b48
  have b73 := ts b70 b72
  have b74 := tm (tc x y (2)) b73
  have b75 := tm b74 b42
  have b76 := tm (tc x y (24*(w.bottom:Int)*(k:Int) - 4*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) b2
  have b77 := tm b76 b10
  have b78 := ta b8 b77
  have b79 := ta b78 b15
  have b80 := tm b75 b79
  have b81 := ta b69 b80
  have b82 := tm b50 b48
  have b83 := tm (tc x y (2)) b62
  have b84 := tm b83 b36
  have b85 := ts b82 b84
  have b86 := tm (tc x y (2)) b85
  have b87 := tm b86 b59
  have b88 := tm b87 b79
  have b89 := ta b81 b88
  have b90 := tm b63 b0
  have b91 := tq b50
  have b92 := ts b90 b91
  have b93 := tq b79
  have b94 := tm b92 b93
  have b95 := ta b89 b94
  have b96 := tm (tc x y (4)) (tc x y (0))
  have b97 := tm b96 b16
  have b98 := tq b31
  have b99 := ts b97 b98
  have b100 := tm b99 b43
  have b101 := tm b47 b31
  have b102 := tm (tc x y (2)) (tc x y (-2))
  have b103 := tm b102 b16
  have b104 := ts b101 b103
  have b105 := tm (tc x y (2)) b104
  have b106 := tm b105 b42
  have b107 := tm b106 b59
  have b108 := ta b100 b107
  have b109 := tq b47
  have b110 := ts b97 b109
  have b111 := tm b110 b67
  have b112 := ta b108 b111
  have b113 := tm (tc x y (-2)) b31
  have b114 := tm (tc x y (2)) (tc x y (0))
  have b115 := tm b114 b47
  have b116 := ts b113 b115
  have b117 := tm (tc x y (2)) b116
  have b118 := tm b117 b42
  have b119 := tm b118 b79
  have b120 := ta b112 b119
  have b121 := tm (tc x y (-2)) b47
  have b122 := tm b114 b31
  have b123 := ts b121 b122
  have b124 := tm (tc x y (2)) b123
  have b125 := tm b124 b59
  have b126 := tm b125 b79
  have b127 := ta b120 b126
  have b128 := tm b96 (tc x y (0))
  have b129 := tq (tc x y (-2))
  have b130 := ts b128 b129
  have b131 := tm b130 b93
  have b132 := ta b127 b131
  have b133 := ts b95 b132
  have b134 := tm (tc x y (4)) (tc x y (-1))
  have b135 := tm b134 b23
  have b136 := tq b35
  have b137 := ts b135 b136
  have b138 := tm b137 b43
  have b139 := tm b32 b35
  have b140 := tm b114 b23
  have b141 := ts b139 b140
  have b142 := tm (tc x y (2)) b141
  have b143 := tm b142 b42
  have b144 := tm b143 b59
  have b145 := ta b138 b144
  have b146 := tm b96 b23
  have b147 := tq b32
  have b148 := ts b146 b147
  have b149 := tm b148 b67
  have b150 := ta b145 b149
  have b151 := tm (tc x y (0)) b35
  have b152 := tm (tc x y (2)) (tc x y (-1))
  have b153 := tm b152 b32
  have b154 := ts b151 b153
  have b155 := tm (tc x y (2)) b154
  have b156 := tm b155 b42
  have b157 := tm b156 b79
  have b158 := ta b150 b157
  have b159 := tm (tc x y (0)) b32
  have b160 := tm b114 b35
  have b161 := ts b159 b160
  have b162 := tm (tc x y (2)) b161
  have b163 := tm b162 b59
  have b164 := tm b163 b79
  have b165 := ta b158 b164
  have b166 := tm b96 (tc x y (-1))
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
#print axioms projectT11001

end Gate66
