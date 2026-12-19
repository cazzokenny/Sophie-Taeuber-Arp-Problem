import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP311100 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(1),
    (0),
    (0),
    ((((-4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    ((0)*(y^2)),
    ((((((8*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.center:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eP311101 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (0),
    (-1),
    ((4*(k:Int))*(x^2)),
    (((-8*(k:Int))*x)*y),
    ((((-8*(k:Int)^2)*((x^2)*x))*y)+(((24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP311102 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((-4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((-8*(k:Int))*x)*y),
    ((((((-8*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.center:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetP31110 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (0)) (pc (-1))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := prodP p2 px
  let p4 := prodP (pc (8*(k:Int)^2)) p3
  let p5 := prodP p4 py
  let p6 := prodP (pc (-24*(w.center:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p2
  let p7 := sqP py
  let p8 := prodP p6 p7
  let p9 := plus p5 p8
  let p10 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p11 := prodP p7 py
  let p12 := prodP p10 p11
  let p13 := plus p9 p12
  let p14 := sqP p7
  let p15 := prodP (pc (36*(w.center:Int)^2)) p14
  let p16 := plus p13 p15
  let p17 := prodP (pc (-8*(k:Int)^2)) p3
  let p18 := prodP p17 py
  let p19 := prodP (pc (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p20 := prodP p19 p7
  let p21 := plus p18 p20
  let p22 := plus p16 p21
  let p23 := prodP p1 p22
  let p24 := prodP (pc (0)) p7
  let p25 := prodP (pc (-8*(k:Int))) px
  let p26 := prodP p25 py
  let p27 := plus p24 p26
  let p28 := sqP p27
  let p29 := minus p23 p28
  let p30 := prodP (pc (-4*(k:Int))) p2
  let p31 := plus p30 p26
  let p32 := prodP (pc (12*(w.center:Int))) p7
  let p33 := plus p31 p32
  let p34 := sqP p33
  let p35 := prodP p29 p34
  let p36 := prodP (pc (-4*(k:Int))) px
  let p37 := prodP p36 py
  let p38 := plus p30 p37
  let p39 := plus p38 p32
  let p40 := prodP (pc (4*(k:Int))) p2
  let p41 := plus p39 p40
  let p42 := prodP p41 p27
  let p43 := plus (pc (0)) (pc (0))
  let p44 := prodP (pc (2)) p43
  let p45 := prodP p44 p22
  let p46 := minus p42 p45
  let p47 := prodP (pc (2)) p46
  let p48 := prodP p47 p33
  let p49 := prodP p48 p26
  let p50 := plus p35 p49
  let p51 := plus (pc (1)) (pc (0))
  let p52 := prodP (pc (4)) p51
  let p53 := prodP p52 p22
  let p54 := sqP p41
  let p55 := minus p53 p54
  let p56 := sqP p26
  let p57 := prodP p55 p56
  let p58 := plus p50 p57
  let p59 := prodP p43 p27
  let p60 := prodP (pc (2)) p0
  let p61 := prodP p60 p41
  let p62 := minus p59 p61
  let p63 := prodP (pc (2)) p62
  let p64 := prodP p63 p33
  let p65 := prodP (pc (-24*(w.center:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) p2
  let p66 := prodP p65 p7
  let p67 := plus p18 p66
  let p68 := plus p67 p12
  let p69 := plus p68 p15
  let p70 := prodP p64 p69
  let p71 := plus p58 p70
  let p72 := prodP p43 p41
  let p73 := prodP (pc (2)) p51
  let p74 := prodP p73 p27
  let p75 := minus p72 p74
  let p76 := prodP (pc (2)) p75
  let p77 := prodP p76 p26
  let p78 := prodP p77 p69
  let p79 := plus p71 p78
  let p80 := prodP p52 p0
  let p81 := sqP p43
  let p82 := minus p80 p81
  let p83 := sqP p69
  let p84 := prodP p82 p83
  let p85 := plus p79 p84
  let p86 := prodP (pc (4)) (pc (0))
  let p87 := prodP p86 p16
  let p88 := sqP p24
  let p89 := minus p87 p88
  let p90 := prodP p89 p34
  let p91 := prodP p39 p24
  let p92 := prodP (pc (2)) (pc (0))
  let p93 := prodP p92 p16
  let p94 := minus p91 p93
  let p95 := prodP (pc (2)) p94
  let p96 := prodP p95 p33
  let p97 := prodP p96 p26
  let p98 := plus p90 p97
  let p99 := prodP (pc (4)) (pc (1))
  let p100 := prodP p99 p16
  let p101 := sqP p39
  let p102 := minus p100 p101
  let p103 := prodP p102 p56
  let p104 := plus p98 p103
  let p105 := prodP (pc (0)) p24
  let p106 := prodP p92 p39
  let p107 := minus p105 p106
  let p108 := prodP (pc (2)) p107
  let p109 := prodP p108 p33
  let p110 := prodP p109 p69
  let p111 := plus p104 p110
  let p112 := prodP (pc (0)) p39
  let p113 := prodP (pc (2)) (pc (1))
  let p114 := prodP p113 p24
  let p115 := minus p112 p114
  let p116 := prodP (pc (2)) p115
  let p117 := prodP p116 p26
  let p118 := prodP p117 p69
  let p119 := plus p111 p118
  let p120 := prodP p99 (pc (0))
  let p121 := sqP (pc (0))
  let p122 := minus p120 p121
  let p123 := prodP p122 p83
  let p124 := plus p119 p123
  let p125 := minus p85 p124
  let p126 := prodP (pc (4)) (pc (-1))
  let p127 := prodP p126 p21
  let p128 := minus p127 p56
  let p129 := prodP p128 p34
  let p130 := prodP p40 p26
  let p131 := prodP p92 p21
  let p132 := minus p130 p131
  let p133 := prodP (pc (2)) p132
  let p134 := prodP p133 p33
  let p135 := prodP p134 p26
  let p136 := plus p129 p135
  let p137 := prodP p86 p21
  let p138 := sqP p40
  let p139 := minus p137 p138
  let p140 := prodP p139 p56
  let p141 := plus p136 p140
  let p142 := prodP (pc (0)) p26
  let p143 := prodP (pc (2)) (pc (-1))
  let p144 := prodP p143 p40
  let p145 := minus p142 p144
  let p146 := prodP (pc (2)) p145
  let p147 := prodP p146 p33
  let p148 := prodP p147 p69
  let p149 := plus p141 p148
  let p150 := prodP (pc (0)) p40
  let p151 := prodP p92 p26
  let p152 := minus p150 p151
  let p153 := prodP (pc (2)) p152
  let p154 := prodP p153 p26
  let p155 := prodP p154 p69
  let p156 := plus p149 p155
  let p157 := prodP p86 (pc (-1))
  let p158 := minus p157 p121
  let p159 := prodP p158 p83
  let p160 := plus p156 p159
  let p161 := minus p125 p160
  let p162 := sqP p161
  let p163 := prodP (pc (4)) p124
  let p164 := prodP p163 p160
  let p165 := minus p162 p164
  p165

theorem projectP31110 (k : Nat) (w : Five) :
    Projected k w P3 ⟨true,true,true,false⟩ 16 (packetP31110 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP311100 k w x y).at3 X Y 1=0 := by
    simp [eP311100,Conic.at3] <;> grind
  have h1 : (eP311101 k w x y).at3 X Y 1=0 := by
    simp [eP311101,Conic.at3] <;> grind
  have h2 : (eP311102 k w x y).at3 X Y 1=0 := by
    simp [eP311102,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (0)) (tc x y (-1))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tm b2 (tx x y)
  have b4 := tm (tc x y (8*(k:Int)^2)) b3
  have b5 := tm b4 (ty x y)
  have b6 := tm (tc x y (-24*(w.center:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b2
  have b7 := tq (ty x y)
  have b8 := tm b6 b7
  have b9 := ta b5 b8
  have b10 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b11 := tm b7 (ty x y)
  have b12 := tm b10 b11
  have b13 := ta b9 b12
  have b14 := tq b7
  have b15 := tm (tc x y (36*(w.center:Int)^2)) b14
  have b16 := ta b13 b15
  have b17 := tm (tc x y (-8*(k:Int)^2)) b3
  have b18 := tm b17 (ty x y)
  have b19 := tm (tc x y (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b20 := tm b19 b7
  have b21 := ta b18 b20
  have b22 := ta b16 b21
  have b23 := tm b1 b22
  have b24 := tm (tc x y (0)) b7
  have b25 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b26 := tm b25 (ty x y)
  have b27 := ta b24 b26
  have b28 := tq b27
  have b29 := ts b23 b28
  have b30 := tm (tc x y (-4*(k:Int))) b2
  have b31 := ta b30 b26
  have b32 := tm (tc x y (12*(w.center:Int))) b7
  have b33 := ta b31 b32
  have b34 := tq b33
  have b35 := tm b29 b34
  have b36 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b37 := tm b36 (ty x y)
  have b38 := ta b30 b37
  have b39 := ta b38 b32
  have b40 := tm (tc x y (4*(k:Int))) b2
  have b41 := ta b39 b40
  have b42 := tm b41 b27
  have b43 := ta (tc x y (0)) (tc x y (0))
  have b44 := tm (tc x y (2)) b43
  have b45 := tm b44 b22
  have b46 := ts b42 b45
  have b47 := tm (tc x y (2)) b46
  have b48 := tm b47 b33
  have b49 := tm b48 b26
  have b50 := ta b35 b49
  have b51 := ta (tc x y (1)) (tc x y (0))
  have b52 := tm (tc x y (4)) b51
  have b53 := tm b52 b22
  have b54 := tq b41
  have b55 := ts b53 b54
  have b56 := tq b26
  have b57 := tm b55 b56
  have b58 := ta b50 b57
  have b59 := tm b43 b27
  have b60 := tm (tc x y (2)) b0
  have b61 := tm b60 b41
  have b62 := ts b59 b61
  have b63 := tm (tc x y (2)) b62
  have b64 := tm b63 b33
  have b65 := tm (tc x y (-24*(w.center:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) b2
  have b66 := tm b65 b7
  have b67 := ta b18 b66
  have b68 := ta b67 b12
  have b69 := ta b68 b15
  have b70 := tm b64 b69
  have b71 := ta b58 b70
  have b72 := tm b43 b41
  have b73 := tm (tc x y (2)) b51
  have b74 := tm b73 b27
  have b75 := ts b72 b74
  have b76 := tm (tc x y (2)) b75
  have b77 := tm b76 b26
  have b78 := tm b77 b69
  have b79 := ta b71 b78
  have b80 := tm b52 b0
  have b81 := tq b43
  have b82 := ts b80 b81
  have b83 := tq b69
  have b84 := tm b82 b83
  have b85 := ta b79 b84
  have b86 := tm (tc x y (4)) (tc x y (0))
  have b87 := tm b86 b16
  have b88 := tq b24
  have b89 := ts b87 b88
  have b90 := tm b89 b34
  have b91 := tm b39 b24
  have b92 := tm (tc x y (2)) (tc x y (0))
  have b93 := tm b92 b16
  have b94 := ts b91 b93
  have b95 := tm (tc x y (2)) b94
  have b96 := tm b95 b33
  have b97 := tm b96 b26
  have b98 := ta b90 b97
  have b99 := tm (tc x y (4)) (tc x y (1))
  have b100 := tm b99 b16
  have b101 := tq b39
  have b102 := ts b100 b101
  have b103 := tm b102 b56
  have b104 := ta b98 b103
  have b105 := tm (tc x y (0)) b24
  have b106 := tm b92 b39
  have b107 := ts b105 b106
  have b108 := tm (tc x y (2)) b107
  have b109 := tm b108 b33
  have b110 := tm b109 b69
  have b111 := ta b104 b110
  have b112 := tm (tc x y (0)) b39
  have b113 := tm (tc x y (2)) (tc x y (1))
  have b114 := tm b113 b24
  have b115 := ts b112 b114
  have b116 := tm (tc x y (2)) b115
  have b117 := tm b116 b26
  have b118 := tm b117 b69
  have b119 := ta b111 b118
  have b120 := tm b99 (tc x y (0))
  have b121 := tq (tc x y (0))
  have b122 := ts b120 b121
  have b123 := tm b122 b83
  have b124 := ta b119 b123
  have b125 := ts b85 b124
  have b126 := tm (tc x y (4)) (tc x y (-1))
  have b127 := tm b126 b21
  have b128 := ts b127 b56
  have b129 := tm b128 b34
  have b130 := tm b40 b26
  have b131 := tm b92 b21
  have b132 := ts b130 b131
  have b133 := tm (tc x y (2)) b132
  have b134 := tm b133 b33
  have b135 := tm b134 b26
  have b136 := ta b129 b135
  have b137 := tm b86 b21
  have b138 := tq b40
  have b139 := ts b137 b138
  have b140 := tm b139 b56
  have b141 := ta b136 b140
  have b142 := tm (tc x y (0)) b26
  have b143 := tm (tc x y (2)) (tc x y (-1))
  have b144 := tm b143 b40
  have b145 := ts b142 b144
  have b146 := tm (tc x y (2)) b145
  have b147 := tm b146 b33
  have b148 := tm b147 b69
  have b149 := ta b141 b148
  have b150 := tm (tc x y (0)) b40
  have b151 := tm b92 b26
  have b152 := ts b150 b151
  have b153 := tm (tc x y (2)) b152
  have b154 := tm b153 b26
  have b155 := tm b154 b69
  have b156 := ta b149 b155
  have b157 := tm b86 (tc x y (-1))
  have b158 := ts b157 b121
  have b159 := tm b158 b83
  have b160 := ta b156 b159
  have b161 := ts b125 b160
  have b162 := tq b161
  have b163 := tm (tc x y (4)) b124
  have b164 := tm b163 b160
  have b165 := ts b162 b164
  rw [← root]
  exact b165
#print axioms projectP31110

end Gate66
