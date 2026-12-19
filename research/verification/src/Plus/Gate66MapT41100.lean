import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT411000 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((-4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((-24*(w.center:Int))*(y^2))),
    ((((-12*(k:Int))*(x^2))+(((24*(k:Int))*x)*y))+((24*(w.center:Int))*(y^2))),
    (((((-18*(k:Int)^2)*((x^2)^2))+(((32*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2 + 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+((-72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT411001 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((4*(k:Int))*x)*y),
    ((((8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y))+((-24*(w.center:Int))*(y^2))),
    (((((12*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT411002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((0)*(y^2)),
    ((((-12*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((24*(w.center:Int))*(y^2))),
    (((((-16*(k:Int)^2)*((x^2)^2))+(((24*(k:Int)^2)*((x^2)*x))*y))+(((48*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT411003 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT41100 (k : Nat) (w : Five) : Packet :=
  let p0 := prodP (pc (4*(k:Int))) px
  let p1 := prodP p0 py
  let p2 := sqP px
  let p3 := prodP (pc (-12*(k:Int))) p2
  let p4 := prodP (pc (24*(k:Int))) px
  let p5 := prodP p4 py
  let p6 := plus p3 p5
  let p7 := sqP py
  let p8 := prodP (pc (24*(w.center:Int))) p7
  let p9 := plus p6 p8
  let p10 := prodP p1 p9
  let p11 := prodP (pc (8*(k:Int))) p2
  let p12 := prodP (pc (-8*(k:Int))) px
  let p13 := prodP p12 py
  let p14 := plus p11 p13
  let p15 := prodP (pc (-24*(w.center:Int))) p7
  let p16 := plus p14 p15
  let p17 := prodP (pc (-4*(k:Int))) p2
  let p18 := prodP (pc (8*(k:Int))) px
  let p19 := prodP p18 py
  let p20 := plus p17 p19
  let p21 := plus p20 p15
  let p22 := minus p16 p21
  let p23 := prodP p22 p16
  let p24 := plus p10 p23
  let p25 := plus p3 p19
  let p26 := plus p25 p8
  let p27 := prodP p9 p26
  let p28 := minus p24 p27
  let p29 := sqP p2
  let p30 := prodP (pc (-18*(k:Int)^2)) p29
  let p31 := prodP p2 px
  let p32 := prodP (pc (32*(k:Int)^2)) p31
  let p33 := prodP p32 py
  let p34 := plus p30 p33
  let p35 := prodP (pc (24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2 + 48*(k:Int)*(w.top:Int))) p2
  let p36 := prodP p35 p7
  let p37 := plus p34 p36
  let p38 := sqP p7
  let p39 := prodP (pc (-72*(w.center:Int)^2)) p38
  let p40 := plus p37 p39
  let p41 := prodP (pc (2)) p40
  let p42 := minus p28 p41
  let p43 := prodP (pc (0)) p7
  let p44 := prodP p43 p40
  let p45 := minus p26 p1
  let p46 := prodP (pc (12*(k:Int)^2)) p29
  let p47 := prodP (pc (-16*(k:Int)^2)) p31
  let p48 := prodP p47 py
  let p49 := plus p46 p48
  let p50 := prodP (pc (-24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) p2
  let p51 := prodP p50 p7
  let p52 := plus p49 p51
  let p53 := prodP (pc (48*(w.center:Int)*(k:Int))) px
  let p54 := prodP p7 py
  let p55 := prodP p53 p54
  let p56 := plus p52 p55
  let p57 := prodP p45 p56
  let p58 := plus p44 p57
  let p59 := prodP (pc (-16*(k:Int)^2)) p29
  let p60 := prodP (pc (24*(k:Int)^2)) p31
  let p61 := prodP p60 py
  let p62 := plus p59 p61
  let p63 := prodP (pc (48*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 48*(k:Int)*(w.top:Int))) p2
  let p64 := prodP p63 p7
  let p65 := plus p62 p64
  let p66 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p67 := prodP p66 p54
  let p68 := plus p65 p67
  let p69 := prodP p16 p68
  let p70 := minus p58 p69
  let p71 := prodP p42 p70
  let p72 := prodP p1 p40
  let p73 := prodP p22 p56
  let p74 := plus p72 p73
  let p75 := prodP p9 p68
  let p76 := minus p74 p75
  let p77 := prodP p43 p9
  let p78 := prodP p45 p16
  let p79 := plus p77 p78
  let p80 := prodP p16 p26
  let p81 := minus p79 p80
  let p82 := prodP (pc (2)) p56
  let p83 := minus p81 p82
  let p84 := prodP p76 p83
  let p85 := minus p71 p84
  let p86 := sqP p85
  let p87 := prodP (pc (-1)) p86
  let p88 := prodP (pc (0)) p85
  let p89 := prodP p43 p21
  let p90 := prodP p45 p1
  let p91 := plus p89 p90
  let p92 := prodP p16 p43
  let p93 := minus p91 p92
  let p94 := prodP (pc (2)) p68
  let p95 := plus p93 p94
  let p96 := prodP p76 p95
  let p97 := prodP p1 p21
  let p98 := prodP p22 p1
  let p99 := plus p97 p98
  let p100 := prodP p9 p43
  let p101 := minus p99 p100
  let p102 := plus p101 p82
  let p103 := prodP p102 p70
  let p104 := minus p96 p103
  let p105 := prodP p88 p104
  let p106 := plus p87 p105
  let p107 := sqP p104
  let p108 := prodP (pc (1)) p107
  let p109 := plus p106 p108
  let p110 := prodP (pc (-2*(k:Int))) p2
  let p111 := plus p110 p1
  let p112 := prodP (pc (-12*(w.center:Int))) p7
  let p113 := plus p111 p112
  let p114 := prodP p113 p85
  let p115 := prodP p19 p104
  let p116 := plus p114 p115
  let p117 := prodP (pc (-(k:Int)^2)) p29
  let p118 := prodP (pc (4*(k:Int)^2)) p31
  let p119 := prodP p118 py
  let p120 := plus p117 p119
  let p121 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p2
  let p122 := prodP p121 p7
  let p123 := plus p120 p122
  let p124 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p125 := prodP p124 p54
  let p126 := plus p123 p125
  let p127 := prodP (pc (-36*(w.center:Int)^2)) p38
  let p128 := plus p126 p127
  let p129 := prodP p102 p83
  let p130 := prodP p42 p95
  let p131 := minus p129 p130
  let p132 := prodP p128 p131
  let p133 := plus p116 p132
  let p134 := prodP p133 p131
  let p135 := plus p109 p134
  p135

theorem projectT41100 (k : Nat) (w : Five) :
    Projected k w T4 ⟨true,true,false,false⟩ 20 (packetT41100 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT411000 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eT411000,Line.at3] <;> grind
  have h1 : (eT411001 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eT411001,Line.at3] <;> grind
  have h2 : (eT411002 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eT411002,Line.at3] <;> grind
  have h3 : (eT411003 k w x y).at3 X Y 1=0 := by
    simp [eT411003,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tm (tc x y (4*(k:Int))) (tx x y)
  have b1 := tm b0 (ty x y)
  have b2 := tq (tx x y)
  have b3 := tm (tc x y (-12*(k:Int))) b2
  have b4 := tm (tc x y (24*(k:Int))) (tx x y)
  have b5 := tm b4 (ty x y)
  have b6 := ta b3 b5
  have b7 := tq (ty x y)
  have b8 := tm (tc x y (24*(w.center:Int))) b7
  have b9 := ta b6 b8
  have b10 := tm b1 b9
  have b11 := tm (tc x y (8*(k:Int))) b2
  have b12 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b13 := tm b12 (ty x y)
  have b14 := ta b11 b13
  have b15 := tm (tc x y (-24*(w.center:Int))) b7
  have b16 := ta b14 b15
  have b17 := tm (tc x y (-4*(k:Int))) b2
  have b18 := tm (tc x y (8*(k:Int))) (tx x y)
  have b19 := tm b18 (ty x y)
  have b20 := ta b17 b19
  have b21 := ta b20 b15
  have b22 := ts b16 b21
  have b23 := tm b22 b16
  have b24 := ta b10 b23
  have b25 := ta b3 b19
  have b26 := ta b25 b8
  have b27 := tm b9 b26
  have b28 := ts b24 b27
  have b29 := tq b2
  have b30 := tm (tc x y (-18*(k:Int)^2)) b29
  have b31 := tm b2 (tx x y)
  have b32 := tm (tc x y (32*(k:Int)^2)) b31
  have b33 := tm b32 (ty x y)
  have b34 := ta b30 b33
  have b35 := tm (tc x y (24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2 + 48*(k:Int)*(w.top:Int))) b2
  have b36 := tm b35 b7
  have b37 := ta b34 b36
  have b38 := tq b7
  have b39 := tm (tc x y (-72*(w.center:Int)^2)) b38
  have b40 := ta b37 b39
  have b41 := tm (tc x y (2)) b40
  have b42 := ts b28 b41
  have b43 := tm (tc x y (0)) b7
  have b44 := tm b43 b40
  have b45 := ts b26 b1
  have b46 := tm (tc x y (12*(k:Int)^2)) b29
  have b47 := tm (tc x y (-16*(k:Int)^2)) b31
  have b48 := tm b47 (ty x y)
  have b49 := ta b46 b48
  have b50 := tm (tc x y (-24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) b2
  have b51 := tm b50 b7
  have b52 := ta b49 b51
  have b53 := tm (tc x y (48*(w.center:Int)*(k:Int))) (tx x y)
  have b54 := tm b7 (ty x y)
  have b55 := tm b53 b54
  have b56 := ta b52 b55
  have b57 := tm b45 b56
  have b58 := ta b44 b57
  have b59 := tm (tc x y (-16*(k:Int)^2)) b29
  have b60 := tm (tc x y (24*(k:Int)^2)) b31
  have b61 := tm b60 (ty x y)
  have b62 := ta b59 b61
  have b63 := tm (tc x y (48*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 48*(k:Int)*(w.top:Int))) b2
  have b64 := tm b63 b7
  have b65 := ta b62 b64
  have b66 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b67 := tm b66 b54
  have b68 := ta b65 b67
  have b69 := tm b16 b68
  have b70 := ts b58 b69
  have b71 := tm b42 b70
  have b72 := tm b1 b40
  have b73 := tm b22 b56
  have b74 := ta b72 b73
  have b75 := tm b9 b68
  have b76 := ts b74 b75
  have b77 := tm b43 b9
  have b78 := tm b45 b16
  have b79 := ta b77 b78
  have b80 := tm b16 b26
  have b81 := ts b79 b80
  have b82 := tm (tc x y (2)) b56
  have b83 := ts b81 b82
  have b84 := tm b76 b83
  have b85 := ts b71 b84
  have b86 := tq b85
  have b87 := tm (tc x y (-1)) b86
  have b88 := tm (tc x y (0)) b85
  have b89 := tm b43 b21
  have b90 := tm b45 b1
  have b91 := ta b89 b90
  have b92 := tm b16 b43
  have b93 := ts b91 b92
  have b94 := tm (tc x y (2)) b68
  have b95 := ta b93 b94
  have b96 := tm b76 b95
  have b97 := tm b1 b21
  have b98 := tm b22 b1
  have b99 := ta b97 b98
  have b100 := tm b9 b43
  have b101 := ts b99 b100
  have b102 := ta b101 b82
  have b103 := tm b102 b70
  have b104 := ts b96 b103
  have b105 := tm b88 b104
  have b106 := ta b87 b105
  have b107 := tq b104
  have b108 := tm (tc x y (1)) b107
  have b109 := ta b106 b108
  have b110 := tm (tc x y (-2*(k:Int))) b2
  have b111 := ta b110 b1
  have b112 := tm (tc x y (-12*(w.center:Int))) b7
  have b113 := ta b111 b112
  have b114 := tm b113 b85
  have b115 := tm b19 b104
  have b116 := ta b114 b115
  have b117 := tm (tc x y (-(k:Int)^2)) b29
  have b118 := tm (tc x y (4*(k:Int)^2)) b31
  have b119 := tm b118 (ty x y)
  have b120 := ta b117 b119
  have b121 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b2
  have b122 := tm b121 b7
  have b123 := ta b120 b122
  have b124 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b125 := tm b124 b54
  have b126 := ta b123 b125
  have b127 := tm (tc x y (-36*(w.center:Int)^2)) b38
  have b128 := ta b126 b127
  have b129 := tm b102 b83
  have b130 := tm b42 b95
  have b131 := ts b129 b130
  have b132 := tm b128 b131
  have b133 := ta b116 b132
  have b134 := tm b133 b131
  have b135 := ta b109 b134
  rw [← root]
  exact b135
#print axioms projectT41100

end Gate66
