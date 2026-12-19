import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT500000 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((4*(k:Int))*(x^2))+(((16*(k:Int))*x)*y))+((-24*(w.center:Int))*(y^2))),
    (((4*(k:Int))*(x^2))+((-24*(w.center:Int))*(y^2))),
    ((((((6*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT500001 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT500002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((16*(k:Int))*x)*y),
    (((-8*(k:Int))*(x^2))+(((8*(k:Int))*x)*y)),
    ((((-8*(k:Int)^2)*((x^2)^2))+(((16*(k:Int)^2)*((x^2)*x))*y))+(((48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 32*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eT500003 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (-2),
    (0),
    (((-2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((4*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT50000 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-4*(k:Int))) p0
  let p2 := prodP (pc (-8*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := prodP (pc (4*(k:Int))) p0
  let p6 := sqP py
  let p7 := prodP (pc (-24*(w.center:Int))) p6
  let p8 := plus p5 p7
  let p9 := prodP p4 p8
  let p10 := prodP (pc (-2*(k:Int))) p0
  let p11 := prodP (pc (4*(k:Int))) px
  let p12 := prodP p11 py
  let p13 := plus p10 p12
  let p14 := prodP (pc (12*(w.center:Int))) p6
  let p15 := plus p13 p14
  let p16 := prodP (pc (16*(k:Int))) px
  let p17 := prodP p16 py
  let p18 := plus p5 p17
  let p19 := plus p18 p7
  let p20 := minus p15 p19
  let p21 := prodP p20 p15
  let p22 := plus p9 p21
  let p23 := prodP (pc (-8*(k:Int))) p0
  let p24 := prodP (pc (8*(k:Int))) px
  let p25 := prodP p24 py
  let p26 := plus p23 p25
  let p27 := prodP p8 p26
  let p28 := minus p22 p27
  let p29 := sqP p0
  let p30 := prodP (pc (6*(k:Int)^2)) p29
  let p31 := prodP p0 px
  let p32 := prodP (pc (-8*(k:Int)^2)) p31
  let p33 := prodP p32 py
  let p34 := plus p30 p33
  let p35 := prodP (pc (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p0
  let p36 := prodP p35 p6
  let p37 := plus p34 p36
  let p38 := prodP (pc (48*(w.center:Int)*(k:Int))) px
  let p39 := prodP p6 py
  let p40 := prodP p38 p39
  let p41 := plus p37 p40
  let p42 := sqP p6
  let p43 := prodP (pc (-72*(w.center:Int)^2)) p42
  let p44 := plus p41 p43
  let p45 := prodP (pc (2)) p44
  let p46 := minus p28 p45
  let p47 := prodP p17 p44
  let p48 := minus p26 p4
  let p49 := prodP (pc (-4*(k:Int)^2)) p29
  let p50 := prodP (pc (8*(k:Int)^2)) p31
  let p51 := prodP p50 py
  let p52 := plus p49 p51
  let p53 := prodP (pc (-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p0
  let p54 := prodP p53 p6
  let p55 := plus p52 p54
  let p56 := prodP p48 p55
  let p57 := plus p47 p56
  let p58 := prodP (pc (-8*(k:Int)^2)) p29
  let p59 := prodP (pc (16*(k:Int)^2)) p31
  let p60 := prodP p59 py
  let p61 := plus p58 p60
  let p62 := prodP (pc (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 32*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) p0
  let p63 := prodP p62 p6
  let p64 := plus p61 p63
  let p65 := prodP p15 p64
  let p66 := minus p57 p65
  let p67 := prodP p46 p66
  let p68 := prodP p4 p44
  let p69 := prodP p20 p55
  let p70 := plus p68 p69
  let p71 := prodP p8 p64
  let p72 := minus p70 p71
  let p73 := prodP p17 p8
  let p74 := prodP p48 p15
  let p75 := plus p73 p74
  let p76 := prodP p15 p26
  let p77 := minus p75 p76
  let p78 := prodP (pc (2)) p55
  let p79 := minus p77 p78
  let p80 := prodP p72 p79
  let p81 := minus p67 p80
  let p82 := sqP p81
  let p83 := prodP (pc (-1)) p82
  let p84 := prodP (pc (-2)) p81
  let p85 := prodP p17 p19
  let p86 := prodP p48 p4
  let p87 := plus p85 p86
  let p88 := prodP p15 p17
  let p89 := minus p87 p88
  let p90 := prodP (pc (2)) p64
  let p91 := plus p89 p90
  let p92 := prodP p72 p91
  let p93 := prodP p4 p19
  let p94 := prodP p20 p4
  let p95 := plus p93 p94
  let p96 := prodP p8 p17
  let p97 := minus p95 p96
  let p98 := plus p97 p78
  let p99 := prodP p98 p66
  let p100 := minus p92 p99
  let p101 := prodP p84 p100
  let p102 := plus p83 p101
  let p103 := sqP p100
  let p104 := prodP (pc (0)) p103
  let p105 := plus p102 p104
  let p106 := prodP (pc (-12*(w.center:Int))) p6
  let p107 := plus p10 p106
  let p108 := prodP p107 p81
  let p109 := prodP p12 p100
  let p110 := plus p108 p109
  let p111 := prodP (pc (-(k:Int)^2)) p29
  let p112 := prodP (pc (4*(k:Int)^2)) p31
  let p113 := prodP p112 py
  let p114 := plus p111 p113
  let p115 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) p0
  let p116 := prodP p115 p6
  let p117 := plus p114 p116
  let p118 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p119 := prodP p118 p39
  let p120 := plus p117 p119
  let p121 := prodP (pc (-36*(w.center:Int)^2)) p42
  let p122 := plus p120 p121
  let p123 := prodP p98 p79
  let p124 := prodP p46 p91
  let p125 := minus p123 p124
  let p126 := prodP p122 p125
  let p127 := plus p110 p126
  let p128 := prodP p127 p125
  let p129 := plus p105 p128
  p129

theorem projectT50000 (k : Nat) (w : Five) :
    Projected k w T5 ⟨false,false,false,false⟩ 20 (packetT50000 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT500000 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eT500000,Line.at3] <;> grind
  have h1 : (eT500001 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eT500001,Line.at3] <;> grind
  have h2 : (eT500002 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eT500002,Line.at3] <;> grind
  have h3 : (eT500003 k w x y).at3 X Y 1=0 := by
    simp [eT500003,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-4*(k:Int))) b0
  have b2 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tm (tc x y (4*(k:Int))) b0
  have b6 := tq (ty x y)
  have b7 := tm (tc x y (-24*(w.center:Int))) b6
  have b8 := ta b5 b7
  have b9 := tm b4 b8
  have b10 := tm (tc x y (-2*(k:Int))) b0
  have b11 := tm (tc x y (4*(k:Int))) (tx x y)
  have b12 := tm b11 (ty x y)
  have b13 := ta b10 b12
  have b14 := tm (tc x y (12*(w.center:Int))) b6
  have b15 := ta b13 b14
  have b16 := tm (tc x y (16*(k:Int))) (tx x y)
  have b17 := tm b16 (ty x y)
  have b18 := ta b5 b17
  have b19 := ta b18 b7
  have b20 := ts b15 b19
  have b21 := tm b20 b15
  have b22 := ta b9 b21
  have b23 := tm (tc x y (-8*(k:Int))) b0
  have b24 := tm (tc x y (8*(k:Int))) (tx x y)
  have b25 := tm b24 (ty x y)
  have b26 := ta b23 b25
  have b27 := tm b8 b26
  have b28 := ts b22 b27
  have b29 := tq b0
  have b30 := tm (tc x y (6*(k:Int)^2)) b29
  have b31 := tm b0 (tx x y)
  have b32 := tm (tc x y (-8*(k:Int)^2)) b31
  have b33 := tm b32 (ty x y)
  have b34 := ta b30 b33
  have b35 := tm (tc x y (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b0
  have b36 := tm b35 b6
  have b37 := ta b34 b36
  have b38 := tm (tc x y (48*(w.center:Int)*(k:Int))) (tx x y)
  have b39 := tm b6 (ty x y)
  have b40 := tm b38 b39
  have b41 := ta b37 b40
  have b42 := tq b6
  have b43 := tm (tc x y (-72*(w.center:Int)^2)) b42
  have b44 := ta b41 b43
  have b45 := tm (tc x y (2)) b44
  have b46 := ts b28 b45
  have b47 := tm b17 b44
  have b48 := ts b26 b4
  have b49 := tm (tc x y (-4*(k:Int)^2)) b29
  have b50 := tm (tc x y (8*(k:Int)^2)) b31
  have b51 := tm b50 (ty x y)
  have b52 := ta b49 b51
  have b53 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b0
  have b54 := tm b53 b6
  have b55 := ta b52 b54
  have b56 := tm b48 b55
  have b57 := ta b47 b56
  have b58 := tm (tc x y (-8*(k:Int)^2)) b29
  have b59 := tm (tc x y (16*(k:Int)^2)) b31
  have b60 := tm b59 (ty x y)
  have b61 := ta b58 b60
  have b62 := tm (tc x y (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 32*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) b0
  have b63 := tm b62 b6
  have b64 := ta b61 b63
  have b65 := tm b15 b64
  have b66 := ts b57 b65
  have b67 := tm b46 b66
  have b68 := tm b4 b44
  have b69 := tm b20 b55
  have b70 := ta b68 b69
  have b71 := tm b8 b64
  have b72 := ts b70 b71
  have b73 := tm b17 b8
  have b74 := tm b48 b15
  have b75 := ta b73 b74
  have b76 := tm b15 b26
  have b77 := ts b75 b76
  have b78 := tm (tc x y (2)) b55
  have b79 := ts b77 b78
  have b80 := tm b72 b79
  have b81 := ts b67 b80
  have b82 := tq b81
  have b83 := tm (tc x y (-1)) b82
  have b84 := tm (tc x y (-2)) b81
  have b85 := tm b17 b19
  have b86 := tm b48 b4
  have b87 := ta b85 b86
  have b88 := tm b15 b17
  have b89 := ts b87 b88
  have b90 := tm (tc x y (2)) b64
  have b91 := ta b89 b90
  have b92 := tm b72 b91
  have b93 := tm b4 b19
  have b94 := tm b20 b4
  have b95 := ta b93 b94
  have b96 := tm b8 b17
  have b97 := ts b95 b96
  have b98 := ta b97 b78
  have b99 := tm b98 b66
  have b100 := ts b92 b99
  have b101 := tm b84 b100
  have b102 := ta b83 b101
  have b103 := tq b100
  have b104 := tm (tc x y (0)) b103
  have b105 := ta b102 b104
  have b106 := tm (tc x y (-12*(w.center:Int))) b6
  have b107 := ta b10 b106
  have b108 := tm b107 b81
  have b109 := tm b12 b100
  have b110 := ta b108 b109
  have b111 := tm (tc x y (-(k:Int)^2)) b29
  have b112 := tm (tc x y (4*(k:Int)^2)) b31
  have b113 := tm b112 (ty x y)
  have b114 := ta b111 b113
  have b115 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) b0
  have b116 := tm b115 b6
  have b117 := ta b114 b116
  have b118 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b119 := tm b118 b39
  have b120 := ta b117 b119
  have b121 := tm (tc x y (-36*(w.center:Int)^2)) b42
  have b122 := ta b120 b121
  have b123 := tm b98 b79
  have b124 := tm b46 b91
  have b125 := ts b123 b124
  have b126 := tm b122 b125
  have b127 := ta b110 b126
  have b128 := tm b127 b125
  have b129 := ta b105 b128
  rw [← root]
  exact b129
#print axioms projectT50000

end Gate66
