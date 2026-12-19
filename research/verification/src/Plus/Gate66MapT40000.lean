import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT400000 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y))+((24*(w.center:Int))*(y^2))),
    (((-16*(k:Int))*x)*y),
    ((((((2*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)*(x^2))*(y^2)))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT400001 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((-4*(k:Int))*(x^2)),
    ((((-2*(k:Int))*(x^2))+(((12*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT400002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((12*(k:Int))*(x^2))+(((-24*(k:Int))*x)*y))+((-24*(w.center:Int))*(y^2))),
    ((((16*(k:Int)^2)*((x^2)^2))+(((-32*(k:Int)^2)*((x^2)*x))*y))+(((48*(w.bottom:Int)*(k:Int) - 8*(k:Int)^2 - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eT400003 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (0),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT40000 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-4*(k:Int))) p0
  let p2 := prodP (pc (-16*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := prodP p1 p3
  let p5 := prodP (pc (-2*(k:Int))) p0
  let p6 := prodP (pc (12*(k:Int))) px
  let p7 := prodP p6 py
  let p8 := plus p5 p7
  let p9 := sqP py
  let p10 := prodP (pc (12*(w.center:Int))) p9
  let p11 := plus p8 p10
  let p12 := prodP (pc (4*(k:Int))) p0
  let p13 := prodP (pc (-8*(k:Int))) px
  let p14 := prodP p13 py
  let p15 := plus p12 p14
  let p16 := prodP (pc (24*(w.center:Int))) p9
  let p17 := plus p15 p16
  let p18 := minus p11 p17
  let p19 := prodP p18 p11
  let p20 := plus p4 p19
  let p21 := prodP (pc (12*(k:Int))) p0
  let p22 := prodP (pc (-24*(k:Int))) px
  let p23 := prodP p22 py
  let p24 := plus p21 p23
  let p25 := prodP (pc (-24*(w.center:Int))) p9
  let p26 := plus p24 p25
  let p27 := prodP p3 p26
  let p28 := minus p20 p27
  let p29 := sqP p0
  let p30 := prodP (pc (2*(k:Int)^2)) p29
  let p31 := prodP p0 px
  let p32 := prodP (pc (-8*(k:Int)^2)) p31
  let p33 := prodP p32 py
  let p34 := plus p30 p33
  let p35 := prodP (pc (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)) p0
  let p36 := prodP p35 p9
  let p37 := plus p34 p36
  let p38 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p39 := prodP p9 py
  let p40 := prodP p38 p39
  let p41 := plus p37 p40
  let p42 := sqP p9
  let p43 := prodP (pc (72*(w.center:Int)^2)) p42
  let p44 := plus p41 p43
  let p45 := prodP (pc (-2)) p44
  let p46 := minus p28 p45
  let p47 := prodP (pc (8*(k:Int))) p0
  let p48 := plus p47 p14
  let p49 := prodP p48 p44
  let p50 := minus p26 p1
  let p51 := prodP (pc (-4*(k:Int)^2)) p29
  let p52 := prodP (pc (8*(k:Int)^2)) p31
  let p53 := prodP p52 py
  let p54 := plus p51 p53
  let p55 := prodP (pc (-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p0
  let p56 := prodP p55 p9
  let p57 := plus p54 p56
  let p58 := prodP p50 p57
  let p59 := plus p49 p58
  let p60 := prodP (pc (16*(k:Int)^2)) p29
  let p61 := prodP (pc (-32*(k:Int)^2)) p31
  let p62 := prodP p61 py
  let p63 := plus p60 p62
  let p64 := prodP (pc (48*(w.bottom:Int)*(k:Int) - 8*(k:Int)^2 - 48*(k:Int)*(w.top:Int))) p0
  let p65 := prodP p64 p9
  let p66 := plus p63 p65
  let p67 := prodP p11 p66
  let p68 := minus p59 p67
  let p69 := prodP p46 p68
  let p70 := prodP p1 p44
  let p71 := prodP p18 p57
  let p72 := plus p70 p71
  let p73 := prodP p3 p66
  let p74 := minus p72 p73
  let p75 := prodP p48 p3
  let p76 := prodP p50 p11
  let p77 := plus p75 p76
  let p78 := prodP p11 p26
  let p79 := minus p77 p78
  let p80 := prodP (pc (-2)) p57
  let p81 := minus p79 p80
  let p82 := prodP p74 p81
  let p83 := minus p69 p82
  let p84 := sqP p83
  let p85 := prodP (pc (-1)) p84
  let p86 := prodP (pc (0)) p83
  let p87 := prodP p48 p17
  let p88 := prodP p50 p1
  let p89 := plus p87 p88
  let p90 := prodP p11 p48
  let p91 := minus p89 p90
  let p92 := prodP (pc (-2)) p66
  let p93 := plus p91 p92
  let p94 := prodP p74 p93
  let p95 := prodP p1 p17
  let p96 := prodP p18 p1
  let p97 := plus p95 p96
  let p98 := prodP p3 p48
  let p99 := minus p97 p98
  let p100 := plus p99 p80
  let p101 := prodP p100 p68
  let p102 := minus p94 p101
  let p103 := prodP p86 p102
  let p104 := plus p85 p103
  let p105 := sqP p102
  let p106 := prodP (pc (0)) p105
  let p107 := plus p104 p106
  let p108 := prodP (pc (4*(k:Int))) px
  let p109 := prodP p108 py
  let p110 := plus p5 p109
  let p111 := prodP (pc (-12*(w.center:Int))) p9
  let p112 := plus p110 p111
  let p113 := prodP p112 p83
  let p114 := prodP (pc (8*(k:Int))) px
  let p115 := prodP p114 py
  let p116 := prodP p115 p102
  let p117 := plus p113 p116
  let p118 := prodP (pc (-(k:Int)^2)) p29
  let p119 := prodP (pc (4*(k:Int)^2)) p31
  let p120 := prodP p119 py
  let p121 := plus p118 p120
  let p122 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p123 := prodP p122 p9
  let p124 := plus p121 p123
  let p125 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p126 := prodP p125 p39
  let p127 := plus p124 p126
  let p128 := prodP (pc (-36*(w.center:Int)^2)) p42
  let p129 := plus p127 p128
  let p130 := prodP p100 p81
  let p131 := prodP p46 p93
  let p132 := minus p130 p131
  let p133 := prodP p129 p132
  let p134 := plus p117 p133
  let p135 := prodP p134 p132
  let p136 := plus p107 p135
  p136

theorem projectT40000 (k : Nat) (w : Five) :
    Projected k w T4 ⟨false,false,false,false⟩ 20 (packetT40000 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT400000 k w x y).at3 X Y 1*1=(-2)*X^2 := by
    simp [eT400000,Line.at3] <;> grind
  have h1 : (eT400001 k w x y).at3 X Y 1*1=(-2)*X*Y := by
    simp [eT400001,Line.at3] <;> grind
  have h2 : (eT400002 k w x y).at3 X Y 1*1=(-2)*Y^2 := by
    simp [eT400002,Line.at3] <;> grind
  have h3 : (eT400003 k w x y).at3 X Y 1=0 := by
    simp [eT400003,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-4*(k:Int))) b0
  have b2 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := tm b1 b3
  have b5 := tm (tc x y (-2*(k:Int))) b0
  have b6 := tm (tc x y (12*(k:Int))) (tx x y)
  have b7 := tm b6 (ty x y)
  have b8 := ta b5 b7
  have b9 := tq (ty x y)
  have b10 := tm (tc x y (12*(w.center:Int))) b9
  have b11 := ta b8 b10
  have b12 := tm (tc x y (4*(k:Int))) b0
  have b13 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b14 := tm b13 (ty x y)
  have b15 := ta b12 b14
  have b16 := tm (tc x y (24*(w.center:Int))) b9
  have b17 := ta b15 b16
  have b18 := ts b11 b17
  have b19 := tm b18 b11
  have b20 := ta b4 b19
  have b21 := tm (tc x y (12*(k:Int))) b0
  have b22 := tm (tc x y (-24*(k:Int))) (tx x y)
  have b23 := tm b22 (ty x y)
  have b24 := ta b21 b23
  have b25 := tm (tc x y (-24*(w.center:Int))) b9
  have b26 := ta b24 b25
  have b27 := tm b3 b26
  have b28 := ts b20 b27
  have b29 := tq b0
  have b30 := tm (tc x y (2*(k:Int)^2)) b29
  have b31 := tm b0 (tx x y)
  have b32 := tm (tc x y (-8*(k:Int)^2)) b31
  have b33 := tm b32 (ty x y)
  have b34 := ta b30 b33
  have b35 := tm (tc x y (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)) b0
  have b36 := tm b35 b9
  have b37 := ta b34 b36
  have b38 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b39 := tm b9 (ty x y)
  have b40 := tm b38 b39
  have b41 := ta b37 b40
  have b42 := tq b9
  have b43 := tm (tc x y (72*(w.center:Int)^2)) b42
  have b44 := ta b41 b43
  have b45 := tm (tc x y (-2)) b44
  have b46 := ts b28 b45
  have b47 := tm (tc x y (8*(k:Int))) b0
  have b48 := ta b47 b14
  have b49 := tm b48 b44
  have b50 := ts b26 b1
  have b51 := tm (tc x y (-4*(k:Int)^2)) b29
  have b52 := tm (tc x y (8*(k:Int)^2)) b31
  have b53 := tm b52 (ty x y)
  have b54 := ta b51 b53
  have b55 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b0
  have b56 := tm b55 b9
  have b57 := ta b54 b56
  have b58 := tm b50 b57
  have b59 := ta b49 b58
  have b60 := tm (tc x y (16*(k:Int)^2)) b29
  have b61 := tm (tc x y (-32*(k:Int)^2)) b31
  have b62 := tm b61 (ty x y)
  have b63 := ta b60 b62
  have b64 := tm (tc x y (48*(w.bottom:Int)*(k:Int) - 8*(k:Int)^2 - 48*(k:Int)*(w.top:Int))) b0
  have b65 := tm b64 b9
  have b66 := ta b63 b65
  have b67 := tm b11 b66
  have b68 := ts b59 b67
  have b69 := tm b46 b68
  have b70 := tm b1 b44
  have b71 := tm b18 b57
  have b72 := ta b70 b71
  have b73 := tm b3 b66
  have b74 := ts b72 b73
  have b75 := tm b48 b3
  have b76 := tm b50 b11
  have b77 := ta b75 b76
  have b78 := tm b11 b26
  have b79 := ts b77 b78
  have b80 := tm (tc x y (-2)) b57
  have b81 := ts b79 b80
  have b82 := tm b74 b81
  have b83 := ts b69 b82
  have b84 := tq b83
  have b85 := tm (tc x y (-1)) b84
  have b86 := tm (tc x y (0)) b83
  have b87 := tm b48 b17
  have b88 := tm b50 b1
  have b89 := ta b87 b88
  have b90 := tm b11 b48
  have b91 := ts b89 b90
  have b92 := tm (tc x y (-2)) b66
  have b93 := ta b91 b92
  have b94 := tm b74 b93
  have b95 := tm b1 b17
  have b96 := tm b18 b1
  have b97 := ta b95 b96
  have b98 := tm b3 b48
  have b99 := ts b97 b98
  have b100 := ta b99 b80
  have b101 := tm b100 b68
  have b102 := ts b94 b101
  have b103 := tm b86 b102
  have b104 := ta b85 b103
  have b105 := tq b102
  have b106 := tm (tc x y (0)) b105
  have b107 := ta b104 b106
  have b108 := tm (tc x y (4*(k:Int))) (tx x y)
  have b109 := tm b108 (ty x y)
  have b110 := ta b5 b109
  have b111 := tm (tc x y (-12*(w.center:Int))) b9
  have b112 := ta b110 b111
  have b113 := tm b112 b83
  have b114 := tm (tc x y (8*(k:Int))) (tx x y)
  have b115 := tm b114 (ty x y)
  have b116 := tm b115 b102
  have b117 := ta b113 b116
  have b118 := tm (tc x y (-(k:Int)^2)) b29
  have b119 := tm (tc x y (4*(k:Int)^2)) b31
  have b120 := tm b119 (ty x y)
  have b121 := ta b118 b120
  have b122 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b123 := tm b122 b9
  have b124 := ta b121 b123
  have b125 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b126 := tm b125 b39
  have b127 := ta b124 b126
  have b128 := tm (tc x y (-36*(w.center:Int)^2)) b42
  have b129 := ta b127 b128
  have b130 := tm b100 b81
  have b131 := tm b46 b93
  have b132 := ts b130 b131
  have b133 := tm b129 b132
  have b134 := ta b117 b133
  have b135 := tm b134 b132
  have b136 := ta b107 b135
  rw [← root]
  exact b136
#print axioms projectT40000

end Gate66
