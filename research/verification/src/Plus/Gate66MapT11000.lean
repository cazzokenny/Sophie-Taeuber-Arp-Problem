import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT110000 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y))+((24*(w.center:Int))*(y^2))),
    (((-16*(k:Int))*x)*y),
    ((((((2*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)*(x^2))*(y^2)))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT110001 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*x)*y),
    (((4*(k:Int))*x)*y),
    (((-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2))⟩
private def eT110002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((8*(k:Int))*(x^2)),
    (((8*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y)),
    ((((8*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT110003 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (0),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT11000 (k : Nat) (w : Five) : Packet :=
  let p0 := prodP (pc (-4*(k:Int))) px
  let p1 := prodP p0 py
  let p2 := prodP (pc (-16*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := prodP p1 p3
  let p5 := prodP (pc (4*(k:Int))) px
  let p6 := prodP p5 py
  let p7 := sqP px
  let p8 := prodP (pc (4*(k:Int))) p7
  let p9 := prodP (pc (-8*(k:Int))) px
  let p10 := prodP p9 py
  let p11 := plus p8 p10
  let p12 := sqP py
  let p13 := prodP (pc (24*(w.center:Int))) p12
  let p14 := plus p11 p13
  let p15 := minus p6 p14
  let p16 := prodP p15 p6
  let p17 := plus p4 p16
  let p18 := prodP (pc (8*(k:Int))) p7
  let p19 := plus p18 p3
  let p20 := prodP p3 p19
  let p21 := minus p17 p20
  let p22 := sqP p7
  let p23 := prodP (pc (2*(k:Int)^2)) p22
  let p24 := prodP p7 px
  let p25 := prodP (pc (-8*(k:Int)^2)) p24
  let p26 := prodP p25 py
  let p27 := plus p23 p26
  let p28 := prodP (pc (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)) p7
  let p29 := prodP p28 p12
  let p30 := plus p27 p29
  let p31 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p32 := prodP p12 py
  let p33 := prodP p31 p32
  let p34 := plus p30 p33
  let p35 := sqP p12
  let p36 := prodP (pc (72*(w.center:Int)^2)) p35
  let p37 := plus p34 p36
  let p38 := prodP (pc (-2)) p37
  let p39 := minus p21 p38
  let p40 := prodP p18 p37
  let p41 := minus p19 p1
  let p42 := prodP (pc (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) p7
  let p43 := prodP p42 p12
  let p44 := prodP p41 p43
  let p45 := plus p40 p44
  let p46 := prodP (pc (8*(k:Int)^2)) p22
  let p47 := prodP (pc (-16*(k:Int)^2)) p24
  let p48 := prodP p47 py
  let p49 := plus p46 p48
  let p50 := prodP (pc (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p7
  let p51 := prodP p50 p12
  let p52 := plus p49 p51
  let p53 := prodP p6 p52
  let p54 := minus p45 p53
  let p55 := prodP p39 p54
  let p56 := prodP p1 p37
  let p57 := prodP p15 p43
  let p58 := plus p56 p57
  let p59 := prodP p3 p52
  let p60 := minus p58 p59
  let p61 := prodP p18 p3
  let p62 := prodP p41 p6
  let p63 := plus p61 p62
  let p64 := prodP p6 p19
  let p65 := minus p63 p64
  let p66 := prodP (pc (-2)) p43
  let p67 := minus p65 p66
  let p68 := prodP p60 p67
  let p69 := minus p55 p68
  let p70 := sqP p69
  let p71 := prodP (pc (-1)) p70
  let p72 := prodP (pc (0)) p69
  let p73 := prodP p18 p14
  let p74 := prodP p41 p1
  let p75 := plus p73 p74
  let p76 := prodP p6 p18
  let p77 := minus p75 p76
  let p78 := prodP (pc (-2)) p52
  let p79 := plus p77 p78
  let p80 := prodP p60 p79
  let p81 := prodP p1 p14
  let p82 := prodP p15 p1
  let p83 := plus p81 p82
  let p84 := prodP p3 p18
  let p85 := minus p83 p84
  let p86 := plus p85 p66
  let p87 := prodP p86 p54
  let p88 := minus p80 p87
  let p89 := prodP p72 p88
  let p90 := plus p71 p89
  let p91 := sqP p88
  let p92 := prodP (pc (0)) p91
  let p93 := plus p90 p92
  let p94 := prodP (pc (-2*(k:Int))) p7
  let p95 := plus p94 p6
  let p96 := prodP (pc (-12*(w.center:Int))) p12
  let p97 := plus p95 p96
  let p98 := prodP p97 p69
  let p99 := prodP (pc (8*(k:Int))) px
  let p100 := prodP p99 py
  let p101 := prodP p100 p88
  let p102 := plus p98 p101
  let p103 := prodP (pc (-(k:Int)^2)) p22
  let p104 := prodP (pc (4*(k:Int)^2)) p24
  let p105 := prodP p104 py
  let p106 := plus p103 p105
  let p107 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p7
  let p108 := prodP p107 p12
  let p109 := plus p106 p108
  let p110 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p111 := prodP p110 p32
  let p112 := plus p109 p111
  let p113 := prodP (pc (-36*(w.center:Int)^2)) p35
  let p114 := plus p112 p113
  let p115 := prodP p86 p67
  let p116 := prodP p39 p79
  let p117 := minus p115 p116
  let p118 := prodP p114 p117
  let p119 := plus p102 p118
  let p120 := prodP p119 p117
  let p121 := plus p93 p120
  p121

theorem projectT11000 (k : Nat) (w : Five) :
    Projected k w T1 ⟨true,false,false,false⟩ 20 (packetT11000 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT110000 k w x y).at3 X Y 1*1=(-2)*X^2 := by
    simp [eT110000,Line.at3] <;> grind
  have h1 : (eT110001 k w x y).at3 X Y 1*1=(-2)*X*Y := by
    simp [eT110001,Line.at3] <;> grind
  have h2 : (eT110002 k w x y).at3 X Y 1*1=(-2)*Y^2 := by
    simp [eT110002,Line.at3] <;> grind
  have h3 : (eT110003 k w x y).at3 X Y 1=0 := by
    simp [eT110003,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b1 := tm b0 (ty x y)
  have b2 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := tm b1 b3
  have b5 := tm (tc x y (4*(k:Int))) (tx x y)
  have b6 := tm b5 (ty x y)
  have b7 := tq (tx x y)
  have b8 := tm (tc x y (4*(k:Int))) b7
  have b9 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b10 := tm b9 (ty x y)
  have b11 := ta b8 b10
  have b12 := tq (ty x y)
  have b13 := tm (tc x y (24*(w.center:Int))) b12
  have b14 := ta b11 b13
  have b15 := ts b6 b14
  have b16 := tm b15 b6
  have b17 := ta b4 b16
  have b18 := tm (tc x y (8*(k:Int))) b7
  have b19 := ta b18 b3
  have b20 := tm b3 b19
  have b21 := ts b17 b20
  have b22 := tq b7
  have b23 := tm (tc x y (2*(k:Int)^2)) b22
  have b24 := tm b7 (tx x y)
  have b25 := tm (tc x y (-8*(k:Int)^2)) b24
  have b26 := tm b25 (ty x y)
  have b27 := ta b23 b26
  have b28 := tm (tc x y (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)) b7
  have b29 := tm b28 b12
  have b30 := ta b27 b29
  have b31 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b32 := tm b12 (ty x y)
  have b33 := tm b31 b32
  have b34 := ta b30 b33
  have b35 := tq b12
  have b36 := tm (tc x y (72*(w.center:Int)^2)) b35
  have b37 := ta b34 b36
  have b38 := tm (tc x y (-2)) b37
  have b39 := ts b21 b38
  have b40 := tm b18 b37
  have b41 := ts b19 b1
  have b42 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) b7
  have b43 := tm b42 b12
  have b44 := tm b41 b43
  have b45 := ta b40 b44
  have b46 := tm (tc x y (8*(k:Int)^2)) b22
  have b47 := tm (tc x y (-16*(k:Int)^2)) b24
  have b48 := tm b47 (ty x y)
  have b49 := ta b46 b48
  have b50 := tm (tc x y (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b7
  have b51 := tm b50 b12
  have b52 := ta b49 b51
  have b53 := tm b6 b52
  have b54 := ts b45 b53
  have b55 := tm b39 b54
  have b56 := tm b1 b37
  have b57 := tm b15 b43
  have b58 := ta b56 b57
  have b59 := tm b3 b52
  have b60 := ts b58 b59
  have b61 := tm b18 b3
  have b62 := tm b41 b6
  have b63 := ta b61 b62
  have b64 := tm b6 b19
  have b65 := ts b63 b64
  have b66 := tm (tc x y (-2)) b43
  have b67 := ts b65 b66
  have b68 := tm b60 b67
  have b69 := ts b55 b68
  have b70 := tq b69
  have b71 := tm (tc x y (-1)) b70
  have b72 := tm (tc x y (0)) b69
  have b73 := tm b18 b14
  have b74 := tm b41 b1
  have b75 := ta b73 b74
  have b76 := tm b6 b18
  have b77 := ts b75 b76
  have b78 := tm (tc x y (-2)) b52
  have b79 := ta b77 b78
  have b80 := tm b60 b79
  have b81 := tm b1 b14
  have b82 := tm b15 b1
  have b83 := ta b81 b82
  have b84 := tm b3 b18
  have b85 := ts b83 b84
  have b86 := ta b85 b66
  have b87 := tm b86 b54
  have b88 := ts b80 b87
  have b89 := tm b72 b88
  have b90 := ta b71 b89
  have b91 := tq b88
  have b92 := tm (tc x y (0)) b91
  have b93 := ta b90 b92
  have b94 := tm (tc x y (-2*(k:Int))) b7
  have b95 := ta b94 b6
  have b96 := tm (tc x y (-12*(w.center:Int))) b12
  have b97 := ta b95 b96
  have b98 := tm b97 b69
  have b99 := tm (tc x y (8*(k:Int))) (tx x y)
  have b100 := tm b99 (ty x y)
  have b101 := tm b100 b88
  have b102 := ta b98 b101
  have b103 := tm (tc x y (-(k:Int)^2)) b22
  have b104 := tm (tc x y (4*(k:Int)^2)) b24
  have b105 := tm b104 (ty x y)
  have b106 := ta b103 b105
  have b107 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b7
  have b108 := tm b107 b12
  have b109 := ta b106 b108
  have b110 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b111 := tm b110 b32
  have b112 := ta b109 b111
  have b113 := tm (tc x y (-36*(w.center:Int)^2)) b35
  have b114 := ta b112 b113
  have b115 := tm b86 b67
  have b116 := tm b39 b79
  have b117 := ts b115 b116
  have b118 := tm b114 b117
  have b119 := ta b102 b118
  have b120 := tm b119 b117
  have b121 := ta b93 b120
  rw [← root]
  exact b121
#print axioms projectT11000

end Gate66
