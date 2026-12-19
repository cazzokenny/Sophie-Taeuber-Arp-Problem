import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT101110 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y)),
    ((((-4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((-24*(w.center:Int))*(y^2))),
    (((((8*(k:Int)^2)*((x^2)*x))*y)+(((-96*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 96*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT101111 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((8*(k:Int))*(x^2))+(((4*(k:Int))*x)*y)),
    ((((2*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((((-12*(k:Int)^2)*((x^2)*x))*y)+(((48*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT101112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((-8*(k:Int))*(x^2)),
    (((16*(k:Int))*x)*y),
    ((((16*(k:Int)^2)*((x^2)*x))*y)+(((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT101113 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (2),
    (((4*(k:Int))*x)*y),
    ((((2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetT10111 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (8*(k:Int))) p0
  let p2 := prodP (pc (4*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := prodP (pc (-4*(k:Int))) p0
  let p6 := prodP (pc (8*(k:Int))) px
  let p7 := prodP p6 py
  let p8 := plus p5 p7
  let p9 := sqP py
  let p10 := prodP (pc (-24*(w.center:Int))) p9
  let p11 := plus p8 p10
  let p12 := prodP p4 p11
  let p13 := prodP (pc (2*(k:Int))) p0
  let p14 := prodP (pc (-8*(k:Int))) px
  let p15 := prodP p14 py
  let p16 := plus p13 p15
  let p17 := prodP (pc (12*(w.center:Int))) p9
  let p18 := plus p16 p17
  let p19 := prodP (pc (-8*(k:Int))) p0
  let p20 := prodP (pc (-16*(k:Int))) px
  let p21 := prodP p20 py
  let p22 := plus p19 p21
  let p23 := minus p18 p22
  let p24 := prodP p23 p18
  let p25 := plus p12 p24
  let p26 := prodP (pc (16*(k:Int))) px
  let p27 := prodP p26 py
  let p28 := prodP p11 p27
  let p29 := minus p25 p28
  let p30 := prodP p0 px
  let p31 := prodP (pc (8*(k:Int)^2)) p30
  let p32 := prodP p31 py
  let p33 := prodP (pc (-96*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 96*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) p0
  let p34 := prodP p33 p9
  let p35 := plus p32 p34
  let p36 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p37 := prodP p9 py
  let p38 := prodP p36 p37
  let p39 := plus p35 p38
  let p40 := prodP (pc (-2)) p39
  let p41 := minus p29 p40
  let p42 := prodP p19 p39
  let p43 := minus p27 p4
  let p44 := prodP (pc (-12*(k:Int)^2)) p30
  let p45 := prodP p44 py
  let p46 := prodP (pc (48*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p0
  let p47 := prodP p46 p9
  let p48 := plus p45 p47
  let p49 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p50 := prodP p49 p37
  let p51 := plus p48 p50
  let p52 := prodP p43 p51
  let p53 := plus p42 p52
  let p54 := prodP (pc (16*(k:Int)^2)) p30
  let p55 := prodP p54 py
  let p56 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) p0
  let p57 := prodP p56 p9
  let p58 := plus p55 p57
  let p59 := prodP p18 p58
  let p60 := minus p53 p59
  let p61 := prodP p41 p60
  let p62 := prodP p4 p39
  let p63 := prodP p23 p51
  let p64 := plus p62 p63
  let p65 := prodP p11 p58
  let p66 := minus p64 p65
  let p67 := prodP p19 p11
  let p68 := prodP p43 p18
  let p69 := plus p67 p68
  let p70 := prodP p18 p27
  let p71 := minus p69 p70
  let p72 := prodP (pc (-2)) p51
  let p73 := minus p71 p72
  let p74 := prodP p66 p73
  let p75 := minus p61 p74
  let p76 := sqP p75
  let p77 := prodP (pc (0)) p76
  let p78 := prodP (pc (2)) p75
  let p79 := prodP p19 p22
  let p80 := prodP p43 p4
  let p81 := plus p79 p80
  let p82 := prodP p18 p19
  let p83 := minus p81 p82
  let p84 := prodP (pc (-2)) p58
  let p85 := plus p83 p84
  let p86 := prodP p66 p85
  let p87 := prodP p4 p22
  let p88 := prodP p23 p4
  let p89 := plus p87 p88
  let p90 := prodP p11 p19
  let p91 := minus p89 p90
  let p92 := plus p91 p72
  let p93 := prodP p92 p60
  let p94 := minus p86 p93
  let p95 := prodP p78 p94
  let p96 := plus p77 p95
  let p97 := sqP p94
  let p98 := prodP (pc (2)) p97
  let p99 := plus p96 p98
  let p100 := prodP p3 p75
  let p101 := plus p13 p7
  let p102 := plus p101 p17
  let p103 := prodP p102 p94
  let p104 := plus p100 p103
  let p105 := prodP (pc (4*(k:Int)^2)) p30
  let p106 := prodP p105 py
  let p107 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p108 := prodP p107 p9
  let p109 := plus p106 p108
  let p110 := plus p109 p50
  let p111 := prodP p92 p73
  let p112 := prodP p41 p85
  let p113 := minus p111 p112
  let p114 := prodP p110 p113
  let p115 := plus p104 p114
  let p116 := prodP p115 p113
  let p117 := plus p99 p116
  p117

theorem projectT10111 (k : Nat) (w : Five) :
    Projected k w T1 ⟨false,true,true,true⟩ 20 (packetT10111 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT101110 k w x y).at3 X Y 1*1=(-2)*X^2 := by
    simp [eT101110,Line.at3] <;> grind
  have h1 : (eT101111 k w x y).at3 X Y 1*1=(-2)*X*Y := by
    simp [eT101111,Line.at3] <;> grind
  have h2 : (eT101112 k w x y).at3 X Y 1*1=(-2)*Y^2 := by
    simp [eT101112,Line.at3] <;> grind
  have h3 : (eT101113 k w x y).at3 X Y 1=0 := by
    simp [eT101113,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (8*(k:Int))) b0
  have b2 := tm (tc x y (4*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tm (tc x y (-4*(k:Int))) b0
  have b6 := tm (tc x y (8*(k:Int))) (tx x y)
  have b7 := tm b6 (ty x y)
  have b8 := ta b5 b7
  have b9 := tq (ty x y)
  have b10 := tm (tc x y (-24*(w.center:Int))) b9
  have b11 := ta b8 b10
  have b12 := tm b4 b11
  have b13 := tm (tc x y (2*(k:Int))) b0
  have b14 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b15 := tm b14 (ty x y)
  have b16 := ta b13 b15
  have b17 := tm (tc x y (12*(w.center:Int))) b9
  have b18 := ta b16 b17
  have b19 := tm (tc x y (-8*(k:Int))) b0
  have b20 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b21 := tm b20 (ty x y)
  have b22 := ta b19 b21
  have b23 := ts b18 b22
  have b24 := tm b23 b18
  have b25 := ta b12 b24
  have b26 := tm (tc x y (16*(k:Int))) (tx x y)
  have b27 := tm b26 (ty x y)
  have b28 := tm b11 b27
  have b29 := ts b25 b28
  have b30 := tm b0 (tx x y)
  have b31 := tm (tc x y (8*(k:Int)^2)) b30
  have b32 := tm b31 (ty x y)
  have b33 := tm (tc x y (-96*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 96*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) b0
  have b34 := tm b33 b9
  have b35 := ta b32 b34
  have b36 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b37 := tm b9 (ty x y)
  have b38 := tm b36 b37
  have b39 := ta b35 b38
  have b40 := tm (tc x y (-2)) b39
  have b41 := ts b29 b40
  have b42 := tm b19 b39
  have b43 := ts b27 b4
  have b44 := tm (tc x y (-12*(k:Int)^2)) b30
  have b45 := tm b44 (ty x y)
  have b46 := tm (tc x y (48*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b0
  have b47 := tm b46 b9
  have b48 := ta b45 b47
  have b49 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b50 := tm b49 b37
  have b51 := ta b48 b50
  have b52 := tm b43 b51
  have b53 := ta b42 b52
  have b54 := tm (tc x y (16*(k:Int)^2)) b30
  have b55 := tm b54 (ty x y)
  have b56 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) b0
  have b57 := tm b56 b9
  have b58 := ta b55 b57
  have b59 := tm b18 b58
  have b60 := ts b53 b59
  have b61 := tm b41 b60
  have b62 := tm b4 b39
  have b63 := tm b23 b51
  have b64 := ta b62 b63
  have b65 := tm b11 b58
  have b66 := ts b64 b65
  have b67 := tm b19 b11
  have b68 := tm b43 b18
  have b69 := ta b67 b68
  have b70 := tm b18 b27
  have b71 := ts b69 b70
  have b72 := tm (tc x y (-2)) b51
  have b73 := ts b71 b72
  have b74 := tm b66 b73
  have b75 := ts b61 b74
  have b76 := tq b75
  have b77 := tm (tc x y (0)) b76
  have b78 := tm (tc x y (2)) b75
  have b79 := tm b19 b22
  have b80 := tm b43 b4
  have b81 := ta b79 b80
  have b82 := tm b18 b19
  have b83 := ts b81 b82
  have b84 := tm (tc x y (-2)) b58
  have b85 := ta b83 b84
  have b86 := tm b66 b85
  have b87 := tm b4 b22
  have b88 := tm b23 b4
  have b89 := ta b87 b88
  have b90 := tm b11 b19
  have b91 := ts b89 b90
  have b92 := ta b91 b72
  have b93 := tm b92 b60
  have b94 := ts b86 b93
  have b95 := tm b78 b94
  have b96 := ta b77 b95
  have b97 := tq b94
  have b98 := tm (tc x y (2)) b97
  have b99 := ta b96 b98
  have b100 := tm b3 b75
  have b101 := ta b13 b7
  have b102 := ta b101 b17
  have b103 := tm b102 b94
  have b104 := ta b100 b103
  have b105 := tm (tc x y (4*(k:Int)^2)) b30
  have b106 := tm b105 (ty x y)
  have b107 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b108 := tm b107 b9
  have b109 := ta b106 b108
  have b110 := ta b109 b50
  have b111 := tm b92 b73
  have b112 := tm b41 b85
  have b113 := ts b111 b112
  have b114 := tm b110 b113
  have b115 := ta b104 b114
  have b116 := tm b115 b113
  have b117 := ta b99 b116
  rw [← root]
  exact b117
#print axioms projectT10111

end Gate66
