import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT211110 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*x)*y),
    (((-16*(k:Int))*x)*y),
    ((((-32*(k:Int)^2)*((x^2)*x))*y)+(((16*(k:Int)^2 - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eT211111 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    ((((-2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((12*(k:Int)^2)*((x^2)*x))*y)+(((-48*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT211112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((8*(k:Int))*(x^2)),
    (((-16*(k:Int))*x)*y),
    ((((-16*(k:Int)^2)*((x^2)*x))*y)+(((48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT211113 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (2),
    (((4*(k:Int))*x)*y),
    ((((2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetT21111 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-8*(k:Int))) p0
  let p2 := prodP (pc (-4*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := prodP (pc (-16*(k:Int))) px
  let p6 := prodP p5 py
  let p7 := prodP p4 p6
  let p8 := prodP (pc (-2*(k:Int))) p0
  let p9 := prodP (pc (8*(k:Int))) px
  let p10 := prodP p9 py
  let p11 := plus p8 p10
  let p12 := sqP py
  let p13 := prodP (pc (-12*(w.center:Int))) p12
  let p14 := plus p11 p13
  let p15 := prodP (pc (-8*(k:Int))) px
  let p16 := prodP p15 py
  let p17 := minus p14 p16
  let p18 := prodP p17 p14
  let p19 := plus p7 p18
  let p20 := prodP p6 p6
  let p21 := minus p19 p20
  let p22 := prodP p0 px
  let p23 := prodP (pc (-32*(k:Int)^2)) p22
  let p24 := prodP p23 py
  let p25 := prodP (pc (16*(k:Int)^2 - 48*(k:Int)*(w.top:Int))) p0
  let p26 := prodP p25 p12
  let p27 := plus p24 p26
  let p28 := prodP (pc (2)) p27
  let p29 := minus p21 p28
  let p30 := prodP (pc (8*(k:Int))) p0
  let p31 := prodP p30 p27
  let p32 := minus p6 p4
  let p33 := prodP (pc (12*(k:Int)^2)) p22
  let p34 := prodP p33 py
  let p35 := prodP (pc (-48*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) p0
  let p36 := prodP p35 p12
  let p37 := plus p34 p36
  let p38 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p39 := prodP p12 py
  let p40 := prodP p38 p39
  let p41 := plus p37 p40
  let p42 := prodP p32 p41
  let p43 := plus p31 p42
  let p44 := prodP (pc (-16*(k:Int)^2)) p22
  let p45 := prodP p44 py
  let p46 := prodP (pc (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p0
  let p47 := prodP p46 p12
  let p48 := plus p45 p47
  let p49 := prodP p14 p48
  let p50 := minus p43 p49
  let p51 := prodP p29 p50
  let p52 := prodP p4 p27
  let p53 := prodP p17 p41
  let p54 := plus p52 p53
  let p55 := prodP p6 p48
  let p56 := minus p54 p55
  let p57 := prodP p30 p6
  let p58 := prodP p32 p14
  let p59 := plus p57 p58
  let p60 := prodP p14 p6
  let p61 := minus p59 p60
  let p62 := prodP (pc (2)) p41
  let p63 := minus p61 p62
  let p64 := prodP p56 p63
  let p65 := minus p51 p64
  let p66 := sqP p65
  let p67 := prodP (pc (0)) p66
  let p68 := prodP (pc (2)) p65
  let p69 := prodP p30 p16
  let p70 := prodP p32 p4
  let p71 := plus p69 p70
  let p72 := prodP p14 p30
  let p73 := minus p71 p72
  let p74 := prodP (pc (2)) p48
  let p75 := plus p73 p74
  let p76 := prodP p56 p75
  let p77 := prodP p4 p16
  let p78 := prodP p17 p4
  let p79 := plus p77 p78
  let p80 := prodP p6 p30
  let p81 := minus p79 p80
  let p82 := plus p81 p62
  let p83 := prodP p82 p50
  let p84 := minus p76 p83
  let p85 := prodP p68 p84
  let p86 := plus p67 p85
  let p87 := sqP p84
  let p88 := prodP (pc (2)) p87
  let p89 := plus p86 p88
  let p90 := prodP (pc (4*(k:Int))) px
  let p91 := prodP p90 py
  let p92 := prodP p91 p65
  let p93 := prodP (pc (2*(k:Int))) p0
  let p94 := plus p93 p10
  let p95 := prodP (pc (12*(w.center:Int))) p12
  let p96 := plus p94 p95
  let p97 := prodP p96 p84
  let p98 := plus p92 p97
  let p99 := prodP (pc (4*(k:Int)^2)) p22
  let p100 := prodP p99 py
  let p101 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p102 := prodP p101 p12
  let p103 := plus p100 p102
  let p104 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p105 := prodP p104 p39
  let p106 := plus p103 p105
  let p107 := prodP p82 p63
  let p108 := prodP p29 p75
  let p109 := minus p107 p108
  let p110 := prodP p106 p109
  let p111 := plus p98 p110
  let p112 := prodP p111 p109
  let p113 := plus p89 p112
  p113

theorem projectT21111 (k : Nat) (w : Five) :
    Projected k w T2 ⟨true,true,true,true⟩ 20 (packetT21111 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT211110 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eT211110,Line.at3] <;> grind
  have h1 : (eT211111 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eT211111,Line.at3] <;> grind
  have h2 : (eT211112 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eT211112,Line.at3] <;> grind
  have h3 : (eT211113 k w x y).at3 X Y 1=0 := by
    simp [eT211113,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-8*(k:Int))) b0
  have b2 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b6 := tm b5 (ty x y)
  have b7 := tm b4 b6
  have b8 := tm (tc x y (-2*(k:Int))) b0
  have b9 := tm (tc x y (8*(k:Int))) (tx x y)
  have b10 := tm b9 (ty x y)
  have b11 := ta b8 b10
  have b12 := tq (ty x y)
  have b13 := tm (tc x y (-12*(w.center:Int))) b12
  have b14 := ta b11 b13
  have b15 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b16 := tm b15 (ty x y)
  have b17 := ts b14 b16
  have b18 := tm b17 b14
  have b19 := ta b7 b18
  have b20 := tm b6 b6
  have b21 := ts b19 b20
  have b22 := tm b0 (tx x y)
  have b23 := tm (tc x y (-32*(k:Int)^2)) b22
  have b24 := tm b23 (ty x y)
  have b25 := tm (tc x y (16*(k:Int)^2 - 48*(k:Int)*(w.top:Int))) b0
  have b26 := tm b25 b12
  have b27 := ta b24 b26
  have b28 := tm (tc x y (2)) b27
  have b29 := ts b21 b28
  have b30 := tm (tc x y (8*(k:Int))) b0
  have b31 := tm b30 b27
  have b32 := ts b6 b4
  have b33 := tm (tc x y (12*(k:Int)^2)) b22
  have b34 := tm b33 (ty x y)
  have b35 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) b0
  have b36 := tm b35 b12
  have b37 := ta b34 b36
  have b38 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b39 := tm b12 (ty x y)
  have b40 := tm b38 b39
  have b41 := ta b37 b40
  have b42 := tm b32 b41
  have b43 := ta b31 b42
  have b44 := tm (tc x y (-16*(k:Int)^2)) b22
  have b45 := tm b44 (ty x y)
  have b46 := tm (tc x y (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b0
  have b47 := tm b46 b12
  have b48 := ta b45 b47
  have b49 := tm b14 b48
  have b50 := ts b43 b49
  have b51 := tm b29 b50
  have b52 := tm b4 b27
  have b53 := tm b17 b41
  have b54 := ta b52 b53
  have b55 := tm b6 b48
  have b56 := ts b54 b55
  have b57 := tm b30 b6
  have b58 := tm b32 b14
  have b59 := ta b57 b58
  have b60 := tm b14 b6
  have b61 := ts b59 b60
  have b62 := tm (tc x y (2)) b41
  have b63 := ts b61 b62
  have b64 := tm b56 b63
  have b65 := ts b51 b64
  have b66 := tq b65
  have b67 := tm (tc x y (0)) b66
  have b68 := tm (tc x y (2)) b65
  have b69 := tm b30 b16
  have b70 := tm b32 b4
  have b71 := ta b69 b70
  have b72 := tm b14 b30
  have b73 := ts b71 b72
  have b74 := tm (tc x y (2)) b48
  have b75 := ta b73 b74
  have b76 := tm b56 b75
  have b77 := tm b4 b16
  have b78 := tm b17 b4
  have b79 := ta b77 b78
  have b80 := tm b6 b30
  have b81 := ts b79 b80
  have b82 := ta b81 b62
  have b83 := tm b82 b50
  have b84 := ts b76 b83
  have b85 := tm b68 b84
  have b86 := ta b67 b85
  have b87 := tq b84
  have b88 := tm (tc x y (2)) b87
  have b89 := ta b86 b88
  have b90 := tm (tc x y (4*(k:Int))) (tx x y)
  have b91 := tm b90 (ty x y)
  have b92 := tm b91 b65
  have b93 := tm (tc x y (2*(k:Int))) b0
  have b94 := ta b93 b10
  have b95 := tm (tc x y (12*(w.center:Int))) b12
  have b96 := ta b94 b95
  have b97 := tm b96 b84
  have b98 := ta b92 b97
  have b99 := tm (tc x y (4*(k:Int)^2)) b22
  have b100 := tm b99 (ty x y)
  have b101 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b102 := tm b101 b12
  have b103 := ta b100 b102
  have b104 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b105 := tm b104 b39
  have b106 := ta b103 b105
  have b107 := tm b82 b63
  have b108 := tm b29 b75
  have b109 := ts b107 b108
  have b110 := tm b106 b109
  have b111 := ta b98 b110
  have b112 := tm b111 b109
  have b113 := ta b89 b112
  rw [← root]
  exact b113
#print axioms projectT21111

end Gate66
