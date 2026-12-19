import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP311110 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*x)*y),
    (((-16*(k:Int))*x)*y),
    ((((-32*(k:Int)^2)*((x^2)*x))*y)+(((16*(k:Int)^2 - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eP311111 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    ((((8*(k:Int))*x)*y)+((-12*(w.center:Int))*(y^2))),
    (((((16*(k:Int)^2)*((x^2)*x))*y)+(((-48*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP311112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((8*(k:Int))*(x^2)),
    (((-16*(k:Int))*x)*y),
    ((((-16*(k:Int)^2)*((x^2)*x))*y)+(((48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP311113 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (2),
    (((4*(k:Int))*x)*y),
    ((((8*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetP31111 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-8*(k:Int))) p0
  let p2 := prodP (pc (-4*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := prodP (pc (-16*(k:Int))) px
  let p6 := prodP p5 py
  let p7 := prodP p4 p6
  let p8 := prodP (pc (8*(k:Int))) px
  let p9 := prodP p8 py
  let p10 := sqP py
  let p11 := prodP (pc (-12*(w.center:Int))) p10
  let p12 := plus p9 p11
  let p13 := prodP (pc (-8*(k:Int))) px
  let p14 := prodP p13 py
  let p15 := minus p12 p14
  let p16 := prodP p15 p12
  let p17 := plus p7 p16
  let p18 := prodP p6 p6
  let p19 := minus p17 p18
  let p20 := prodP p0 px
  let p21 := prodP (pc (-32*(k:Int)^2)) p20
  let p22 := prodP p21 py
  let p23 := prodP (pc (16*(k:Int)^2 - 48*(k:Int)*(w.top:Int))) p0
  let p24 := prodP p23 p10
  let p25 := plus p22 p24
  let p26 := prodP (pc (2)) p25
  let p27 := minus p19 p26
  let p28 := prodP (pc (8*(k:Int))) p0
  let p29 := prodP p28 p25
  let p30 := minus p6 p4
  let p31 := prodP (pc (16*(k:Int)^2)) p20
  let p32 := prodP p31 py
  let p33 := prodP (pc (-48*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) p0
  let p34 := prodP p33 p10
  let p35 := plus p32 p34
  let p36 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p37 := prodP p10 py
  let p38 := prodP p36 p37
  let p39 := plus p35 p38
  let p40 := prodP p30 p39
  let p41 := plus p29 p40
  let p42 := prodP (pc (-16*(k:Int)^2)) p20
  let p43 := prodP p42 py
  let p44 := prodP (pc (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p0
  let p45 := prodP p44 p10
  let p46 := plus p43 p45
  let p47 := prodP p12 p46
  let p48 := minus p41 p47
  let p49 := prodP p27 p48
  let p50 := prodP p4 p25
  let p51 := prodP p15 p39
  let p52 := plus p50 p51
  let p53 := prodP p6 p46
  let p54 := minus p52 p53
  let p55 := prodP p28 p6
  let p56 := prodP p30 p12
  let p57 := plus p55 p56
  let p58 := prodP p12 p6
  let p59 := minus p57 p58
  let p60 := prodP (pc (2)) p39
  let p61 := minus p59 p60
  let p62 := prodP p54 p61
  let p63 := minus p49 p62
  let p64 := sqP p63
  let p65 := prodP (pc (0)) p64
  let p66 := prodP (pc (2)) p63
  let p67 := prodP p28 p14
  let p68 := prodP p30 p4
  let p69 := plus p67 p68
  let p70 := prodP p12 p28
  let p71 := minus p69 p70
  let p72 := prodP (pc (2)) p46
  let p73 := plus p71 p72
  let p74 := prodP p54 p73
  let p75 := prodP p4 p14
  let p76 := prodP p15 p4
  let p77 := plus p75 p76
  let p78 := prodP p6 p28
  let p79 := minus p77 p78
  let p80 := plus p79 p60
  let p81 := prodP p80 p48
  let p82 := minus p74 p81
  let p83 := prodP p66 p82
  let p84 := plus p65 p83
  let p85 := sqP p82
  let p86 := prodP (pc (2)) p85
  let p87 := plus p84 p86
  let p88 := prodP (pc (4*(k:Int))) px
  let p89 := prodP p88 py
  let p90 := prodP p89 p63
  let p91 := prodP (pc (12*(w.center:Int))) p10
  let p92 := plus p9 p91
  let p93 := prodP p92 p82
  let p94 := plus p90 p93
  let p95 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p96 := prodP p95 p10
  let p97 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p98 := prodP p97 p37
  let p99 := plus p96 p98
  let p100 := prodP p80 p61
  let p101 := prodP p27 p73
  let p102 := minus p100 p101
  let p103 := prodP p99 p102
  let p104 := plus p94 p103
  let p105 := prodP p104 p102
  let p106 := plus p87 p105
  p106

theorem projectP31111 (k : Nat) (w : Five) :
    Projected k w P3 ⟨true,true,true,true⟩ 20 (packetP31111 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP311110 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eP311110,Line.at3] <;> grind
  have h1 : (eP311111 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eP311111,Line.at3] <;> grind
  have h2 : (eP311112 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eP311112,Line.at3] <;> grind
  have h3 : (eP311113 k w x y).at3 X Y 1=0 := by
    simp [eP311113,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-8*(k:Int))) b0
  have b2 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b6 := tm b5 (ty x y)
  have b7 := tm b4 b6
  have b8 := tm (tc x y (8*(k:Int))) (tx x y)
  have b9 := tm b8 (ty x y)
  have b10 := tq (ty x y)
  have b11 := tm (tc x y (-12*(w.center:Int))) b10
  have b12 := ta b9 b11
  have b13 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b14 := tm b13 (ty x y)
  have b15 := ts b12 b14
  have b16 := tm b15 b12
  have b17 := ta b7 b16
  have b18 := tm b6 b6
  have b19 := ts b17 b18
  have b20 := tm b0 (tx x y)
  have b21 := tm (tc x y (-32*(k:Int)^2)) b20
  have b22 := tm b21 (ty x y)
  have b23 := tm (tc x y (16*(k:Int)^2 - 48*(k:Int)*(w.top:Int))) b0
  have b24 := tm b23 b10
  have b25 := ta b22 b24
  have b26 := tm (tc x y (2)) b25
  have b27 := ts b19 b26
  have b28 := tm (tc x y (8*(k:Int))) b0
  have b29 := tm b28 b25
  have b30 := ts b6 b4
  have b31 := tm (tc x y (16*(k:Int)^2)) b20
  have b32 := tm b31 (ty x y)
  have b33 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) b0
  have b34 := tm b33 b10
  have b35 := ta b32 b34
  have b36 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b37 := tm b10 (ty x y)
  have b38 := tm b36 b37
  have b39 := ta b35 b38
  have b40 := tm b30 b39
  have b41 := ta b29 b40
  have b42 := tm (tc x y (-16*(k:Int)^2)) b20
  have b43 := tm b42 (ty x y)
  have b44 := tm (tc x y (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b0
  have b45 := tm b44 b10
  have b46 := ta b43 b45
  have b47 := tm b12 b46
  have b48 := ts b41 b47
  have b49 := tm b27 b48
  have b50 := tm b4 b25
  have b51 := tm b15 b39
  have b52 := ta b50 b51
  have b53 := tm b6 b46
  have b54 := ts b52 b53
  have b55 := tm b28 b6
  have b56 := tm b30 b12
  have b57 := ta b55 b56
  have b58 := tm b12 b6
  have b59 := ts b57 b58
  have b60 := tm (tc x y (2)) b39
  have b61 := ts b59 b60
  have b62 := tm b54 b61
  have b63 := ts b49 b62
  have b64 := tq b63
  have b65 := tm (tc x y (0)) b64
  have b66 := tm (tc x y (2)) b63
  have b67 := tm b28 b14
  have b68 := tm b30 b4
  have b69 := ta b67 b68
  have b70 := tm b12 b28
  have b71 := ts b69 b70
  have b72 := tm (tc x y (2)) b46
  have b73 := ta b71 b72
  have b74 := tm b54 b73
  have b75 := tm b4 b14
  have b76 := tm b15 b4
  have b77 := ta b75 b76
  have b78 := tm b6 b28
  have b79 := ts b77 b78
  have b80 := ta b79 b60
  have b81 := tm b80 b48
  have b82 := ts b74 b81
  have b83 := tm b66 b82
  have b84 := ta b65 b83
  have b85 := tq b82
  have b86 := tm (tc x y (2)) b85
  have b87 := ta b84 b86
  have b88 := tm (tc x y (4*(k:Int))) (tx x y)
  have b89 := tm b88 (ty x y)
  have b90 := tm b89 b63
  have b91 := tm (tc x y (12*(w.center:Int))) b10
  have b92 := ta b9 b91
  have b93 := tm b92 b82
  have b94 := ta b90 b93
  have b95 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b96 := tm b95 b10
  have b97 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b98 := tm b97 b37
  have b99 := ta b96 b98
  have b100 := tm b80 b61
  have b101 := tm b27 b73
  have b102 := ts b100 b101
  have b103 := tm b99 b102
  have b104 := ta b94 b103
  have b105 := tm b104 b102
  have b106 := ta b87 b105
  rw [← root]
  exact b106
#print axioms projectP31111

end Gate66
