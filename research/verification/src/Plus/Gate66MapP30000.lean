import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP300000 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((-8*(k:Int))*x)*y)+((24*(w.center:Int))*(y^2))),
    (((-16*(k:Int))*x)*y),
    (((((48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)*(x^2))*(y^2))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eP300001 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    (((8*(k:Int))*x)*y),
    (((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 32*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2))⟩
private def eP300002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((8*(k:Int))*(x^2)),
    (((8*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y)),
    ((((8*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP300003 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (0),
    ((((4*(k:Int))*x)*y)+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    (((((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetP30000 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-4*(k:Int))) p0
  let p2 := prodP (pc (-4*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := prodP (pc (-16*(k:Int))) px
  let p6 := prodP p5 py
  let p7 := prodP p4 p6
  let p8 := prodP (pc (8*(k:Int))) px
  let p9 := prodP p8 py
  let p10 := prodP (pc (-8*(k:Int))) px
  let p11 := prodP p10 py
  let p12 := sqP py
  let p13 := prodP (pc (24*(w.center:Int))) p12
  let p14 := plus p11 p13
  let p15 := minus p9 p14
  let p16 := prodP p15 p9
  let p17 := plus p7 p16
  let p18 := prodP (pc (8*(k:Int))) p0
  let p19 := plus p18 p6
  let p20 := prodP p6 p19
  let p21 := minus p17 p20
  let p22 := prodP (pc (48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)) p0
  let p23 := prodP p22 p12
  let p24 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p25 := prodP p12 py
  let p26 := prodP p24 p25
  let p27 := plus p23 p26
  let p28 := sqP p12
  let p29 := prodP (pc (72*(w.center:Int)^2)) p28
  let p30 := plus p27 p29
  let p31 := prodP (pc (-2)) p30
  let p32 := minus p21 p31
  let p33 := prodP p18 p30
  let p34 := minus p19 p4
  let p35 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 32*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) p0
  let p36 := prodP p35 p12
  let p37 := prodP p34 p36
  let p38 := plus p33 p37
  let p39 := sqP p0
  let p40 := prodP (pc (8*(k:Int)^2)) p39
  let p41 := prodP p0 px
  let p42 := prodP (pc (-16*(k:Int)^2)) p41
  let p43 := prodP p42 py
  let p44 := plus p40 p43
  let p45 := prodP (pc (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p0
  let p46 := prodP p45 p12
  let p47 := plus p44 p46
  let p48 := prodP p9 p47
  let p49 := minus p38 p48
  let p50 := prodP p32 p49
  let p51 := prodP p4 p30
  let p52 := prodP p15 p36
  let p53 := plus p51 p52
  let p54 := prodP p6 p47
  let p55 := minus p53 p54
  let p56 := prodP p18 p6
  let p57 := prodP p34 p9
  let p58 := plus p56 p57
  let p59 := prodP p9 p19
  let p60 := minus p58 p59
  let p61 := prodP (pc (-2)) p36
  let p62 := minus p60 p61
  let p63 := prodP p55 p62
  let p64 := minus p50 p63
  let p65 := sqP p64
  let p66 := prodP (pc (-1)) p65
  let p67 := prodP (pc (0)) p64
  let p68 := prodP p18 p14
  let p69 := prodP p34 p4
  let p70 := plus p68 p69
  let p71 := prodP p9 p18
  let p72 := minus p70 p71
  let p73 := prodP (pc (-2)) p47
  let p74 := plus p72 p73
  let p75 := prodP p55 p74
  let p76 := prodP p4 p14
  let p77 := prodP p15 p4
  let p78 := plus p76 p77
  let p79 := prodP p6 p18
  let p80 := minus p78 p79
  let p81 := plus p80 p61
  let p82 := prodP p81 p49
  let p83 := minus p75 p82
  let p84 := prodP p67 p83
  let p85 := plus p66 p84
  let p86 := sqP p83
  let p87 := prodP (pc (0)) p86
  let p88 := plus p85 p87
  let p89 := prodP (pc (4*(k:Int))) px
  let p90 := prodP p89 py
  let p91 := prodP (pc (-12*(w.center:Int))) p12
  let p92 := plus p90 p91
  let p93 := prodP p92 p64
  let p94 := prodP p9 p83
  let p95 := plus p93 p94
  let p96 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p97 := prodP p96 p12
  let p98 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p99 := prodP p98 p25
  let p100 := plus p97 p99
  let p101 := prodP (pc (-36*(w.center:Int)^2)) p28
  let p102 := plus p100 p101
  let p103 := prodP p81 p62
  let p104 := prodP p32 p74
  let p105 := minus p103 p104
  let p106 := prodP p102 p105
  let p107 := plus p95 p106
  let p108 := prodP p107 p105
  let p109 := plus p88 p108
  p109

theorem projectP30000 (k : Nat) (w : Five) :
    Projected k w P3 ⟨false,false,false,false⟩ 20 (packetP30000 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP300000 k w x y).at3 X Y 1*1=(-2)*X^2 := by
    simp [eP300000,Line.at3] <;> grind
  have h1 : (eP300001 k w x y).at3 X Y 1*1=(-2)*X*Y := by
    simp [eP300001,Line.at3] <;> grind
  have h2 : (eP300002 k w x y).at3 X Y 1*1=(-2)*Y^2 := by
    simp [eP300002,Line.at3] <;> grind
  have h3 : (eP300003 k w x y).at3 X Y 1=0 := by
    simp [eP300003,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-4*(k:Int))) b0
  have b2 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b6 := tm b5 (ty x y)
  have b7 := tm b4 b6
  have b8 := tm (tc x y (8*(k:Int))) (tx x y)
  have b9 := tm b8 (ty x y)
  have b10 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b11 := tm b10 (ty x y)
  have b12 := tq (ty x y)
  have b13 := tm (tc x y (24*(w.center:Int))) b12
  have b14 := ta b11 b13
  have b15 := ts b9 b14
  have b16 := tm b15 b9
  have b17 := ta b7 b16
  have b18 := tm (tc x y (8*(k:Int))) b0
  have b19 := ta b18 b6
  have b20 := tm b6 b19
  have b21 := ts b17 b20
  have b22 := tm (tc x y (48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)) b0
  have b23 := tm b22 b12
  have b24 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b25 := tm b12 (ty x y)
  have b26 := tm b24 b25
  have b27 := ta b23 b26
  have b28 := tq b12
  have b29 := tm (tc x y (72*(w.center:Int)^2)) b28
  have b30 := ta b27 b29
  have b31 := tm (tc x y (-2)) b30
  have b32 := ts b21 b31
  have b33 := tm b18 b30
  have b34 := ts b19 b4
  have b35 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 32*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) b0
  have b36 := tm b35 b12
  have b37 := tm b34 b36
  have b38 := ta b33 b37
  have b39 := tq b0
  have b40 := tm (tc x y (8*(k:Int)^2)) b39
  have b41 := tm b0 (tx x y)
  have b42 := tm (tc x y (-16*(k:Int)^2)) b41
  have b43 := tm b42 (ty x y)
  have b44 := ta b40 b43
  have b45 := tm (tc x y (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b0
  have b46 := tm b45 b12
  have b47 := ta b44 b46
  have b48 := tm b9 b47
  have b49 := ts b38 b48
  have b50 := tm b32 b49
  have b51 := tm b4 b30
  have b52 := tm b15 b36
  have b53 := ta b51 b52
  have b54 := tm b6 b47
  have b55 := ts b53 b54
  have b56 := tm b18 b6
  have b57 := tm b34 b9
  have b58 := ta b56 b57
  have b59 := tm b9 b19
  have b60 := ts b58 b59
  have b61 := tm (tc x y (-2)) b36
  have b62 := ts b60 b61
  have b63 := tm b55 b62
  have b64 := ts b50 b63
  have b65 := tq b64
  have b66 := tm (tc x y (-1)) b65
  have b67 := tm (tc x y (0)) b64
  have b68 := tm b18 b14
  have b69 := tm b34 b4
  have b70 := ta b68 b69
  have b71 := tm b9 b18
  have b72 := ts b70 b71
  have b73 := tm (tc x y (-2)) b47
  have b74 := ta b72 b73
  have b75 := tm b55 b74
  have b76 := tm b4 b14
  have b77 := tm b15 b4
  have b78 := ta b76 b77
  have b79 := tm b6 b18
  have b80 := ts b78 b79
  have b81 := ta b80 b61
  have b82 := tm b81 b49
  have b83 := ts b75 b82
  have b84 := tm b67 b83
  have b85 := ta b66 b84
  have b86 := tq b83
  have b87 := tm (tc x y (0)) b86
  have b88 := ta b85 b87
  have b89 := tm (tc x y (4*(k:Int))) (tx x y)
  have b90 := tm b89 (ty x y)
  have b91 := tm (tc x y (-12*(w.center:Int))) b12
  have b92 := ta b90 b91
  have b93 := tm b92 b64
  have b94 := tm b9 b83
  have b95 := ta b93 b94
  have b96 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b97 := tm b96 b12
  have b98 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b99 := tm b98 b25
  have b100 := ta b97 b99
  have b101 := tm (tc x y (-36*(w.center:Int)^2)) b28
  have b102 := ta b100 b101
  have b103 := tm b81 b62
  have b104 := tm b32 b74
  have b105 := ts b103 b104
  have b106 := tm b102 b105
  have b107 := ta b95 b106
  have b108 := tm b107 b105
  have b109 := ta b88 b108
  rw [← root]
  exact b109
#print axioms projectP30000

end Gate66
