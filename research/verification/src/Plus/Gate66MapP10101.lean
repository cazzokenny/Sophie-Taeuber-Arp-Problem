import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP101010 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-16*(k:Int))*x)*y),
    ((-24*(w.center:Int))*(y^2)),
    ((((-48*(w.center:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP101011 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((4*(k:Int))*(x^2))+(((4*(k:Int))*x)*y)),
    ((((-4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    (((((-8*(k:Int)^2)*((x^2)*x))*y)+(((24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP101012 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((-8*(k:Int))*(x^2)),
    (((16*(k:Int))*x)*y),
    ((((16*(k:Int)^2)*((x^2)*x))*y)+(((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP101013 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (1),
    (((4*(k:Int))*x)*y),
    ((((4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetP10101 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (4*(k:Int))) p0
  let p2 := prodP (pc (4*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := sqP py
  let p6 := prodP (pc (-24*(w.center:Int))) p5
  let p7 := prodP p4 p6
  let p8 := prodP (pc (-4*(k:Int))) px
  let p9 := prodP p8 py
  let p10 := prodP (pc (12*(w.center:Int))) p5
  let p11 := plus p9 p10
  let p12 := prodP (pc (-16*(k:Int))) px
  let p13 := prodP p12 py
  let p14 := minus p11 p13
  let p15 := prodP p14 p11
  let p16 := plus p7 p15
  let p17 := prodP (pc (16*(k:Int))) px
  let p18 := prodP p17 py
  let p19 := prodP p6 p18
  let p20 := minus p16 p19
  let p21 := prodP (pc (-48*(w.center:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) p0
  let p22 := prodP p21 p5
  let p23 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p24 := prodP p5 py
  let p25 := prodP p23 p24
  let p26 := plus p22 p25
  let p27 := prodP (pc (-2)) p26
  let p28 := minus p20 p27
  let p29 := prodP (pc (-8*(k:Int))) p0
  let p30 := prodP p29 p26
  let p31 := minus p18 p4
  let p32 := prodP p0 px
  let p33 := prodP (pc (-8*(k:Int)^2)) p32
  let p34 := prodP p33 py
  let p35 := prodP (pc (24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p0
  let p36 := prodP p35 p5
  let p37 := plus p34 p36
  let p38 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p39 := prodP p38 p24
  let p40 := plus p37 p39
  let p41 := prodP p31 p40
  let p42 := plus p30 p41
  let p43 := prodP (pc (16*(k:Int)^2)) p32
  let p44 := prodP p43 py
  let p45 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) p0
  let p46 := prodP p45 p5
  let p47 := plus p44 p46
  let p48 := prodP p11 p47
  let p49 := minus p42 p48
  let p50 := prodP p28 p49
  let p51 := prodP p4 p26
  let p52 := prodP p14 p40
  let p53 := plus p51 p52
  let p54 := prodP p6 p47
  let p55 := minus p53 p54
  let p56 := prodP p29 p6
  let p57 := prodP p31 p11
  let p58 := plus p56 p57
  let p59 := prodP p11 p18
  let p60 := minus p58 p59
  let p61 := prodP (pc (-2)) p40
  let p62 := minus p60 p61
  let p63 := prodP p55 p62
  let p64 := minus p50 p63
  let p65 := sqP p64
  let p66 := prodP (pc (0)) p65
  let p67 := prodP (pc (2)) p64
  let p68 := prodP p29 p13
  let p69 := prodP p31 p4
  let p70 := plus p68 p69
  let p71 := prodP p11 p29
  let p72 := minus p70 p71
  let p73 := prodP (pc (-2)) p47
  let p74 := plus p72 p73
  let p75 := prodP p55 p74
  let p76 := prodP p4 p13
  let p77 := prodP p14 p4
  let p78 := plus p76 p77
  let p79 := prodP p6 p29
  let p80 := minus p78 p79
  let p81 := plus p80 p61
  let p82 := prodP p81 p49
  let p83 := minus p75 p82
  let p84 := prodP p67 p83
  let p85 := plus p66 p84
  let p86 := sqP p83
  let p87 := prodP (pc (1)) p86
  let p88 := plus p85 p87
  let p89 := prodP p3 p64
  let p90 := plus p3 p10
  let p91 := prodP p90 p83
  let p92 := plus p89 p91
  let p93 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) p0
  let p94 := prodP p93 p5
  let p95 := plus p94 p39
  let p96 := prodP p81 p62
  let p97 := prodP p28 p74
  let p98 := minus p96 p97
  let p99 := prodP p95 p98
  let p100 := plus p92 p99
  let p101 := prodP p100 p98
  let p102 := plus p88 p101
  p102

theorem projectP10101 (k : Nat) (w : Five) :
    Projected k w P1 ⟨false,true,false,true⟩ 20 (packetP10101 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP101010 k w x y).at3 X Y 1*1=(-2)*X^2 := by
    simp [eP101010,Line.at3] <;> grind
  have h1 : (eP101011 k w x y).at3 X Y 1*1=(-2)*X*Y := by
    simp [eP101011,Line.at3] <;> grind
  have h2 : (eP101012 k w x y).at3 X Y 1*1=(-2)*Y^2 := by
    simp [eP101012,Line.at3] <;> grind
  have h3 : (eP101013 k w x y).at3 X Y 1=0 := by
    simp [eP101013,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (4*(k:Int))) b0
  have b2 := tm (tc x y (4*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tq (ty x y)
  have b6 := tm (tc x y (-24*(w.center:Int))) b5
  have b7 := tm b4 b6
  have b8 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b9 := tm b8 (ty x y)
  have b10 := tm (tc x y (12*(w.center:Int))) b5
  have b11 := ta b9 b10
  have b12 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b13 := tm b12 (ty x y)
  have b14 := ts b11 b13
  have b15 := tm b14 b11
  have b16 := ta b7 b15
  have b17 := tm (tc x y (16*(k:Int))) (tx x y)
  have b18 := tm b17 (ty x y)
  have b19 := tm b6 b18
  have b20 := ts b16 b19
  have b21 := tm (tc x y (-48*(w.center:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) b0
  have b22 := tm b21 b5
  have b23 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b24 := tm b5 (ty x y)
  have b25 := tm b23 b24
  have b26 := ta b22 b25
  have b27 := tm (tc x y (-2)) b26
  have b28 := ts b20 b27
  have b29 := tm (tc x y (-8*(k:Int))) b0
  have b30 := tm b29 b26
  have b31 := ts b18 b4
  have b32 := tm b0 (tx x y)
  have b33 := tm (tc x y (-8*(k:Int)^2)) b32
  have b34 := tm b33 (ty x y)
  have b35 := tm (tc x y (24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b0
  have b36 := tm b35 b5
  have b37 := ta b34 b36
  have b38 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b39 := tm b38 b24
  have b40 := ta b37 b39
  have b41 := tm b31 b40
  have b42 := ta b30 b41
  have b43 := tm (tc x y (16*(k:Int)^2)) b32
  have b44 := tm b43 (ty x y)
  have b45 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) b0
  have b46 := tm b45 b5
  have b47 := ta b44 b46
  have b48 := tm b11 b47
  have b49 := ts b42 b48
  have b50 := tm b28 b49
  have b51 := tm b4 b26
  have b52 := tm b14 b40
  have b53 := ta b51 b52
  have b54 := tm b6 b47
  have b55 := ts b53 b54
  have b56 := tm b29 b6
  have b57 := tm b31 b11
  have b58 := ta b56 b57
  have b59 := tm b11 b18
  have b60 := ts b58 b59
  have b61 := tm (tc x y (-2)) b40
  have b62 := ts b60 b61
  have b63 := tm b55 b62
  have b64 := ts b50 b63
  have b65 := tq b64
  have b66 := tm (tc x y (0)) b65
  have b67 := tm (tc x y (2)) b64
  have b68 := tm b29 b13
  have b69 := tm b31 b4
  have b70 := ta b68 b69
  have b71 := tm b11 b29
  have b72 := ts b70 b71
  have b73 := tm (tc x y (-2)) b47
  have b74 := ta b72 b73
  have b75 := tm b55 b74
  have b76 := tm b4 b13
  have b77 := tm b14 b4
  have b78 := ta b76 b77
  have b79 := tm b6 b29
  have b80 := ts b78 b79
  have b81 := ta b80 b61
  have b82 := tm b81 b49
  have b83 := ts b75 b82
  have b84 := tm b67 b83
  have b85 := ta b66 b84
  have b86 := tq b83
  have b87 := tm (tc x y (1)) b86
  have b88 := ta b85 b87
  have b89 := tm b3 b64
  have b90 := ta b3 b10
  have b91 := tm b90 b83
  have b92 := ta b89 b91
  have b93 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) b0
  have b94 := tm b93 b5
  have b95 := ta b94 b39
  have b96 := tm b81 b62
  have b97 := tm b28 b74
  have b98 := ts b96 b97
  have b99 := tm b95 b98
  have b100 := ta b92 b99
  have b101 := tm b100 b98
  have b102 := ta b88 b101
  rw [← root]
  exact b102
#print axioms projectP10101

end Gate66
