import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT311110 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (-2),
    (0),
    (((12*(k:Int))*x)*y),
    (((6*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((((8*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((72*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT311111 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (0),
    (-1),
    (((-8*(k:Int))*x)*y),
    (((-4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT311112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((0)*(y^2)),
    (((2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetT31111 (k : Nat) (w : Five) : Packet :=
  let p0 := neg (pc (-2))
  let p1 := sqP px
  let p2 := sqP p1
  let p3 := prodP (pc (4*(k:Int)^2)) p2
  let p4 := prodP p1 px
  let p5 := prodP (pc (-4*(k:Int)^2)) p4
  let p6 := prodP p5 py
  let p7 := plus p3 p6
  let p8 := prodP (pc (-24*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))) p1
  let p9 := sqP py
  let p10 := prodP p8 p9
  let p11 := plus p7 p10
  let p12 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p13 := prodP p9 py
  let p14 := prodP p12 p13
  let p15 := plus p11 p14
  let p16 := prodP p0 p15
  let p17 := prodP (pc (2*(k:Int))) p1
  let p18 := prodP (pc (-12*(w.center:Int))) p9
  let p19 := plus p17 p18
  let p20 := prodP p16 p19
  let p21 := prodP (pc (2)) (pc (0))
  let p22 := prodP (pc (0)) p9
  let p23 := prodP p21 p22
  let p24 := prodP p23 p15
  let p25 := plus p20 p24
  let p26 := prodP (pc (12*(k:Int))) px
  let p27 := prodP p26 py
  let p28 := sqP p19
  let p29 := prodP p27 p28
  let p30 := plus p25 p29
  let p31 := prodP (pc (6*(k:Int))) p1
  let p32 := plus p31 p18
  let p33 := prodP p32 p22
  let p34 := prodP p33 p19
  let p35 := minus p30 p34
  let p36 := sqP p15
  let p37 := prodP (pc (-1)) p36
  let p38 := prodP (pc (-4*(k:Int))) p1
  let p39 := prodP (pc (-4*(k:Int))) px
  let p40 := prodP p39 py
  let p41 := plus p38 p40
  let p42 := prodP p41 p15
  let p43 := prodP p42 p19
  let p44 := minus p37 p43
  let p45 := prodP (pc (-4*(k:Int)^2)) p2
  let p46 := prodP (pc (8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p1
  let p47 := prodP p46 p9
  let p48 := plus p45 p47
  let p49 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p50 := prodP p49 p13
  let p51 := plus p48 p50
  let p52 := prodP p51 p28
  let p53 := plus p44 p52
  let p54 := prodP p35 p53
  let p55 := prodP (pc (0)) p36
  let p56 := prodP p32 p15
  let p57 := prodP p56 p19
  let p58 := minus p55 p57
  let p59 := prodP (pc (8*(k:Int)^2)) p2
  let p60 := plus p59 p6
  let p61 := prodP (pc (24*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p1
  let p62 := prodP p61 p9
  let p63 := plus p60 p62
  let p64 := prodP (pc (72*(w.center:Int)*(k:Int))) px
  let p65 := prodP p64 p13
  let p66 := plus p63 p65
  let p67 := prodP p66 p28
  let p68 := plus p58 p67
  let p69 := neg (pc (0))
  let p70 := prodP p69 p15
  let p71 := prodP p70 p19
  let p72 := prodP (pc (2)) (pc (-1))
  let p73 := prodP p72 p22
  let p74 := prodP p73 p15
  let p75 := plus p71 p74
  let p76 := prodP (pc (-8*(k:Int))) px
  let p77 := prodP p76 py
  let p78 := prodP p77 p28
  let p79 := plus p75 p78
  let p80 := prodP p41 p22
  let p81 := prodP p80 p19
  let p82 := minus p79 p81
  let p83 := prodP p68 p82
  let p84 := minus p54 p83
  p84

theorem projectT31111 (k : Nat) (w : Five) :
    Projected k w T3 ⟨true,true,true,true⟩ 14 (packetT31111 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT311110 k w x y).at3 X Y 1=0 := by
    simp [eT311110,Conic.at3] <;> grind
  have h1 : (eT311111 k w x y).at3 X Y 1=0 := by
    simp [eT311111,Conic.at3] <;> grind
  have h2 : (eT311112 k w x y).at3 X Y 1=0 := by
    simp [eT311112,Line.at3] <;> grind
  have l0 : leading (eT311110 k w x y) (eT311112 k w x y)=0 := by
    simp [leading,eT311110,eT311112] <;> grind
  have l1 : leading (eT311111 k w x y) (eT311112 k w x y)=0 := by
    simp [leading,eT311111,eT311112] <;> grind
  have root := afterDrop (by decide : (1:Int)≠0) h2 h0 h1 l0 l1
  have b0 := tn (tc x y (-2))
  have b1 := tq (tx x y)
  have b2 := tq b1
  have b3 := tm (tc x y (4*(k:Int)^2)) b2
  have b4 := tm b1 (tx x y)
  have b5 := tm (tc x y (-4*(k:Int)^2)) b4
  have b6 := tm b5 (ty x y)
  have b7 := ta b3 b6
  have b8 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))) b1
  have b9 := tq (ty x y)
  have b10 := tm b8 b9
  have b11 := ta b7 b10
  have b12 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b13 := tm b9 (ty x y)
  have b14 := tm b12 b13
  have b15 := ta b11 b14
  have b16 := tm b0 b15
  have b17 := tm (tc x y (2*(k:Int))) b1
  have b18 := tm (tc x y (-12*(w.center:Int))) b9
  have b19 := ta b17 b18
  have b20 := tm b16 b19
  have b21 := tm (tc x y (2)) (tc x y (0))
  have b22 := tm (tc x y (0)) b9
  have b23 := tm b21 b22
  have b24 := tm b23 b15
  have b25 := ta b20 b24
  have b26 := tm (tc x y (12*(k:Int))) (tx x y)
  have b27 := tm b26 (ty x y)
  have b28 := tq b19
  have b29 := tm b27 b28
  have b30 := ta b25 b29
  have b31 := tm (tc x y (6*(k:Int))) b1
  have b32 := ta b31 b18
  have b33 := tm b32 b22
  have b34 := tm b33 b19
  have b35 := ts b30 b34
  have b36 := tq b15
  have b37 := tm (tc x y (-1)) b36
  have b38 := tm (tc x y (-4*(k:Int))) b1
  have b39 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b40 := tm b39 (ty x y)
  have b41 := ta b38 b40
  have b42 := tm b41 b15
  have b43 := tm b42 b19
  have b44 := ts b37 b43
  have b45 := tm (tc x y (-4*(k:Int)^2)) b2
  have b46 := tm (tc x y (8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b1
  have b47 := tm b46 b9
  have b48 := ta b45 b47
  have b49 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b50 := tm b49 b13
  have b51 := ta b48 b50
  have b52 := tm b51 b28
  have b53 := ta b44 b52
  have b54 := tm b35 b53
  have b55 := tm (tc x y (0)) b36
  have b56 := tm b32 b15
  have b57 := tm b56 b19
  have b58 := ts b55 b57
  have b59 := tm (tc x y (8*(k:Int)^2)) b2
  have b60 := ta b59 b6
  have b61 := tm (tc x y (24*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b1
  have b62 := tm b61 b9
  have b63 := ta b60 b62
  have b64 := tm (tc x y (72*(w.center:Int)*(k:Int))) (tx x y)
  have b65 := tm b64 b13
  have b66 := ta b63 b65
  have b67 := tm b66 b28
  have b68 := ta b58 b67
  have b69 := tn (tc x y (0))
  have b70 := tm b69 b15
  have b71 := tm b70 b19
  have b72 := tm (tc x y (2)) (tc x y (-1))
  have b73 := tm b72 b22
  have b74 := tm b73 b15
  have b75 := ta b71 b74
  have b76 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b77 := tm b76 (ty x y)
  have b78 := tm b77 b28
  have b79 := ta b75 b78
  have b80 := tm b41 b22
  have b81 := tm b80 b19
  have b82 := ts b79 b81
  have b83 := tm b68 b82
  have b84 := ts b54 b83
  rw [← root]
  exact b84
#print axioms projectT31111

end Gate66
