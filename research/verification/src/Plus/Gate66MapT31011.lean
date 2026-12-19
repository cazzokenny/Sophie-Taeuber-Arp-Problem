import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT310110 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (-2),
    (0),
    (((4*(k:Int))*x)*y),
    ((((2*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT310111 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (0),
    (-1),
    (((-8*(k:Int))*x)*y),
    (((-4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT310112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((0)*(y^2)),
    (((2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetT31011 (k : Nat) (w : Five) : Packet :=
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
  let p26 := prodP (pc (4*(k:Int))) px
  let p27 := prodP p26 py
  let p28 := sqP p19
  let p29 := prodP p27 p28
  let p30 := plus p25 p29
  let p31 := prodP (pc (-4*(k:Int))) px
  let p32 := prodP p31 py
  let p33 := plus p17 p32
  let p34 := plus p33 p18
  let p35 := prodP p34 p22
  let p36 := prodP p35 p19
  let p37 := minus p30 p36
  let p38 := sqP p15
  let p39 := prodP (pc (-1)) p38
  let p40 := prodP (pc (-4*(k:Int))) p1
  let p41 := plus p40 p32
  let p42 := prodP p41 p15
  let p43 := prodP p42 p19
  let p44 := minus p39 p43
  let p45 := prodP (pc (-4*(k:Int)^2)) p2
  let p46 := prodP (pc (8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p1
  let p47 := prodP p46 p9
  let p48 := plus p45 p47
  let p49 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p50 := prodP p49 p13
  let p51 := plus p48 p50
  let p52 := prodP p51 p28
  let p53 := plus p44 p52
  let p54 := prodP p37 p53
  let p55 := prodP (pc (0)) p38
  let p56 := prodP p34 p15
  let p57 := prodP p56 p19
  let p58 := minus p55 p57
  let p59 := prodP (pc (24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p1
  let p60 := prodP p59 p9
  let p61 := plus p7 p60
  let p62 := plus p61 p14
  let p63 := prodP p62 p28
  let p64 := plus p58 p63
  let p65 := neg (pc (0))
  let p66 := prodP p65 p15
  let p67 := prodP p66 p19
  let p68 := prodP (pc (2)) (pc (-1))
  let p69 := prodP p68 p22
  let p70 := prodP p69 p15
  let p71 := plus p67 p70
  let p72 := prodP (pc (-8*(k:Int))) px
  let p73 := prodP p72 py
  let p74 := prodP p73 p28
  let p75 := plus p71 p74
  let p76 := prodP p41 p22
  let p77 := prodP p76 p19
  let p78 := minus p75 p77
  let p79 := prodP p64 p78
  let p80 := minus p54 p79
  p80

theorem projectT31011 (k : Nat) (w : Five) :
    Projected k w T3 ⟨true,false,true,true⟩ 14 (packetT31011 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT310110 k w x y).at3 X Y 1=0 := by
    simp [eT310110,Conic.at3] <;> grind
  have h1 : (eT310111 k w x y).at3 X Y 1=0 := by
    simp [eT310111,Conic.at3] <;> grind
  have h2 : (eT310112 k w x y).at3 X Y 1=0 := by
    simp [eT310112,Line.at3] <;> grind
  have l0 : leading (eT310110 k w x y) (eT310112 k w x y)=0 := by
    simp [leading,eT310110,eT310112] <;> grind
  have l1 : leading (eT310111 k w x y) (eT310112 k w x y)=0 := by
    simp [leading,eT310111,eT310112] <;> grind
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
  have b26 := tm (tc x y (4*(k:Int))) (tx x y)
  have b27 := tm b26 (ty x y)
  have b28 := tq b19
  have b29 := tm b27 b28
  have b30 := ta b25 b29
  have b31 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b32 := tm b31 (ty x y)
  have b33 := ta b17 b32
  have b34 := ta b33 b18
  have b35 := tm b34 b22
  have b36 := tm b35 b19
  have b37 := ts b30 b36
  have b38 := tq b15
  have b39 := tm (tc x y (-1)) b38
  have b40 := tm (tc x y (-4*(k:Int))) b1
  have b41 := ta b40 b32
  have b42 := tm b41 b15
  have b43 := tm b42 b19
  have b44 := ts b39 b43
  have b45 := tm (tc x y (-4*(k:Int)^2)) b2
  have b46 := tm (tc x y (8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b1
  have b47 := tm b46 b9
  have b48 := ta b45 b47
  have b49 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b50 := tm b49 b13
  have b51 := ta b48 b50
  have b52 := tm b51 b28
  have b53 := ta b44 b52
  have b54 := tm b37 b53
  have b55 := tm (tc x y (0)) b38
  have b56 := tm b34 b15
  have b57 := tm b56 b19
  have b58 := ts b55 b57
  have b59 := tm (tc x y (24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b1
  have b60 := tm b59 b9
  have b61 := ta b7 b60
  have b62 := ta b61 b14
  have b63 := tm b62 b28
  have b64 := ta b58 b63
  have b65 := tn (tc x y (0))
  have b66 := tm b65 b15
  have b67 := tm b66 b19
  have b68 := tm (tc x y (2)) (tc x y (-1))
  have b69 := tm b68 b22
  have b70 := tm b69 b15
  have b71 := ta b67 b70
  have b72 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b73 := tm b72 (ty x y)
  have b74 := tm b73 b28
  have b75 := ta b71 b74
  have b76 := tm b41 b22
  have b77 := tm b76 b19
  have b78 := ts b75 b77
  have b79 := tm b64 b78
  have b80 := ts b54 b79
  rw [← root]
  exact b80
#print axioms projectT31011

end Gate66
