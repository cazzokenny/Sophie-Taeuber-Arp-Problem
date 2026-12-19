import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P2 : Five.Co := [61268, -239836, 317300, -140592, -23919, 32967, -4437, -1539, 324]
private theorem avoid2 : Five.Avoid P2 5 := by decide +kernel

private def P9 : Five.Co := [1, -6, 3]
private theorem avoid9 : Five.Avoid P9 7 := by decide +kernel

theorem dropZ001s22221 {a b c d : Rat}
    (hc : -1<c)
    (e0 : 6*a^2+6*a*b+12*a+6*b+2=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d-1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+2=0)
    : False := by
  have g0 : 12*b^3-3*b^2*c^2+6*b^2*c+46*b^2-24*b*c^2+48*b*c+3*c^4-12*c^3+12*c^2=0 := by
    apply combine e0 e1 2
      (a*b+2*b^2+5*b-c^2+2*c)
      (2*a*b+2*b^2+10*b-2*c^2+4*c) (by decide)
    grind
  have g1 : 6*b^2*c^2-12*b^2*c+6*b^2+9*b*c^3-33*b*c^2+24*b*c+3*c^4-18*c^3+23*c^2=0 := by
    apply combine e2 e3 4
      (4*b*c-4*b+4*c^2+2*c*d-10*c)
      (2*b*c-2*b+3*c^2+c*d-5*c) (by decide)
    grind
  have g2 : 972*c^13-2997*c^12-21006*c^11+76716*c^10+93078*c^9-541371*c^8+248940*c^7+866992*c^6-1015376*c^5+306340*c^4=0 := by
    apply combine g0 g1 1
      (-162*b*c^9+1674*b*c^8-3780*b*c^7-7560*b*c^6+45126*b*c^5-78822*b*c^4+67392*b*c^3-28764*b*c^2+4896*b*c-81*c^10+1512*c^9-6300*c^8+558*c^7+50901*c^6-127698*c^5+137124*c^4-69684*c^3+13668*c^2)
      (324*b^2*c^7-2700*b^2*c^6+1836*b^2*c^5+21492*b^2*c^4-49104*b^2*c^3+37944*b^2*c^2-9792*b^2*c-81*b*c^9+513*b*c^8+1593*b*c^7-16461*b*c^6+12132*b*c^5+96864*b*c^4-209412*b*c^3+152388*b*c^2-37536*b*c+81*c^10-1026*c^9+4896*c^8-1566*c^7-44829*c^6+103128*c^5-69520*c^4+4184*c^3+6188*c^2) (by decide)
    grind
  have away : 3*c+5≠0 := by grind
  have nonzero : c≠0 := by
    intro eq
    apply Five.noRoot (by decide) avoid9 d
    simp only [P9,Five.val,Rat.intCast_neg,Rat.intCast_ofNat]
    rw [eq] at e3
    grind
  apply stop g2 (nz away (nz nonzero (nz nonzero (nz nonzero (nz nonzero (Five.noRoot (by decide) avoid2 c)))))) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P2]
  grind

end Branch69
