import SevenEdge
open Poly HalfNet Rebuild77 System75 Search74

namespace Twin89
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def w : Row := [⟨4,2,2,4⟩,⟨2,3,2,0⟩,⟨3,4,2,2⟩]
def x : Row := [⟨0,1,2,4⟩,⟨1,2,2,0⟩,⟨2,0,2,2⟩]
def y : Row := [⟨0,2,2,5⟩,⟨2,4,2,1⟩,⟨4,0,2,3⟩]
def z : Row := [⟨0,4,2,0⟩,⟨4,5,2,2⟩,⟨5,6,1,3⟩,⟨6,0,1,4⟩]
def lone : Table := [w,x,y,z]

theorem split {R : Row} {rs : Table} {P : Positions} (h : P.map Prod.fst=R::rs) :
    ∃u Q,P=(R,u)::Q ∧ Q.map Prod.fst=rs := by
  cases P with
  | nil => contradiction
  | cons t P =>
    rcases t with ⟨r,u⟩
    simp only [List.map_cons,List.cons.injEq] at h
    exact ⟨u,P,by rw [h.1],h.2⟩

theorem decodePair {s : Int} {P : Positions} (h : P.map Prod.fst=lone)
    (m : ∀x∈P,small s x.2) (g : trial s 7 7 P=true) (a : 0<s) : False := by
  obtain ⟨d,P1,e1,h1⟩ := split h
  obtain ⟨c,P2,e2,h2⟩ := split h1
  obtain ⟨b,P3,e3,h3⟩ := split h2
  obtain ⟨p,P4,e4,h4⟩ := split h3
  have hh : P4=[] := List.map_eq_nil_iff.mp h4
  rw [e1,e2,e3,e4,hh] at m g
  let Q : Positions := [(w,d),(x,c),(y,b),(z,p)]
  have ok : small s p := m (z,p) (by simp)
  have f : ∀i∈List.range 7,(7:Int)*(decode s Q i).area=6*s^2 := by
    intro i u
    have e := (Bool.and_eq_true _ _ |>.mp g).2
    have j := (Bool.and_eq_true _ _ |>.mp e).1
    exact (of_decide_eq_true (List.all_eq_true.mp j _ (List.mem_map.mpr ⟨i,u,rfl⟩))).2
  have g5 : decode s Q 5=Poly.tight ⟨-s,s,p.y,s,-s,p.x+p.y⟩ := by
    change Poly.tight ⟨-s,s,-(-p.y),s,-s,p.x+p.y⟩=_
    rw [Int.neg_neg]
  have g6 : decode s Q 6=Poly.tight ⟨-s,p.x,-s,p.y,-s,s⟩ := rfl
  have F := f 5 (by decide)
  have G := f 6 (by decide)
  rw [g5] at F
  rw [g6] at G
  exact impossible (a:=p.x) (b:=p.y) a ok F G

theorem excluded {s : Int} (a : 0<s) : ¬Possible s 7 7 lone := by
  rintro ⟨P,u,v,t,_⟩
  exact decodePair u v t a

#print axioms excluded
end Twin89
