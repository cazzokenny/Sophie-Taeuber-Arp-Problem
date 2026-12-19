import Plus.Ring65Frame
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem oldBeam (a : Beam (rotate F) v d) : Beam F (undo v) (prev d) := by
  intro w l t
  apply a (spin w)
  · rcases l with rfl|h
    · rw [unspin];exact .inl rfl
    have := tspin h;rw [unspin,np] at this;exact .inr this
  rw [rotate,undoSpin];exact t

theorem Ground.rot (g : Ground s k F) : Ground s k (rotate F) := by
  have b {v : V} (a : Deep (hex s) v) : Deep (hex s) (undo v) := by
    simp only [Deep,hex,undo,V.z] at *;omega
  refine ⟨g.meter.rot,?_,?_⟩
  · rintro ⟨x,h,d,l,r⟩
    exact g.chord ⟨_,b h,_,oldBeam l,by rw [show rev (prev d)=prev (rev d) by cases d <;> rfl];exact oldBeam r⟩
  rintro x h d u ⟨l,r⟩
  apply g.fork _ (b h) _ (oldBeam u)
  exact ⟨by rw [show nxt (nxt (prev d))=prev (nxt (nxt d)) by cases d <;> rfl];exact oldBeam l,
    by rw [show rev (nxt (prev d))=prev (rev (nxt d)) by cases d <;> rfl];exact oldBeam r⟩

theorem rollStar {P : D → Prop} (a : star P) : star (fun i => P (prev i)) := by
  simp only [star,prev] at *;grind

theorem Port.rot (a : Port F v i j) : Port (rotate F) (spin v) (nxt i) (nxt j) := by
  obtain ⟨⟨t,q⟩,d,⟨m,n,b⟩,h⟩ := a
  have e {l r : D} : nxt l=nxt r → l=r := fun eq => by simpa only [pn] using congrArg prev eq
  refine ⟨⟨fun u => t (e u),by rw [commute];exact fun u => q (e u)⟩,
    nxt d,⟨by rw [commute];exact fun u => m (e u),fun u => n (e u),?_⟩,h.rot⟩
  have u (l r : D) : prev l=r ↔ l=nxt r := by
    constructor
    · rintro rfl;exact (np _).symm
    rintro rfl;exact pn _
  have l := rollStar b
  simpa only [u,commute] using l

theorem Apart.rot (a : Apart v i w x j y) :
    Apart (spin v) (nxt i) (spin w) (spin x) (nxt j) (spin y) := by
  intro u l r h b
  apply a (undo u)
  all_goals first | simpa only [pn,undoSpin] using tundo l
                  | simpa only [pn,undoSpin] using tundo r
                  | simpa only [pn,undoSpin] using tundo h
                  | simpa only [pn,undoSpin] using tundo b

theorem Rows.rot (r : Rows s k i j d f) : Rows s k (nxt i) (nxt j) (nxt d) (nxt f) := by
  obtain ⟨_,_,_,_,_,a⟩ := r
  exact ⟨_,_,_,_,_,a.land.rot,dspin a.a,dspin a.b,dspin a.c,dspin a.z,a.ab.rot,a.bc.rot,
    a.cz.rot,a.za.rot,a.pa.rot,a.pb.rot,a.pc.rot,a.pz.rot,a.ac.rot,a.bz.rot⟩
theorem Rows.neg (r : Rows s k i j d f) : Rows s k (rev i) (rev j) (rev d) (rev f) := by
  simpa only [next3] using r.rot.rot.rot
#print axioms Rows.rot

end Ring65
