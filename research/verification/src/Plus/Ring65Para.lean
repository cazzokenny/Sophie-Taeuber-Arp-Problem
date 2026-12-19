import Plus.Ring65Eight
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem paraat0 (h : Fits S E d) : d=W ∨ d=S := by
  cases d <;> simp [Fits,star,rev] at h ⊢
theorem paraat1 (h : Fits E N d) : d=E ∨ d=S ∨ d=R := by
  cases d <;> simp [Fits,star,rev] at h ⊢
theorem paraat2 (h : Fits N W d) : d=E ∨ d=N := by
  cases d <;> simp [Fits,star,rev] at h ⊢
theorem paraat3 (h : Fits W S d) : d=N ∨ d=L ∨ d=W := by
  cases d <;> simp [Fits,star,rev] at h ⊢

theorem paralayouts (r : Rows s k E N W S) : Eight (Layout s k) := by
  obtain ⟨_,_,_,_,_,u⟩ := r
  obtain ⟨_,d0,h0,a⟩ := u.pa
  obtain ⟨_,d1,h1,b⟩ := u.pb
  obtain ⟨_,d2,h2,c⟩ := u.pc
  obtain ⟨_,d3,h3,z⟩ := u.pz
  have w := u.model a b c z
  rcases paraat0 h0 with rfl|rfl <;>
    rcases paraat1 h1 with rfl|rfl|rfl <;>
    rcases paraat2 h2 with rfl|rfl <;>
    rcases paraat3 h3 with rfl|rfl|rfl
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact .para1 (half w)
  · exact .para2 w
  · exact (u.land.chord ⟨_,u.c,W,u.cz.far z, c⟩).elim
  · exact (u.land.chord ⟨_,u.b,N,u.bc.far c, b⟩).elim
  · exact (u.land.chord ⟨_,u.b,N,u.bc.far c, b⟩).elim
  · exact (u.land.chord ⟨_,u.b,N,u.bc.far c, b⟩).elim
  · exact .para2 (half w)
  · exact .para3 (half w)
  · exact (u.land.chord ⟨_,u.c,W,u.cz.far z, c⟩).elim
  · exact (u.land.fork _ u.b R b ⟨u.bc.far c, (u.ab.back u.land.meter.loc).far a⟩).elim
  · exact (u.land.fork _ u.b R b ⟨u.bc.far c, (u.ab.back u.land.meter.loc).far a⟩).elim
  · exact (u.land.fork _ u.b R b ⟨u.bc.far c, (u.ab.back u.land.meter.loc).far a⟩).elim
  · exact (u.land.chord ⟨_,u.z,S,u.za.far a, z⟩).elim
  · exact (u.land.fork _ u.z L z ⟨u.za.far a, (u.cz.back u.land.meter.loc).far c⟩).elim
  · exact (u.land.chord ⟨_,u.c,W,u.cz.far z, c⟩).elim
  · exact (u.land.chord ⟨_,u.z,S,u.za.far a, z⟩).elim
  · exact .para2 (half (flipP w))
  · exact .para1 (flipP w)
  · exact (u.land.chord ⟨_,u.z,S,u.za.far a, z⟩).elim
  · exact (u.land.fork _ u.z L z ⟨u.za.far a, (u.cz.back u.land.meter.loc).far c⟩).elim
  · exact (u.land.chord ⟨_,u.c,W,u.cz.far z, c⟩).elim
  · exact (u.land.chord ⟨_,u.b,N,u.bc.far c, b⟩).elim
  · exact (u.land.chord ⟨_,u.b,N,u.bc.far c, b⟩).elim
  · exact (u.land.chord ⟨_,u.b,N,u.bc.far c, b⟩).elim
  · exact (u.land.chord ⟨_,u.z,S,u.za.far a, z⟩).elim
  · exact (u.land.fork _ u.z L z ⟨u.za.far a, (u.cz.back u.land.meter.loc).far c⟩).elim
  · exact (u.land.chord ⟨_,u.c,W,u.cz.far z, c⟩).elim
  · exact (u.land.chord ⟨_,u.z,S,u.za.far a, z⟩).elim
  · exact .para3 (flipP w)
  · exact .para2 (flipP w)
#print axioms paralayouts

end Ring65
