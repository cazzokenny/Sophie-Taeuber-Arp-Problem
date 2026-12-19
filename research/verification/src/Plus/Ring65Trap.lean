import Plus.Ring65Eight
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem trapat0 (h : Fits S E d) : d=W ∨ d=S := by
  cases d <;> simp [Fits,star,rev] at h ⊢
theorem trapat1 (h : Fits E L d) : d=E ∨ d=R := by
  cases d <;> simp [Fits,star,rev] at h ⊢
theorem trapat2 (h : Fits L W d) : d=E ∨ d=N ∨ d=L := by
  cases d <;> simp [Fits,star,rev] at h ⊢
theorem trapat3 (h : Fits W S d) : d=N ∨ d=L ∨ d=W := by
  cases d <;> simp [Fits,star,rev] at h ⊢

theorem traplayouts (r : Rows s k E L W S) : Eight (Layout s k) := by
  obtain ⟨_,_,_,_,_,u⟩ := r
  obtain ⟨_,d0,h0,a⟩ := u.pa
  obtain ⟨_,d1,h1,b⟩ := u.pb
  obtain ⟨_,d2,h2,c⟩ := u.pc
  obtain ⟨_,d3,h3,z⟩ := u.pz
  have w := u.model a b c z
  rcases trapat0 h0 with rfl|rfl <;>
    rcases trapat1 h1 with rfl|rfl <;>
    rcases trapat2 h2 with rfl|rfl|rfl <;>
    rcases trapat3 h3 with rfl|rfl|rfl
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact (u.land.chord ⟨_,u.a,E,u.ab.far b, a⟩).elim
  · exact .trap1 w
  · exact .trap2 w
  · exact (u.land.chord ⟨_,u.c,W,u.cz.far z, c⟩).elim
  · exact .trap3 w
  · exact .trap4 w
  · exact (u.land.fork _ u.c N c ⟨u.cz.far z, (u.bc.back u.land.meter.loc).far b⟩).elim
  · exact (u.land.chord ⟨_,u.b,L,u.bc.far c, b⟩).elim
  · exact (u.land.chord ⟨_,u.b,L,u.bc.far c, b⟩).elim
  · exact (u.land.chord ⟨_,u.b,L,u.bc.far c, b⟩).elim
  · exact (u.land.chord ⟨_,u.z,S,u.za.far a, z⟩).elim
  · exact (u.land.fork _ u.z L z ⟨u.za.far a, (u.cz.back u.land.meter.loc).far c⟩).elim
  · exact (u.land.chord ⟨_,u.c,W,u.cz.far z, c⟩).elim
  · exact (u.land.chord ⟨_,u.z,S,u.za.far a, z⟩).elim
  · exact .trap4 (flipT w)
  · exact .trap2 (flipT w)
  · exact (u.land.chord ⟨_,u.z,S,u.za.far a, z⟩).elim
  · exact .trap3 (flipT w)
  · exact .trap1 (flipT w)
  · exact (u.land.chord ⟨_,u.z,S,u.za.far a, z⟩).elim
  · exact (u.land.fork _ u.z L z ⟨u.za.far a, (u.cz.back u.land.meter.loc).far c⟩).elim
  · exact (u.land.chord ⟨_,u.c,W,u.cz.far z, c⟩).elim
  · exact (u.land.chord ⟨_,u.z,S,u.za.far a, z⟩).elim
  · exact .trap5 (flipT w)
  · exact (u.land.fork _ u.c N c ⟨u.cz.far z, (u.bc.back u.land.meter.loc).far b⟩).elim
  · exact (u.land.chord ⟨_,u.b,L,u.bc.far c, b⟩).elim
  · exact (u.land.chord ⟨_,u.b,L,u.bc.far c, b⟩).elim
  · exact (u.land.chord ⟨_,u.b,L,u.bc.far c, b⟩).elim
#print axioms traplayouts

end Ring65
