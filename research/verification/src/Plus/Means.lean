import Plus.TwoBands
open Contact Poly Peel
namespace Thin
set_option maxHeartbeats 1600000
def mean (a : Band) : Rat := a.w/(a.r-a.l)
def record (f : Rat → Rat) (a : Band) := mean a*(f a.r-f a.l)
def endsAt (δ : Rat) (f : Rat → Rat) (a : Band) := f a.r*a.last δ-f a.l*a.H
def loss (a b : Band) := (1-a.r)^2/(1-b.l)
variable {k p D : Nat} {δ : Rat} {xs : List Band} {a b : Band}

theorem meanArea (u : a.valid δ) : mean a*(a.r-a.l)=
    (a.r-a.l)*a.H+δ*((a.r-a.l)^2-(a.r-a.m)^2-(a.r-a.v)^2) := by
  unfold Band.valid at u
  rw [mean,Rat.div_mul_cancel (by grind)];grind

theorem flatWeight (u : ∀ c∈xs, Band.flat c ∧ c.valid δ) (f : Rat → Rat) :
    total xs (record f)=total xs (endsAt δ f) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.forall_mem_cons] at u
    obtain ⟨⟨l,r⟩,v⟩ := u.1
    have h := meanArea v
    have e : mean c=c.H := by
      apply canc (show 0<c.r-c.l by unfold Band.valid at v;grind)
      rw [h,←l,r];grind
    rw [cons,cons,ih u.2];unfold record endsAt Band.last
    rw [e,←l,r];grind

theorem twoMeans (u : a.valid δ) (v : b.valid δ) (w : order a b) :
    mean a=a.H-δ*a.r ∧ mean b=b.H-δ*loss a b := by
  have l := meanArea u;have r := meanArea v
  unfold Band.valid at u v
  obtain ⟨l1,l2,l3,_,_,b1,b2,b3⟩ := w
  rw [l1,l2,l3] at l
  rw [b1,b2,b3] at r
  have e : loss a b*(1-b.l)=(1-a.r)^2 := Rat.div_mul_cancel (by grind)
  exact ⟨canc (show 0<a.r by grind) (by grind),canc (show 0<1-b.l by grind) (by grind)⟩

theorem fourTerms (u : a.valid δ) (v : b.valid δ) (w : order a b)
    (h : Cover k δ (a::b::xs)) (d : 0<δ) (s : ∀ c∈xs,Band.flat c ∧ c.valid δ) (f : Rat → Rat) :
    total (a::b::xs) (record f)=
    f 0*(-(k:Rat)-δ*(1-a.r))+f a.r*(δ*a.r)+f b.l*(δ*loss a b)+
    f 1*(k-δ+2*δ*(1-a.r)-δ*loss a b) := by
  have q : total (a::b::xs) (endsAt δ f)=f 1*(k-δ)-f 0*(k+δ) := ends h d f
  obtain ⟨e,g⟩ := twoMeans u v w
  obtain ⟨l1,l2,l3,_,_,b1,b2,b3⟩ := w
  rw [cons,cons,flatWeight s]
  rw [cons,cons] at q
  simp only [endsAt,Band.last,l1,l2,l3,b1,b2,b3] at q
  simp only [record,e,g,l1,b3];grind

theorem impossible (hp : IsPrime p) (ud : 0<D) (vd : D<p) (m : (p:Rat)*δ=D)
    (u : a.valid δ) (v : b.valid δ) (w : order a b)
    (h : Cover k δ (a::b::xs)) (d : 0<δ) (s : ∀ c∈xs,Band.flat c ∧ c.valid δ) : False := by
  refine incompatible (k:=k) (b:=b.l) (z:=δ*loss a b)
    (r:=k-δ+2*δ*(1-a.r)-δ*loss a b) hp ud vd m w.2.2.2.1 w.2.2.2.2.1 ?_
  intro q hq y
  rw [←fourTerms u v w h d s]
  exact O.totalList (fun _ _ => allowed hq _ _ _ _)

/-- Study 26, the projection obstruction, before specialization to any
fixed numerator or prime. Arbitrarily many ordinary pieces are allowed. -/
theorem twoExceptions (hp : IsPrime p) (ud : 0<D) (vd : D<p) (m : (p:Rat)*δ=D)
    (u : a.valid δ) (v : b.valid δ) (w : ¬a.flat) (z : ¬b.flat)
    (s : ∀ c∈xs, Band.flat c ∧ c.valid δ) (h : Cover k δ (a::b::xs)) : False := by
  have d : 0<δ := by
    have r := Rat.natCast_pos.mpr ud
    have t := Rat.natCast_pos.mpr (show 0<p by omega)
    exact small t (by grind)
  rcases arrange u v w z (fun c l => (s c l).1) h d with l|l
  · exact impossible hp ud vd m u v l h d s
  exact impossible (k:=k) hp ud vd m v u l
    (fun x => (perm (List.Perm.swap _ _ _) _).trans (h x)) d s
#print axioms twoExceptions
end Thin
