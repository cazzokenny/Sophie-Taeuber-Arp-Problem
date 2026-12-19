import Plus.Ring65Sieve
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

structure Five where
  center : Nat
  bottom : Nat
  right : Nat
  top : Nat
  left : Nat
  deriving DecidableEq

def Five.legal (w : Five) (k : Nat) :=
  0<w.center ∧ 0<w.bottom ∧ 0<w.right ∧ 0<w.top ∧ 0<w.left ∧
    w.center+w.bottom+w.right+w.top+w.left=k

def orders (k : Nat) :=
  (List.range (k-1)).flatMap (fun d =>
    (List.range d).flatMap (fun c =>
      (List.range c).flatMap (fun b =>
        (List.range b).map (fun a => Five.mk (a+1) (b-a) (c-b) (d-c) (k-1-d)))))

theorem orderMem (w : Five) : w∈orders k ↔ w.legal k := by
  simp only [orders,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨d,u,c,v,b,o,a,t,rfl⟩;simp only [Five.legal];omega
  obtain ⟨i,j,l,m,n⟩ := w
  intro h;simp only [Five.legal] at h
  exact ⟨i+j+l+m-1,by omega,i+j+l-1,by omega,i+j-1,by omega,i-1,by omega,
    by simp only [Five.mk.injEq];omega⟩

theorem Balance.orders {r a b c d : Int} (u : Balance s k r a b c d) :
    ∃w∈Ring65.orders k,Fee s k w.center r ∧ Fee s k w.bottom a ∧
      Fee s k w.right b ∧ Fee s k w.top c ∧ Fee s k w.left d := by
  obtain ⟨i,j,l,m,n,t,p,q,x,y,z⟩ := u
  exact ⟨⟨i,j,l,m,n⟩,(orderMem _).mpr ⟨p.1,q.1,x.1,y.1,z.1,t⟩,p,q,x,y,z⟩

theorem orderUnique (k : Nat) : (orders k).Nodup := by
  unfold List.Nodup orders
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro d hd
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro c hc
      apply List.pairwise_flatMap.mpr
      refine ⟨?_,?_⟩
      · intro b hb
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp_of_mem (fun _ _ u e => u (by
          have := congrArg Five.center e;simp only at this;omega)) List.nodup_range
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      simp only [List.mem_map,List.mem_range]
      rintro i j _ _ u _ ⟨a,f,rfl⟩ _ ⟨b,g,rfl⟩ e
      simp only [Five.mk.injEq] at e;omega
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    simp only [List.mem_flatMap,List.mem_map,List.mem_range]
    rintro i j _ _ u _ ⟨a,f,b,l,rfl⟩ _ ⟨c,g,e,m,rfl⟩ eq
    simp only [Five.mk.injEq] at eq;omega
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  simp only [List.mem_flatMap,List.mem_map,List.mem_range]
  rintro i j _ _ u _ ⟨a,f,b,l,c,v,rfl⟩ _ ⟨r,g,e,m,w,h,rfl⟩ eq
  simp only [Five.mk.injEq] at eq;omega

theorem weightCount : (orders 10).length=126 ∧ (orders 11).length=210 ∧
    (orders 13).length=495 ∧ (orders 17).length=1820 := by decide +kernel

def batches (l : Nat → List (Shape × Flags)) (k : Nat) := (l k).length*(orders k).length
def volume (l : Nat → List (Shape × Flags)) :=
  batches l 10+batches l 11+batches l 13+batches l 17

theorem initialVolume : volume (fun _ => registry)=214731 := by
  obtain ⟨a,b,c,d⟩ := weightCount
  simp only [volume,batches,total,a,b,c,d]

theorem afterVolume : volume remaining=196669 := by
  obtain ⟨a,b,c,d⟩ := weightCount
  simp only [volume,batches,a,b,c,d,remainingCount (show Narrow04.Index 10 from .inl rfl),
    remainingCount (show Narrow04.Index 11 from .inr (.inl rfl)),
    remainingCount (show Narrow04.Index 13 from .inr (.inr (.inl rfl))),
    remainingCount (show Narrow04.Index 17 from .inr (.inr (.inr rfl)))]
  decide
#print axioms orderMem
#print axioms weightCount
#print axioms afterVolume

end Ring65
