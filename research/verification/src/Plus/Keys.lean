import Plus.Assembly
import Plus.Distinct
import Plus.Legal
namespace Peel
namespace Frame
variable (f : Frame) {n : Nat}
def negTag (x : Rat) := ∃ k : Int, k%2=0 ∧ Odd ((k:Rat)*f.N*x)
def allowed (x : Rat) := (1<x ∧ f.TypeA x) ∨ f.negTag x
theorem allowB {x} (h : f.TypeB x) : f.allowed x := .inr ⟨2,rfl,by simpa using h⟩
theorem allowD {x} (h : f.TypeD x) : f.allowed x := .inr ⟨4,rfl,by simpa using h⟩
theorem mix {x y} (a : f.TypeA x) (b : f.negTag y) (h : x*y=1) : False := by
  obtain ⟨v,u,rfl⟩ := a
  obtain ⟨k,g,t⟩ := b
  apply oddEven oddOne k g
  rw [show (k:Rat)*1=v*(k*f.N*y) by rw [←h];grind]
  exact u.mul t
theorem recip (g : f.N=(n:Rat)) {x y} (a : f.allowed x) (b : f.allowed y) : x*y≠1 := by
  intro h
  rcases a with ⟨l,m⟩|u <;> rcases b with ⟨s,t⟩|v
  · have := Rat.mul_lt_mul_of_pos_right l (show 0<y by grind);grind
  · exact f.mix m v h
  · exact f.mix t u (by grind)
  · obtain ⟨k,z,a⟩ := u
    obtain ⟨p,_,b⟩ := v
    apply f.evenBlock 1 oddOne g (k*p) (by rw [Int.mul_emod,z];simp)
    rw [Rat.intCast_mul,show (k:Rat)*p*f.N*f.N*1=k*f.N*x*(p*f.N*y) by rw [←h];grind]
    exact a.mul b
end Frame

def block (X : Nat → Rat) (c : Rat) (k : Nat) :=
  ((List.range' 0 k).map fun i => strip (X i)) ++ [shape (X k) (X (k-1)) c]

theorem hit {X c k t} (ht : t ∈ block X c k) :
    (∃ i, i<k ∧ t=strip (X i)) ∨ t=shape (X k) (X (k-1)) c := by
  simp only [block,List.mem_append,List.mem_map,List.mem_range'_1,List.mem_singleton] at ht
  rcases ht with ⟨i,h,e⟩|e
  · exact .inl ⟨i,by omega,e.symm⟩
  exact .inr e

def apart (a b : List Key) := ∀ t∈a, t∈b → False
variable {f : Frame} {n : Nat}
theorem stripInj (g : f.N=(n:Rat)) {x y} (a : f.allowed x) (b : f.allowed y)
    (py : 0<y) (h : strip x = strip y) : x=y := by
  rcases (shape_eq h).2 with e|e
  · exact e.1
  exact False.elim (f.recip g a b (by rw [e.1,Rat.div_mul_cancel (by grind)]))

structure Group (f : Frame) (X : Nat → Rat) (c : Rat) (k : Nat) : Prop where
  cpos : 0<c
  pos : ∀ i, i≤k → 0<X i
  tag : ∀ i, i≤k → f.allowed (X i)
  inj : ∀ i j, i≤k → j≤k → X i=X j → i=j

variable {X Y : Nat → Rat} {c e : Rat} {k l : Nat}
theorem Group.unique (a : Group f X c k) (g : f.N=(n:Rat)) : (block X c k).Nodup := by
  rw [List.nodup_iff_pairwise_ne,block,List.pairwise_append,List.pairwise_map]
  refine ⟨?_,by simp,?_⟩
  · have u := List.nodup_iff_pairwise_ne.mp (List.nodup_range' (s:=0) (n:=k) (step:=1) (by decide))
    apply List.Pairwise.imp_of_mem _ u
    intro i j hi hj ne eq
    simp only [List.mem_range'_1] at hi hj
    exact ne (a.inj i j (by omega) (by omega)
      (stripInj g (a.tag i (by omega)) (a.tag j (by omega)) (a.pos j (by omega)) eq))
  · intro t ht v hv eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    obtain rfl := List.mem_singleton.mp hv
    have := (shape_eq eq).1;have := a.cpos;grind
theorem Group.sep (a : Group f X c k) (b : Group f Y e l) (g : f.N=(n:Rat))
    (ex : ∀ i j, i≤k → j≤l → X i≠Y j) : apart (block X c k) (block Y e l) := by
  intro t u v
  have := a.cpos;have := b.cpos
  rcases hit u with ⟨i,ii,rfl⟩|rfl <;> rcases hit v with ⟨j,jj,h⟩|h
  · exact ex i j (by omega) (by omega)
      (stripInj g (a.tag i (by omega)) (b.tag j (by omega)) (b.pos j (by omega)) h)
  · have := (shape_eq h).1;grind
  · have := (shape_eq h).1;grind
  · rcases (shape_eq h).2 with p|p
    · exact ex k l (by omega) (by omega) p.1
    · exact ex k (l-1) (by omega) (by omega) p.1
theorem Group.unit (a : Group f X c k) (g : f.N=(n:Rat)) : shape 1 1 0 ∉ block X c k := by
  intro u
  rcases hit u with ⟨i,ii,h⟩|h
  · have e : X i=1 := by have := (shape_eq h).2;grind
    have t := a.tag i (by omega)
    exact f.recip g t t (by rw [e];grind)
  · have := (shape_eq h).1;have := a.cpos;grind

theorem Group.outer (_a : Group f X c k) {x y p : Rat} (hp : 0<p)
    (b : c≠p ∨ (X k<x ∧ X (k-1)<x)) : shape x y p ∉ block X c k := by
  intro u
  rcases hit u with ⟨i,ii,h⟩|h
  · have := (shape_eq h).1;grind
  · have := shape_eq h;grind
end Peel
