import Plus.More67Parts
namespace More67
open Narrow
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {a b i j u v s t q c d e f x y m : Nat}

def squareTable (m : Nat) : List Nat :=
  if m=32 then [0,1,4,9,16,17,25] else
  if m=3 then [0,1] else
  if m=5 then [0,1,4] else
  if m=7 then [0,1,2,4] else
  if m=11 then [0,1,3,4,5,9] else []

def Valid (m : Nat) := 1<m ∧ ∀i∈List.range m,i*i%m∈squareTable m

theorem inTable (p : Valid m) (w : Nat) : w^2%m∈squareTable m := by
  have : 1<m := p.1
  rw [Nat.pow_two,Nat.mul_mod]
  exact p.2 _ (List.mem_range.mpr (Nat.mod_lt _ (by omega)))

def prodCheck (n : Nat) : Bool :=
  (squareTable 5).contains (n%5) && (squareTable 7).contains (n%7) &&
  (squareTable 11).contains (n%11)

theorem prodPass (w : Sq x) : prodCheck x = true := by
  obtain ⟨r,rfl⟩ := w
  simp only [prodCheck,Bool.and_eq_true,List.contains_iff_mem]
  exact ⟨⟨inTable (m:=5) (by unfold Valid;decide) r,inTable (m:=7) (by unfold Valid;decide) r⟩,
    inTable (m:=11) (by unfold Valid;decide) r⟩

def shifts (m a : Nat) := (squareTable m).map (fun z => a*z%m)

theorem inShifts (p : Valid m) (h : ∃w,x=c*w^2) : x%m∈shifts m c := by
  obtain ⟨w,rfl⟩ := h
  exact List.mem_map.mpr ⟨_,inTable p w,by rw [Nat.mul_mod c (w^2%m),Nat.mod_mod,←Nat.mul_mod]⟩

def localPass (m p i j c d e f : Nat) : Bool :=
  (shifts m c).any fun u => (shifts m d).any fun v =>
    (!(u%p==0 && v%p==0)) && (shifts m e).contains ((u+v)%m) &&
    (shifts m f).any fun t => (t+j*u)%m==i*v%m && (!(m==32) || (u+v)*t%32==0)

theorem localTrue {p : Nat} (vm : Valid m) (l : 1<p) (h : p∣m)
    (Q : Quad a b i j u v s t) (R : Parts u v s t c d e f)
    (w : 32∣s*t) : localPass m p i j c d e f=true := by
  refine List.any_eq_true.mpr ⟨_,inShifts vm R.U,List.any_eq_true.mpr ⟨_,inShifts vm R.V,?_⟩⟩
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,beq_iff_eq,
    List.contains_iff_mem,List.any_eq_true,Bool.or_eq_true]
  have ms : (u%m+v%m)%m=s%m := by rw [←Nat.add_mod,Q.sum]
  refine ⟨⟨?_,ms.symm ▸ inShifts vm R.S⟩,_,inShifts vm R.T,?_,?_⟩
  · have hd (x : Nat) : x%m%p=x%p := Nat.mod_mod_of_dvd x h
    by_cases z : u%p=0
    · have v0 : v%p≠0 := by
        intro g
        have d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero z) (Nat.dvd_of_mod_eq_zero g)
        rw [Q.cop.gcd_eq_one] at d
        exact (Nat.ne_of_gt l) (Nat.eq_one_of_dvd_one d)
      simp [hd,v0]
    simp [hd,z]
  · rw [Nat.add_mod,Nat.mod_mod,Nat.mul_mod j,Nat.mod_mod,←Nat.mul_mod,←Nat.add_mod,
      Q.gap,Nat.mul_mod i v,Nat.mul_mod i (v%m),Nat.mod_mod]
  · by_cases z : m=32
    · subst m;right
      rw [Nat.mul_mod,ms,Nat.mod_mod,←Nat.mul_mod,Nat.mod_eq_zero_of_dvd w]
    exact .inl (by simp [z])

def branches : List Nat := [1,2]

def badEven (c d e f : Nat) : Bool :=
  branches.all fun i => branches.all fun j =>
    !(localPass 3 3 i j c d e f && localPass 32 2 i j c d e f)

def products : List Nat := [1,2,3,4,6,9,12,18,36].map (prime * ·)

def table : Bool :=
  large.all fun c => large.all fun d => small.all fun e => small.all fun f =>
    !(prodCheck (6*prime*c*d*e*f)) || ((products.contains (c*d)) && badEven c d e f)

theorem table_ok : table=true := by decide +kernel
end More67
