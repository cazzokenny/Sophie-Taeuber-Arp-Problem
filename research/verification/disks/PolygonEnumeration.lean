import BoundaryRecursion

/- 1. Junction -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}

def way (v : V) : Box → List Box → Box → Prop
  | a,[],b => Follows v a b
  | a,x::l,b => Follows v a x ∧ way v x l b

theorem extend (h : way v a l b) (t : Follows v b x) : way v a (l++[b]) x := by
  induction l generalizing a with
  | nil => exact ⟨h,t⟩
  | cons p l ih => exact ⟨h.1,ih h.2⟩

theorem past (h : way v a l b) (m : x∈l++[b]) :
    ∃p∈a::l,Follows v p x := by
  induction l generalizing a with
  | nil =>
    have : x=b := by simpa using m
    subst x;exact ⟨a,List.mem_cons_self,h⟩
  | cons y l ih =>
    rcases List.mem_cons.mp m with eq|i
    · subst x; exact ⟨a,List.mem_cons_self,h.1⟩
    obtain ⟨p,k,r⟩ := ih h.2 i
    exact ⟨_,List.mem_cons_of_mem _ k,r⟩

theorem future (h : way v a l b) (m : x∈a::l) :
    ∃p∈l++[b],Follows v x p ∧ (x,p)∈pairs (path a l b) := by
  induction l generalizing a with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨b,by simp,h,List.mem_cons_self⟩
  | cons y l ih =>
    rcases List.mem_cons.mp m with eq|i
    · subst x; exact ⟨y,List.mem_cons_self,h.1,List.mem_cons_self⟩
    obtain ⟨p,k,r,t⟩ := ih h.2 i
    exact ⟨p,List.mem_cons_of_mem _ k,r,List.mem_cons_of_mem _ t⟩

theorem inWay (h : way v a l b) (t : (p,q)∈pairs (path a l b)) :
    Follows v p q := by
  induction l generalizing a with
  | nil =>
    change (p,q)∈[(a,b)] at t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp t)
    exact h
  | cons y l ih =>
    change (p,q)∈(a,y)::pairs (path y l b) at t
    rcases List.mem_cons.mp t with eq|t
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact h.1
    exact ih h.2 t

theorem pairMembers {A : List α} {p q : α} (h : (p,q)∈pairs A) :
    p∈A ∧ q∈A := by
  induction A with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil => contradiction
    | cons y l =>
      rw [pairs,List.mem_cons] at h
      rcases h with eq|t
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        simp
      exact ⟨List.mem_cons_of_mem _ (ih t).1,List.mem_cons_of_mem _ (ih t).2⟩

theorem extendLoop (cy : Face70.Loop ps v) (n : Nat) :
    ∀{a l b},Simple ps a l b → way v a l b → touch b v →
      ps.length < (path a l b).length+n →
      ∃l b,Simple ps a l b ∧ way v a l b ∧ Follows v b a := by
  induction n with
  | zero =>
    intro a l b h _ _ o
    have := subsetLength h.nd h.sub; omega
  | succ n ih =>
    intro a l b h p e len
    obtain ⟨x,m,t⟩ := cy.leave b h.back e
    by_cases eq : x=a
    · subst x; exact ⟨_,_,h,p,t⟩
    have w : x∉l++[b] := by
      intro i
      obtain ⟨q,j,z⟩ := past p i
      obtain ⟨k,d⟩ := complement h j
      exact d (cy.backwards _ m _ k _ h.back z t)
    have h0 := h.add (x:=x) (fun z => w (List.mem_append_left _ z)) eq
      (fun u => w (List.mem_append_right _ (List.mem_singleton.mpr u))) m
    apply ih h0 (extend p t) (cy.ends _ h.back _ m t).2.1
    rw [extended,List.length_append];simp only [List.length_cons,List.length_nil];omega

structure Wheel (ps : List Box) (v : V) (a : Box) (l : List Box) (b : Box) : Prop where
  good : Simple ps a l b
  steps : way v a l b
  close : Follows v b a

theorem ringAt (cy : Face70.Loop ps v) (m : a∈ps) (x : touch a v) :
    ∃l b,Wheel ps v a l b := by
  obtain ⟨b,n,y⟩ := cy.leave _ m x
  obtain ⟨_,z,r⟩ := cy.ends _ m _ n y
  have nd : Simple ps a [] b :=
    ⟨by simp [path,r.1],by simp [path,m,n]⟩
  obtain ⟨l,b,i,j,k⟩ := extendLoop cy ps.length nd y z (by simp [path])
  exact ⟨_,_,i,j,k⟩

end Polygon72

/- 2. Corners -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}


theorem Wheel.members (cy : Face70.Loop ps v) (z0 : Wheel ps v a l b)
    (m : p∈ps) : p∈path a l b ↔ touch p v := by
  have a0 := (cy.ends _ z0.good.back _ z0.good.front z0.close).2.1
  constructor
  · intro i
    rcases List.mem_cons.mp i with e|t
    · subst p;exact a0
    obtain ⟨x,_,u⟩ := past z0.steps t
    exact (Face70.endsOf u).2.1
  intro i
  have y := cy.connected _ z0.good.front _ m a0 i
  clear m i
  induction y with
  | start => exact List.mem_cons_self
  | @more x h _ m n j ih =>
    rcases List.mem_append.mp (show x∈(a::l)++[b] from ih) with o|o
    · obtain ⟨t,k,u,_⟩ := future z0.steps o
      have mem : t∈path a l b := List.mem_cons_of_mem _ k
      exact (cy.forwards _ m _ (z0.good.sub mem) _ n u j) ▸ mem
    obtain rfl := List.mem_singleton.mp o
    have e := cy.forwards _ m _ z0.good.front _ n z0.close j
    rw [←e]; exact List.mem_cons_self

theorem Wheel.length (cy : Face70.Loop ps v) (z0 : Wheel ps v a l b) (n : ps.Nodup) :
    3≤(path a l b).length ∧ (path a l b).length≤6 := by
  have u : valence ps v=(path a l b).length := by
    rw [valence,←deltaSum (m:=path a l b) n (fun p => p) (fun _ i => z0.good.sub i)]
    apply changeTot;intro x m
    rw [← Wheel.members cy z0 m]
    have t := Net45.delta z0.good.nd x
    simpa only [eq_comm (a:=x)] using t.symm
  have := cy.extent; omega

theorem Wheel.stepsIff (cy : Face70.Loop ps v) (z0 : Wheel ps v a l b)
    (m : p∈ps) (n : q∈ps) :
    Follows v p q ↔ (p,q)∈pairs (path a l b) ∨ (p=b ∧ q=a) := by
  constructor
  · intro e0
    have o := (Wheel.members cy z0 m).mpr (Face70.endsOf e0).1
    rcases List.mem_append.mp (show p∈(a::l)++[b] from o) with i|i
    · obtain ⟨x,j,t,k⟩ := future z0.steps i
      have mx : x∈ps := z0.good.sub (List.mem_cons_of_mem _ j)
      exact .inl (cy.forwards _ m _ mx _ n t e0 ▸ k)
    obtain rfl := List.mem_singleton.mp i
    exact .inr ⟨rfl,cy.forwards _ m _ n _ z0.good.front e0 z0.close⟩
  rintro (j|⟨rfl,rfl⟩)
  · exact inWay z0.steps j
  exact z0.close

theorem tailPairs {a : Box} {l : List Box} :
    (p,q)∈pairs (a::l) ↔ (p=a ∧ l.head?=some q) ∨ (p,q)∈pairs l := by
  cases l with
  | nil => simp [pairs]
  | cons x l =>
    rw [pairs,List.mem_cons]
    simp only [Prod.mk.injEq,List.head?_cons,Option.some.injEq]
    grind

theorem Wheel.slice (cy : Face70.Loop ps v) (z0 : Wheel ps v (f v) l b)
    (p q : Box) : (p,q)∈pairs (l++[b]) ↔ Slice ps f v p q := by
  constructor
  · intro i
    obtain ⟨x,y⟩ := pairMembers i
    have z := (List.nodup_cons.mp z0.good.nd).1
    have t := (tailPairs (a:=f v)).mpr (.inr i)
    exact ⟨z0.good.sub (List.mem_cons_of_mem _ x),z0.good.sub (List.mem_cons_of_mem _ y),
      fun e => z (e ▸ x),fun e => z (e ▸ y),inWay z0.steps t⟩
  rintro ⟨m,n,ne,d,r⟩
  rcases (Wheel.stepsIff cy z0 m n).mp r with u|u
  · exact (tailPairs.mp u).resolve_left (fun h => ne h.1)
  exact (d u.2).elim

end Polygon72

/- 3. Labels -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}

def pos (xs : List Box) (p : Box) := xs.idxOf p

theorem lookup (m : p∈ys) : ys[pos ys p]?=some p := by
  unfold pos
  induction ys with
  | nil => contradiction
  | cons x l ih =>
    by_cases t : x=p
    · subst x; simp
    have u := (List.mem_cons.mp m).resolve_left (Ne.symm t)
    simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr t,ih u]

theorem number (n : ys.Nodup) (m : ys[i]?=some p) : pos ys p=i := by
  unfold pos
  induction ys generalizing i with
  | nil => simp at m
  | cons x l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp n
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at m
      subst x; simp
    | succ j =>
      rw [List.getElem?_cons_succ] at m
      have t : x≠p := by
        intro k; subst x; exact ne (List.mem_iff_getElem?.mpr ⟨_,m⟩)
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr t,ih nd m]

theorem inj (m : p∈ys) (n : q∈ys) (eq : pos ys p=pos ys q) : p=q := by
  have y := lookup m
  rw [eq,lookup n] at y
  exact (Option.some.inj y).symm

theorem mapNodup (h : l⊆ys) (n : l.Nodup) : (l.map (pos ys)).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_subset] at h
    rw [List.map_cons,List.nodup_cons]
    obtain ⟨ne,k⟩ := List.nodup_cons.mp n
    refine ⟨?_,ih h.2 k⟩
    intro u;obtain ⟨p,i,e0⟩ := List.mem_map.mp u
    exact ne ((inj (h.2 i) h.1 e0) ▸ i)

theorem keyTurn (a b d : Nat) (ab : a≠b) (ad : a≠d) (_bd : b≠d) :
    key (a,b,d)=key (b,d,a) := by
  simp only [key]
  repeat' first | split | grind

theorem keySpin (t : Face) : key t∈rotations t := by
  obtain ⟨a,b,d⟩ := t
  simp only [key,rotations,List.mem_cons,List.not_mem_nil]
  split <;> (try split) <;> grind

theorem sameKey (h : key (i,j,e)=key t) : (i,j,e)∈rotations t := by
  have m := keySpin (i,j,e)
  rw [h] at m
  have n := keySpin t
  obtain ⟨a,b,d⟩ := t
  simp only [rotations,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at m n ⊢
  rcases m with m|m|m|m <;> rcases n with n|n|n|n <;> grind

theorem keyContains (t : Face) (n : Nat) : n∈labels (key t) ↔ n∈labels t := by
  have m := keySpin t
  simp only [rotations,List.mem_cons,List.not_mem_nil] at m
  rcases m with h|h|h|h <;> try contradiction
  all_goals rw [h] <;> simp [labels] <;> grind

def token (ys : List Box) (a b d : Box) : Face := key (pos ys a,pos ys b,pos ys d)

theorem readKey (n : ys.Nodup) (h : Reads ys t a b d)
    (ab : a≠b) (ad : a≠d) (bd : b≠d) : key t=token ys a b d := by
  have m := h.vertices a (by simp)
  have r := h.vertices b (by simp)
  have s := h.vertices d (by simp)
  have x := keyTurn (pos ys a) (pos ys b) (pos ys d)
    (fun z => ab (inj m r z)) (fun z => ad (inj m s z)) (fun z => bd (inj r s z))
  have y := keyTurn (pos ys b) (pos ys d) (pos ys a)
    (fun z => bd (inj r s z)) (fun z => ab (inj m r z.symm)) (fun z => ad (inj m s z.symm))
  obtain ⟨i,j,e⟩ := t
  obtain ⟨l,r,t,h1,h2,h3,k⟩ := h
  have i1 : pos ys l=i := number n h1
  have j1 : pos ys r=j := number n h2
  have e1 : pos ys t=e := number n h3
  subst i j e
  unfold token
  rcases k with k|k|k <;> obtain ⟨rfl,rfl,rfl⟩ := k <;> grind

end Polygon72

/- 4. Options -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}

variable {A : Word} {B : Faces}

theorem keyTwice (t : Face) : key (key t)=key t := by
  obtain ⟨a,b,d⟩ := t
  generalize h : key (a,b,d)=w
  simp only [key] at h
  split at h
  · subst w; simp only [key];grind
  split at h <;> subst w <;> simp only [key] <;> grind

theorem normalizeKeys (u : Word) : keys (normalize u)=keys u := by
  match u with
  | [] | [_] | [_,_] | _::_::_::_::_ => rfl
  | [a,b,d] =>
    change [key (key (a,b,d))]=[key (a,b,d)]
    rw [keyTwice]

theorem normalizeMem (u : Word) (i : Nat) : i∈normalize u ↔ i∈u := by
  match u with
  | [] | [_] | [_,_] | _::_::_::_::_ => exact Iff.rfl
  | [a,b,d] => exact keyContains (a,b,d) i

theorem normalizePerm (u : Word) : u.Perm (normalize u) := by
  match u with
  | [] | [_] | [_,_] | _::_::_::_::_ => exact .refl _
  | [a,b,d] =>
    have n := keySpin (a,b,d)
    simp only [rotations,List.mem_cons,List.not_mem_nil] at n
    rw [normalize]
    rcases n with h|h|h|h
    · rw [h];exact .refl _
    · rw [h];exact (List.perm_middle (l₁:=[b,d]) (l₂:=[]) (a:=a)).symm
    · rw [h];exact List.perm_middle (l₁:=[a,b]) (l₂:=[]) (a:=d)
    contradiction

theorem validIff (u : Word) : validWord u=true ↔ u.Nodup := by
  induction u with
  | nil => simp [validWord]
  | cons x l ih =>
    rw [validWord,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,ih,List.nodup_cons]
    simp

theorem reachOK (R : Faces) (n a b : Nat) (u : List Nat)
    (l : u.length≤n) (h : ∀p q,(p,q)∈pairs (b::u) → (a,p,q)∈R) :
    b::u∈reach R n a b := by
  induction n generalizing b u with
  | zero =>
    have e : u=[] := by simpa using l
    subst u; exact List.mem_cons_self
  | succ n ih =>
    rw [reach]
    cases u with
    | nil => exact List.mem_append_left _ List.mem_cons_self
    | cons d r =>
      have i := h b d List.mem_cons_self
      have k := ih d r (by simp at l;omega)
        (fun p q t => h p q (List.mem_cons_of_mem _ t))
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨_,i,?_⟩
      simp [k]

theorem fanToList (a : Nat) (l : List Nat)
    (e : keys (a::l) ⊆ F.map key) (p q : Nat) (i : (p,q)∈pairs l) :
    (a,p,q)∈F.flatMap rotations := by
  have t : key (a,p,q)∈keys (a::l) :=
    List.mem_map.mpr ⟨(a,p,q),List.mem_map.mpr ⟨(p,q),i,rfl⟩,rfl⟩
  obtain ⟨s,m,x⟩ := List.mem_map.mp (e t)
  exact List.mem_flatMap.mpr ⟨s,m,sameKey x.symm⟩

theorem buildOption (u : Word) (len : 3≤u.length ∧ u.length≤6)
    (n : u.Nodup) (e : keys u ⊆ F.map key) : normalize u∈options F := by
  match u with
  | [] | [_] | [_,_] => simp at len
  | [a,b,d] =>
    have t : key (a,b,d)∈keys [a,b,d] := List.mem_cons_self
    obtain ⟨s,m,x⟩ := List.mem_map.mp (e t)
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨_,m,congrArg labels x⟩
  | a::b::d::x::l =>
    apply List.mem_append_right
    apply List.mem_filter.mpr
    refine ⟨?_,by rw [Bool.and_eq_true];exact ⟨by simp [normalize],(validIff _).mpr n⟩⟩
    have all := fanToList a (b::d::x::l) e
    apply List.mem_flatMap.mpr
    refine ⟨_,all b d List.mem_cons_self,List.mem_map.mpr ⟨d::x::l,?_,rfl⟩⟩
    apply reachOK
    · simp only [List.length_cons] at len ⊢;omega
    exact fun p q i => all _ _ (List.mem_cons_of_mem _ i)

end Polygon72

/- 5. Sites -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}

def spelling (ys : List Box) (a : Box) (l : List Box) (b : Box) : Word :=
  (path a l b).map (pos ys)

theorem pairsMap {α β : Type} (g : α → β) (L : List α) :
    pairs (L.map g)=(pairs L).map (fun z => (g z.1,g z.2)) := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons x l =>
      rw [List.map_cons,List.map_cons,pairs,pairs,List.map_cons]
      exact congrArg ((g a,g x)::·) ih

theorem spellingKeys (u : Face70.Loop ps v) (g : Wheel ps v (f v) l b)
    (ys : List Box) (z : Face) :
    z∈keys (spelling ys (f v) l b) ↔
      ∃p q,Slice ps f v p q ∧ token ys (f v) p q=z := by
  simp only [spelling,path,List.map_cons,keys,fan,pairsMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨_,⟨⟨p,q⟩,i,rfl⟩,rfl⟩,rfl⟩
    exact ⟨p,q,(Wheel.slice u g p q).mp i,rfl⟩
  rintro ⟨p,q,t,rfl⟩
  exact ⟨_,⟨_,⟨(p,q),(Wheel.slice u g p q).mpr t,rfl⟩,rfl⟩,rfl⟩

theorem spellingMember (cy : Face70.Loop ps v) (g : Wheel ps v a l b)
    (s0 : ps ⊆ ys) (m : p∈ps) :
    pos ys p∈spelling ys a l b ↔ touch p v := by
  rw [spelling,List.mem_map,←Wheel.members cy g m]
  constructor
  · rintro ⟨x,i,t⟩
    exact inj (s0 (g.good.sub i)) (s0 m) t ▸ i
  exact fun i => ⟨p,i,rfl⟩

theorem tokenReads (u : Slice ps f v b d) (n : ys.Nodup) (h : Reads ys t (f v) b d) :
    key t=token ys (f v) b d :=
  readKey n h (Ne.symm u.2.2.1) (Ne.symm u.2.2.2.1) u.2.2.2.2.1

theorem tokenOn (m : a∈ys) (n : b∈ys) (s0 : d∈ys) (j : x∈ys) :
    pos ys x∈labels (token ys a b d) ↔ x=a ∨ x=b ∨ x=d := by
  rw [token,keyContains]
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
  have e := inj j m;have e' := inj j n;have e'' := inj j s0
  grind

theorem tokenDistinct (h : Complex s k ps c f) (s0 : ps⊆ys)
    (i : v∈c.nodes) (j : w∈c.nodes) (u : Slice ps f v b d) (z : Slice ps f w o x)
    (eq : token ys (f v) b d=token ys (f w) o x) : v=w ∧ b=o ∧ d=x := by
  apply h.distinct _ i _ j _ _ _ _ u z
  intro p
  have m := s0 (h.input.centers _ i).1
  have n := s0 (h.input.centers _ j).1
  have a := s0 u.1
  have b0 := s0 u.2.1
  have a' := s0 z.1
  have b' := s0 z.2.1
  by_cases k : p∈ys
  · unfold OnTriangle
    rw [←tokenOn m a b0 k,←tokenOn n a' b' k,eq]
  unfold OnTriangle;grind

/-- Numbered polygons retain their junction correspondence, their cyclic
order up to the triangular rotation and their exact set of fan keys. -/
structure SiteMap (ps ys : List Box) (c : Graph) (f : V → Box) (A : V → Word) : Prop where
  localWord : ∀v∈c.nodes,∃l b,Wheel ps v (f v) l b ∧ A v=normalize (spelling ys (f v) l b)
  covers : ∀v∈c.nodes,∀z,z∈keys (A v) ↔ ∃p q,Slice ps f v p q ∧ token ys (f v) p q=z
  occurs : ∀v∈c.nodes,∀p∈ps,pos ys p∈A v ↔ touch p v
  unique : ∀v∈c.nodes,∀w∈c.nodes,∀z,z∈keys (A v) → z∈keys (A w) → v=w

theorem buildMap (h : Complex s k ps c f) (s0 : ps⊆ys) :
    ∃A,SiteMap ps ys c f A := by
  classical
  have one (v : V) : ∃u : Word, v∈c.nodes →
      ∃l b,Wheel ps v (f v) l b ∧ u=normalize (spelling ys (f v) l b) := by
    by_cases m : v∈c.nodes
    · obtain ⟨l,b,x⟩ := ringAt (h.loops _ m) (h.input.centers _ m).1 (h.input.centers _ m).2
      exact ⟨_,fun _ => ⟨_,_,x,rfl⟩⟩
    exact ⟨[],fun i => (m i).elim⟩
  let A := fun v => Classical.choose (one v)
  have get (v : V) (i : v∈c.nodes) := Classical.choose_spec (one v) i
  have keys0 (v) (i : v∈c.nodes) (z : Face) :
      z∈keys (A v) ↔ ∃p q,Slice ps f v p q ∧ token ys (f v) p q=z := by
    obtain ⟨l,b,t,e⟩ := get _ i
    unfold A
    rw [e,normalizeKeys,spellingKeys (h.loops _ i) t]
  refine ⟨A,get,keys0,?_,?_⟩
  · intro v i p m
    obtain ⟨l,b,t,e⟩ := get _ i
    unfold A
    rw [e,normalizeMem,spellingMember (h.loops _ i) t s0 m]
  intro v i w j z t u
  obtain ⟨b,d,r,p⟩ := (keys0 _ i z).mp t
  obtain ⟨l,r0,y,k⟩ := (keys0 _ j z).mp u
  exact (tokenDistinct h s0 i j r y (p.trans k.symm)).1

end Polygon72

/- 6. Initial -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}

variable {A : V → Word} {vs : List V}

def Contains (A : V → Word) (vs : List V) (F : Faces) :=
  ∀z,z∈F ↔ ∃v∈vs,z∈keys (A v)

theorem firstSet (n : ys.Nodup) (m : SiteMap ps ys c f A)
    (cp : Copies c f (Slice ps f) ys F) : Contains A c.nodes (F.map key) := by
  intro z;rw [List.mem_map]
  constructor
  · rintro ⟨t,i,rfl⟩
    obtain ⟨v,j,b,d,u,r⟩ := cp.sound t i
    exact ⟨v,j,(m.covers _ j _).mpr ⟨b,d,u,(tokenReads u n r).symm⟩⟩
  rintro ⟨v,j,k⟩
  obtain ⟨b,d,u,rfl⟩ := (m.covers _ j _).mp k
  obtain ⟨t,i,r⟩ := cp.all _ j _ _ u
  exact ⟨t,i,tokenReads u n r⟩

theorem available (h : Complex s k ps c f) (s0 : ps⊆ys) (m : SiteMap ps ys c f A)
    (e : Contains A c.nodes (F.map key)) (i : v∈c.nodes) :
    A v∈options F := by
  obtain ⟨l,b,g,eq⟩ := m.localWord _ i
  rw [eq]
  apply buildOption
  · rw [spelling,List.length_map]
    exact Wheel.length (h.loops _ i) g h.input.placed.toDivision.nodup
  · exact mapNodup (List.Subset.trans g.good.sub s0) g.good.nd
  intro t u
  apply (e t).mpr
  exact ⟨_,i,by rw [eq,normalizeKeys];exact u⟩

theorem containsPoint (h : Complex s k ps c f) (s0 : ps⊆ys) (m : SiteMap ps ys c f A)
    (i : v∈c.nodes) (j : p∈ps) (x : touch p v) :
    ∃z∈keys (A v),pos ys p∈labels z := by
  obtain ⟨q,n,t⟩ := (h.loops _ i).leave _ j x
  obtain ⟨b,d,r,u⟩ := fromWing (f:=f) h.input.placed i j n (.inl t)
  refine ⟨_,(m.covers _ i _).mpr ⟨b,d,r,rfl⟩,?_⟩
  rw [tokenOn (s0 (h.input.centers _ i).1) (s0 r.1) (s0 r.2.1) (s0 j)]
  unfold Uses at u;grind

theorem nonemptyKeys (h : Complex s k ps c f) (s0 : ps⊆ys) (m : SiteMap ps ys c f A)
    (i : v∈c.nodes) : ∃z,z∈keys (A v) := by
  obtain ⟨z,t,_⟩ := containsPoint h s0 m i (h.input.centers _ i).1 (h.input.centers _ i).2
  exact ⟨z,t⟩

theorem siteBound (h : Complex s k ps c f) (s0 : ps⊆ys) (m : SiteMap ps ys c f A)
    (e : Contains A c.nodes (F.map key)) :
    c.nodes.length≤F.length := by
  have get (v) (i : v∈c.nodes) : 1 ≤ tot (F.map key) (fun z => tag (z∈keys (A v))) := by
    obtain ⟨z,t⟩ := nonemptyKeys h s0 m i
    exact someTag ((e _).mpr ⟨v,i,t⟩) t
  have b := minTot get
  rw [oneTot,swapTot] at b
  have t (z) (_ : z∈F.map key) :
      tot c.nodes (fun v => tag (z∈keys (A v)))≤1 := by
    rw [once (h.input.placed.placed _ List.mem_cons_self).nv _
      (fun _ i _ j => m.unique _ i _ j z)]
    exact (boundsTag _).2
  have u := minTot t
  rw [oneTot,List.length_map] at u
  omega

end Polygon72

/- 7. Capacity -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}

variable {A : V → Word} {vs : List V}

noncomputable def inc (M : MapWords) (j : Nat) := tot M (fun u => tag (j∈u))

theorem incCount (M : MapWords) (j : Nat) :
    inc M j = ((M.filter (fun u => u.contains j)).length:Int) := by
  unfold inc
  induction M with
  | nil => rfl
  | cons u M ih =>
    rw [List.filter_cons,consTot,ih]
    split
    · rename_i h
      rw [yes (List.contains_iff_mem.mp h),List.length_cons];omega
    rename_i h
    rw [no (fun i => h (List.contains_iff_mem.mpr i)),Int.zero_add]

theorem enoughIff (r k : Nat) (M : MapWords) :
    enough r k M=true ↔ ∀i,r≤i → i<k → 4≤inc M i := by
  simp only [enough,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,incCount]
  constructor
  · intro h i m n
    have := h i n;omega
  intro h i m; by_cases e : i<r
  · exact .inl e
  have := h i (by omega) m
  exact .inr (by omega)

theorem splitInc (M N : MapWords) (i : Nat) :
    inc (M++N) i = inc M i + inc N i := by
  simp only [incCount,List.filter_append,List.length_append,Int.natCast_add]

theorem incMap {α : Type} (l : List α) (B : α → Word) (i : Nat) :
    inc (l.map B) i=tot l (fun v => tag (i∈B v)) := by
  unfold inc;induction l <;> simp_all

theorem innerSites (h : Complex s k ps c f) (m : p∈ps) (a0 : Core s p) :
    4 ≤ tot c.nodes (fun v => tag (touch p v)) := by
  have get (q) (n : q∈ps) : tag (Neighbors p q)≤tot c.nodes (fun v => tag (Follows v p q)) := by
    by_cases j : Neighbors p q
    · rw [yes j]
      obtain ⟨t,_,y,_,_⟩ := Face70.bothFaces h.input.placed m n j
      cases t with
      | none => exact (a0.no (h.input.ring.links _ m _ n y.2).1).elim
      | some v => exact someTag (P:=fun v => Follows v p q) (x:=v) y.1 y.2
    rw [no j,←zeroTot c.nodes]
    apply minTot;intro v _
    exact (boundsTag _).1
  have bound := Int.le_trans (h.input.core p m a0) (minTot get)
  rw [swapTot] at bound
  refine Int.le_trans bound (minTot ?_)
  intro v i
  rw [once h.input.placed.toDivision.nodup _
    (fun _ n _ t => (h.loops _ i).forwards _ m _ n _ t)]
  by_cases x : ∃q∈ps,Follows v p q
  · rw [yes x]
    obtain ⟨q,_,u⟩ := x
    rw [yes (Face70.endsOf u).1];decide
  rw [no x]
  exact (boundsTag _).1

theorem siteCount (m : SiteMap ps ys c f A) (sub : vs⊆c.nodes) (j : p∈ps) :
    inc (vs.map A) (pos ys p)=tot vs (fun v => tag (touch p v)) := by
  rw [incMap]
  apply changeTot;intro v i; rw [m.occurs _ (sub i) _ j]

theorem upper (h : Complex s k ps c f) (s0 : ps⊆ys) (m : SiteMap ps ys c f A)
    (n : vs.Nodup) (sub : vs⊆c.nodes) (z : Contains A vs G) (j : p∈ps) :
    tot vs (fun v => tag (touch p v)) ≤ inc (G.map labels) (pos ys p) := by
  let R := fun (v : V) t => t∈keys (A v) ∧ pos ys p∈labels t
  have step (v) (i : v∈vs) : tag (touch p v)≤tot G (fun t => tag (R v t)) := by
    by_cases a : touch p v
    · obtain ⟨t,k,e⟩ := containsPoint h s0 m (sub i) j a
      rw [yes a];exact someTag ((z t).mpr ⟨v,i,k⟩) ⟨k,e⟩
    rw [no a,←zeroTot G]
    apply minTot;intro _ _;exact (boundsTag _).1
  have sum := minTot step
  rw [swapTot] at sum
  rw [incMap]
  refine Int.le_trans sum (minTot ?_)
  intro t _
  rw [once n _ (fun _ i _ j x y => m.unique _ (sub i) _ (sub j) _ x.1 y.1)]
  by_cases e : ∃v∈vs,R v t
  · rw [yes e]; obtain ⟨_,_,u⟩ := e;rw [yes u.2];decide
  rw [no e]
  exact (boundsTag _).1

end Polygon72

/- 8. Stages -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}

variable {A : V → Word} {vs ds : List V}

def Numbering (s : Int) (ps ys : List Box) (r k : Nat) :=
  ∀i, r≤i → i<k → ∃p∈ps,Core s p ∧ pos ys p=i

theorem inners (g : Dissection s k ps) (h : Complex s k ps c f)
    (t0 : Numbered s k ps c f a l b us F) :
    Numbering s ps (path a l b++us) (path a l b).length k := by
  let B := path a l b
  intro i j e
  have n := t0.perm.nodup_iff.mp h.input.placed.toDivision.nodup
  have m : i<(B++us).length := by rw [List.length_append];change i<(path a l b).length+us.length;rw [t0.size];exact e
  let p := (B++us)[i]
  have t : (B++us)[i]?=some p := List.getElem?_eq_getElem m
  have z : p∈ps := t0.perm.mem_iff.mpr (List.mem_iff_getElem?.mpr ⟨i,t⟩)
  refine ⟨p,z,(outsideIff g z).mp ?_,number n t⟩
  intro u
  have q : p∈B := (Order.members h.input.ring t0.origin z).mpr u
  rw [List.getElem?_append_right j] at t
  exact (List.nodup_append.mp n).2.2 _ q _ (List.mem_iff_getElem?.mpr ⟨_,t⟩) rfl

theorem addSum {α : Type} (us vs : List α) (H : α → Int) :
    tot (us++vs) H=tot us H+tot vs H := by induction us <;> simp_all [Int.add_assoc]

/-- At every stage keep each remaining triangle as a separate face.
A real interior tile contributes at least once for every incident junction. -/
theorem enoughNow (h : Complex s k ps c f) (s0 : ps⊆ys) (m : SiteMap ps ys c f A)
    (num : Numbering s ps ys r0 k) (ord : c.nodes.Perm (vs++ds))
    (rem : Contains A vs G) :
    enough r0 k (ds.map A ++ G.map labels)=true := by
  apply (enoughIff _ _ _).mpr
  intro j lo hi
  obtain ⟨p,z,core,rfl⟩ := num _ lo hi
  have nd := ord.nodup_iff.mp (h.input.placed.placed _ List.mem_cons_self).nv
  have s1 : vs⊆c.nodes := fun _ t => ord.mem_iff.mpr (List.mem_append_left _ t)
  have s2 : ds⊆c.nodes := fun _ t => ord.mem_iff.mpr (List.mem_append_right _ t)
  have u := upper h s0 m (List.nodup_append.mp nd).1 s1 rem z
  have v0 := innerSites h z core
  rw [sumPerm ord,addSum] at v0
  rw [splitInc,siteCount m s2 z];omega

theorem enoughFirst (h : Complex s k ps c f) (s0 : ps⊆ys) (m : SiteMap ps ys c f A)
    (num : Numbering s ps ys r0 k) (e : Contains A c.nodes (F.map key)) :
    enough r0 k (F.map labels)=true := by
  have t := enoughNow (ds:=[]) h s0 m num (by simp) e
  simp only [List.map_nil,List.nil_append] at t
  rw [enoughIff] at t ⊢
  intro i x y
  have z := t i x y
  rw [show inc ((F.map key).map labels) i=inc (F.map labels) i from ?_] at z
  · exact z
  rw [List.map_map,incMap,incMap]
  apply changeTot
  intro u _
  exact congrArg tag (propext (keyContains u i))

theorem nextSet (m : SiteMap ps ys c f A) (s1 : (v::vs)⊆c.nodes) (n : v∉vs)
    (z : Contains A (v::vs) G) : Contains A vs (removeFan (A v) G) := by
  intro t
  have j := s1 List.mem_cons_self
  rw [removeFan,List.mem_filter,Bool.not_eq_eq_eq_not,Bool.not_true,z]
  have e : ((keys (A v)).contains t = false) ↔ t∉keys (A v) := by simp
  rw [e]
  constructor
  · rintro ⟨⟨w,i,k⟩,u⟩
    rcases List.mem_cons.mp i with rfl|i
    · exact (u k).elim
    exact ⟨_,i,k⟩
  rintro ⟨w,i,k⟩
  have j' := s1 (List.mem_cons_of_mem _ i)
  exact ⟨⟨w,List.mem_cons_of_mem _ i,k⟩,fun u => n ((m.unique _ j' _ j _ k u) ▸ i)⟩

end Polygon72

/- 9. Exhaust -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}

variable {A : V → Word} {vs ds : List V}

theorem reorder {α : Type} {vs ds : List α} {v : α} (i : v∈vs) :
    ∃bs,vs.Perm (v::bs) ∧ (vs++ds).Perm (bs++v::ds) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem i
  have h := List.perm_middle (l₁:=l) (l₂:=r) (a:=v)
  exact ⟨l++r,h,(h.append_right ds).trans List.perm_middle.symm⟩

theorem reroute
    (x : vs.Perm ds) (h : Contains A vs F) : Contains A ds F := by
  intro z;rw [h]
  exact ⟨fun ⟨v,i,t⟩ => ⟨v,x.mem_iff.mp i,t⟩,fun ⟨v,i,t⟩ => ⟨v,x.mem_iff.mpr i,t⟩⟩

theorem coverAll (h : Complex s k ps c f) (s0 : ps⊆ys) (m : SiteMap ps ys c f A)
    (num : Numbering s ps ys r0 k) (init : Contains A c.nodes (F.map key)) (n : Nat) :
    ∀{vs ds G},c.nodes.Perm (vs++ds) → Contains A vs G → vs.length≤n →
      ∃out,c.nodes.Perm out ∧ out.map A∈cover r0 k (options F) n G (ds.map A) := by
  induction n with
  | zero =>
    intro vs ds G ord rem l0
    have e : vs=[] := by simpa using l0
    subst vs
    have gone : G=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr;intro z;rw [rem];simp
    subst G
    have z := enoughNow h s0 m num ord rem
    simp only [List.map_nil,List.append_nil] at z
    exact ⟨ds,ord,by rw [cover,if_pos z];simp⟩
  | succ n ih =>
    intro vs ds G ord rem l0
    have z := enoughNow h s0 m num ord rem
    cases G with
    | nil =>
      have gone : vs=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro v i
        obtain ⟨t,j⟩ := nonemptyKeys h s0 m (ord.mem_iff.mpr (List.mem_append_left _ i))
        exact List.not_mem_nil ((rem t).mpr ⟨_,i,j⟩)
      subst vs
      simp only [List.map_nil,List.append_nil] at z
      exact ⟨ds,ord,by rw [cover,if_pos z];simp⟩
    | cons t G =>
      obtain ⟨v,i,b⟩ := (rem t).mp List.mem_cons_self
      have j : v∈c.nodes := ord.mem_iff.mpr (List.mem_append_left _ i)
      obtain ⟨bs,p,o⟩ := reorder (ds:=ds) i
      have ord' := ord.trans o
      have z' := reroute p rem
      have sub : (v::bs)⊆c.nodes := fun _ k =>
        ord.mem_iff.mpr (List.mem_append_left _ (p.mem_iff.mpr k))
      have nd := ord.nodup_iff.mp (h.input.placed.placed _ List.mem_cons_self).nv
      have i' := (List.nodup_cons.mp (p.nodup_iff.mp (List.nodup_append.mp nd).1)).1
      have small : bs.length≤n := by
        have := p.length_eq;rw [List.length_cons] at this; omega
      obtain ⟨out,y,mem⟩ := ih ord' (nextSet m sub i' z') small
      have good : accepts t (t::G) (A v)=true := by
        rw [accepts,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true]
        exact ⟨b,fun x w => List.contains_iff_mem.mpr ((rem _).mpr ⟨v,i,w⟩)⟩
      refine ⟨out,y,?_⟩
      rw [cover,if_pos z,List.mem_flatMap]
      refine ⟨A v,available h s0 m init j,?_⟩
      rw [if_pos good]
      exact mem

theorem diskFound (g : Dissection s k ps) (h : Complex s k ps c f)
    (num : Numbered s k ps c f a l b us F) (m : SiteMap ps (path a l b++us) c f A) :
    ∃out,c.nodes.Perm out ∧ out.map A∈candidates (path a l b).length k ∧
      out.map A∈coarsen (path a l b).length k F := by
  have nd := num.perm.nodup_iff.mp h.input.placed.toDivision.nodup
  have init := firstSet nd m num.cert.names
  have u0 := inners g h num
  have lim := siteBound h num.perm.subset m init
  obtain ⟨out,perm,t⟩ := coverAll h num.perm.subset m u0 init F.length
    (ds:=[]) (by simp) init lim
  refine ⟨out,perm,?_,t⟩
  apply List.mem_flatMap.mpr
  refine ⟨F,List.mem_filter.mpr ⟨?_,enoughFirst h num.perm.subset m u0 init⟩,t⟩
  rw [show k-(path a l b).length=us.length by have := num.size; omega]
  exact num.generated

#print axioms coverAll
#print axioms diskFound
end Polygon72

/- 10. Darts -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}

variable {A : V → Word}

def around {α : Type} (L : List α) (p q : α) :=
  (p,q)∈pairs L ∨ (L.getLast?=some p ∧ L.head?=some q)

theorem triangleArcs (a b d p q : Nat) : around [a,b,d] p q ↔
    (p=a ∧ q=b) ∨ (p=b ∧ q=d) ∨ (p=d ∧ q=a) := by
  simp [around,pairs];grind

theorem turnArcs (u : Word) (p q : Nat) : around (normalize u) p q ↔ around u p q := by
  match u with
  | [] | [_] | [_,_] | _::_::_::_::_ => exact Iff.rfl
  | [a,b,d] =>
    rw [normalize]
    have e := keySpin (a,b,d)
    simp only [rotations,List.mem_cons,List.not_mem_nil] at e
    rcases e with e|e|e|e
    · rw [e];exact Iff.rfl
    · rw [e];simp only [labels,triangleArcs];grind
    · rw [e];simp only [labels,triangleArcs];grind
    contradiction

theorem cyclePath (a b : Box) (l : List Box) (x y : Box) :
    around (path a l b) x y ↔ (x,y)∈pairs (path a l b) ∨ (x=b ∧ y=a) := by
  have h : (path a l b).getLast?=some b := List.getLast?_eq_some_iff.mpr ⟨a::l,rfl⟩
  have k : (path a l b).head?=some a := rfl
  rw [around,h,k,Option.some.injEq,Option.some.injEq];grind

theorem spellingAround (m : p∈ys) (n : q∈ys) (z : path a l b ⊆ ys) :
    around (spelling ys a l b) (pos ys p) (pos ys q) ↔ around (path a l b) p q := by
  have h : (path a l b).getLast?=some b := List.getLast?_eq_some_iff.mpr ⟨a::l,rfl⟩
  have k : (path a l b).head?=some a := rfl
  rw [spelling,around,List.getLast?_map,List.head?_map,h,k,Option.map_some,Option.map_some,
     Option.some.injEq,Option.some.injEq,pairsMap,cyclePath,List.mem_map]
  constructor
  · rintro (⟨⟨x,y⟩,e,t⟩|⟨x,y⟩)
    · obtain ⟨u,w⟩ := pairMembers e
      have l1 := inj (z u) m (Prod.mk.inj t).1
      have l2 := inj (z w) n (Prod.mk.inj t).2
      subst p q;exact .inl e
    exact .inr ⟨inj m (z (by simp [path])) x.symm,inj n (z (by simp [path])) y.symm⟩
  rintro (e|⟨rfl,rfl⟩)
  · exact .inl ⟨(p,q),e,rfl⟩
  exact .inr ⟨rfl,rfl⟩

theorem localDart (h : Complex s k ps c f) (s0 : ps⊆ys) (t0 : SiteMap ps ys c f A)
    (j : v∈c.nodes) (m : p∈ps) (n : q∈ps) :
    around (A v) (pos ys p) (pos ys q) ↔ Follows v p q := by
  obtain ⟨l,b,o,u⟩ := t0.localWord _ j
  rw [u,turnArcs,spellingAround (s0 m) (s0 n) (List.Subset.trans o.good.sub s0),cyclePath,
    Wheel.stepsIff (h.loops _ j) o m n]

theorem localSize (h : Complex s k ps c f) (s0 : ps⊆ys) (t0 : SiteMap ps ys c f A)
    (j : v∈c.nodes) :
    (A v).Nodup ∧ 3≤(A v).length ∧ (A v).length≤6 ∧ ∀i∈A v,i<ys.length := by
  obtain ⟨l,b,o,u⟩ := t0.localWord _ j
  have sub := List.Subset.trans o.good.sub s0
  rw [u]
  have perm := normalizePerm (spelling ys (f v) l b)
  rw [←perm.nodup_iff,←perm.length_eq]
  refine ⟨mapNodup sub o.good.nd,?_,?_,?_⟩
  · rw [spelling,List.length_map]; exact (Wheel.length (h.loops _ j) o h.input.placed.toDivision.nodup).1
  · rw [spelling,List.length_map]; exact (Wheel.length (h.loops _ j) o h.input.placed.toDivision.nodup).2
  intro i r
  obtain ⟨p,n,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr r)
  exact List.idxOf_lt_length_iff.mpr (sub n)

end Polygon72

/- 11. Outside -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}

theorem tailStep (h : route s a l b) (m : x∈l++[b]) :
    ∃p∈a::l,Next s x p ∧ (p,x)∈pairs (path a l b) := by
  induction l generalizing a with
  | nil =>
    have : x=b := by simpa using m
    subst x;exact ⟨a,List.mem_cons_self,h,List.mem_cons_self⟩
  | cons y l ih =>
    rcases List.mem_cons.mp m with eq|i
    · subst x; exact ⟨a,List.mem_cons_self,h.1,List.mem_cons_self⟩
    obtain ⟨p,k,r,j⟩ := ih h.2 i
    exact ⟨_,List.mem_cons_of_mem _ k,r,List.mem_cons_of_mem _ j⟩

theorem stepIn (h : route s a l b) (t : (p,q)∈pairs (path a l b)) :
    Next s q p := by
  induction l generalizing a with
  | nil =>
    change (p,q)∈[(a,b)] at t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp t)
    exact h
  | cons y l ih =>
    change (p,q)∈(a,y)::pairs (path y l b) at t
    rcases List.mem_cons.mp t with eq|t
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact h.1
    exact ih h.2 t

theorem stepIff (cy : Cycle s ps) (o : Order s ps a l b) (m : p∈ps) (n : q∈ps) :
    around (path a l b) p q ↔ Next s q p := by
  rw [cyclePath]
  constructor
  · rintro (i|⟨rfl,rfl⟩)
    · exact stepIn o.steps i
    exact o.last
  intro e0
  have u := (Order.members cy o n).mpr (cy.links _ n _ m e0).1
  rcases List.mem_cons.mp u with v0|v0
  · subst q; exact .inr ⟨cy.forwards _ n _ m _ o.good.back e0 o.last,rfl⟩
  obtain ⟨d,i,t,x⟩ := tailStep o.steps v0
  have j := (complement o.good i).1
  exact .inl (cy.forwards _ n _ j _ m t e0 ▸ x)

theorem rangeStep (n : Nat) :
    pairs (List.range (n+1)) = (List.range n).map (fun i => (i,i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t (L : List Nat) : pairs (0::(0::L).map Nat.succ) =
        (0,1)::(pairs (0::L)).map (fun z => (z.1+1,z.2+1)) := by
      rw [←pairsMap Nat.succ (0::L)]
      rfl
    rw [List.range_succ_eq_map (n:=n+1),List.range_succ_eq_map (n:=n),
      t,←List.range_succ_eq_map,ih,List.map_map,List.range_succ_eq_map (n:=n),
      List.map_cons,List.map_map]
    rfl

theorem rimArc (r i j : Nat) (n : 0<r) :
    around (List.range r) i j ↔ i<r ∧ j=(i+1)%r := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt n)
  rw [around,List.getLast?_range,List.head?_range,rangeStep,List.mem_map]
  simp only [Nat.succ_ne_zero,if_false,Option.some.injEq,
    List.mem_range,Prod.mk.injEq]
  by_cases y : i<d
  · rw [Nat.mod_eq_of_lt (show i+1<d+1 by omega)]
    constructor
    · rintro (⟨x,_,rfl,rfl⟩|z) <;> omega
    rintro ⟨_,h⟩;exact .inl ⟨i,y,rfl,h.symm⟩
  by_cases k : i=d
  · subst i;rw [Nat.mod_self];grind
  grind

theorem boundaryNames (n : (l++us).Nodup) :
    l.map (pos (l++us))=List.range l.length := by
  apply List.ext_getElem?
  intro i
  by_cases m : i<l.length
  · have t := List.getElem?_eq_getElem m
    have y : (l++us)[i]?=some l[i] := by rw [List.getElem?_append_left m,t]
    rw [List.getElem?_map,List.getElem?_range m,t,Option.map_some,number n y]
  rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by simp;omega)]

theorem boundaryArc (h : Complex s k ps c f) (u : Numbered s k ps c f a l b us F)
    (m : p∈ps) (n : q∈ps) :
    let ys := path a l b++us
    let r := (path a l b).length
    Next s q p ↔ pos ys p<r ∧ pos ys q=(pos ys p+1)%r := by
  intro ys r
  have nd := u.perm.nodup_iff.mp h.input.placed.toDivision.nodup
  have bd : spelling ys a l b=List.range r := boundaryNames nd
  rw [←stepIff h.input.ring u.origin m n,←spellingAround (u.perm.subset m) (u.perm.subset n)
    (List.Subset.trans u.origin.good.sub u.perm.subset),bd,rimArc _ _ _ (by simp [r,path])]

end Polygon72

/- 12. Charts -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Polygon72
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Disk71 Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}
variable {α : Type} {i j e r0 : Nat}

variable {A : V → Word} {vs : List V}

/-- In the program the first tile of a directed transition is on the
right of the outgoing ray. Reflect both lattice coordinates once. -/
def rightLeft (v : V) (p q : Box) (d : D) :=
  p≠q ∧ (Trident.backwards p).has (B (rv v) d) ∧ (Trident.backwards q).has (HalfNet.A (rv v) d)

theorem flipSign (v : V) (p q : Box) (d : D) :
    rightLeft v p q d ↔ p≠q ∧ Flanks p q v (rd d) := by
  rw [rightLeft,(reflectCells _ _ _).2,(reflectCells _ _ _).1,vv]
  rfl

theorem compatible (v : V) (p q : Box) :
    Follows v p q ↔ ∃d,rightLeft v p q d := by
  constructor
  · rintro ⟨k,d,u⟩
    exact ⟨rd d,(flipSign _ _ _ _).mpr ⟨k,by rw [dd]; exact u⟩⟩
  rintro ⟨d,t⟩
  obtain ⟨n,y⟩ := (flipSign _ _ _ _).mp t
  exact ⟨n,_,y⟩

/-- A chart relates one generated list of numbered polygons to the
physical dissection. A numbered polygon represents one interior junction. -/
structure Chart (s : Int) (k : Nat) (ps : List Box) (c : Graph) (f : V → Box)
    (r : Nat) (ys : List Box) (vs : List V) (A : V → Word) : Prop where
  tiles : ps.Perm ys
  sites : c.nodes.Perm vs
  count : (r:Int)=c.r ∧ 4≤r ∧ r≤k
  order : Numbering s ps ys r k
  onRim : ∀p∈ps,∀q∈ps,Next s q p ↔ pos ys p<r ∧ pos ys q=(pos ys p+1)%r
  form : SiteMap ps ys c f A
  side : ∀v∈c.nodes,∀p∈ps,∀q∈ps,around (A v) (pos ys p) (pos ys q) ↔ Follows v p q
  reflected : ∀v∈c.nodes,∀p∈ps,∀q∈ps,around (A v) (pos ys p) (pos ys q) ↔ ∃d,rightLeft v p q d
  regular : ∀v∈c.nodes,(A v).Nodup ∧ 3≤(A v).length ∧ (A v).length≤6 ∧ ∀i∈A v,i<k
  listed : vs.map A∈candidates r k

theorem chartAt (g : Dissection s k ps) (h : Complex s k ps c f)
    (u : Numbered s k ps c f a l b us F) :
    ∃vs A, Chart s k ps c f (path a l b).length (path a l b++us) vs A ∧
      vs.map A ∈coarsen (path a l b).length k F := by
  obtain ⟨A,m⟩ := buildMap h u.perm.subset
  obtain ⟨vs,t,j,w⟩ := diskFound g h u m
  have e := h.input.ranges
  have r0 := u.boundary
  have side := fun v i p j q n => localDart (v:=v) (p:=p) (q:=q) h u.perm.subset m i j n
  refine ⟨vs,A,⟨u.perm,t,⟨r0,by omega,by omega⟩,inners g h u,
    fun _ j _ n => boundaryArc h u j n,m,side,
    fun _ i _ j _ n => (side _ i _ j _ n).trans (compatible _ _ _),?_,j⟩,w⟩
  intro v i
  have x := localSize h u.perm.subset m i
  rw [List.length_append,u.size] at x
  exact x

theorem allDisks (j : Floor69.Range k) (g : Dissection s k ps) :
    ∃c f,Complex s k ps c f ∧ ∀a∈ps,Outer s a →
      ∃l b us F vs A,Numbered s k ps c f a l b us F ∧
        Chart s k ps c f (path a l b).length (path a l b++us) vs A ∧
        vs.map A∈coarsen (path a l b).length k F := by
  obtain ⟨c,f,h,y⟩ := allStarts j g
  refine ⟨_,_,h,?_⟩
  intro a i t
  obtain ⟨l,b,us,F,z⟩ := y a i t
  obtain ⟨vs,A,o,w⟩ := chartAt g h z
  exact ⟨_,_,_,_,_,_,z,o,w⟩

def Represented (s : Int) (k : Nat) (ps : List Box) :=
  ∃c f r ys vs A,Complex s k ps c f ∧ Chart s k ps c f r ys vs A

theorem disks (j : Floor69.Range k) (g : Dissection s k ps) : Represented s k ps := by
  obtain ⟨c,f,h,y⟩ := allDisks j g
  obtain ⟨p,m,q,n,e⟩ := exterior j.1 g
  obtain ⟨_,_,_,_,_,_,_,a,_⟩ := y _ m (h.input.ring.links _ m _ n e).1
  exact ⟨_,_,_,_,_,_,h,a⟩

theorem seven (g : Dissection s 7 ps) : Represented s 7 ps :=
  disks (by unfold Floor69.Range; decide) g
theorem eight (g : Dissection s 8 ps) : Represented s 8 ps :=
  disks (by unfold Floor69.Range; decide) g
theorem nine (g : Dissection s 9 ps) : Represented s 9 ps :=
  disks (by unfold Floor69.Range; decide) g
#print axioms seven
#print axioms eight
#print axioms nine
end Polygon72
