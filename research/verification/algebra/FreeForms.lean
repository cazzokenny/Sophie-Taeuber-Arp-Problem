import Certificates
open Linear78 Search74 System75
namespace Chart99
set_option maxHeartbeats 1800000

/-- A linear combination of the supplied forms. Missing coefficients
or forms are interpreted as zeros. -/
def mix : Vec → List Form → Form
 | a::w,f::fs => plus (times a f) (mix w fs)
 | _,_ => fixed 0

def env (s : Int) (u : Nat → Int) (fs : List Form) (j : Nat) :=
  match fs[j]? with
  | some f => eval s u f
  | none => 0

def pull (fs : List Form) (f : Form) := plus (fixed f.c) (mix f.a fs)

def same (f g : Form) :=
 let h := sub f g
 h.c==0 && h.a.all (·==0)

variable {s : Int} {u : Nat → Int} {fs : List Form}
theorem zeroValue (u : Nat → Int) (w : Vec) (h : w.all (·==0)=true) :
    value u w=0 := by
  induction w generalizing u with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [value,h.1,ih _ h.2]

theorem sameValue {f g : Form} (h : same f g=true) (s : Int) (u : Nat → Int) :
    eval s u f=eval s u g := by
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  have y := zeroValue u _ h.2
  have v : eval s u (sub f g)=0 := by rw [eval,y,h.1];simp
  rw [valSub] at v;omega

theorem noValue (w : Vec) : value (fun _ => 0) w=0 := by
  induction w with
  | nil => rfl
  | cons a l ih => simp [value,ih]

theorem mixed (s : Int) (u : Nat → Int) (w : Vec) (fs : List Form) :
    eval s u (mix w fs)=value (env s u fs) w := by
  induction w generalizing fs with
  | nil => cases fs <;> simp [mix,value]
  | cons a w ih =>
    cases fs with
    | nil => simp [mix,show env s u []=(fun _ => 0) by funext i;simp [env],noValue]
    | cons f fs =>
      rw [mix,valPlus,valTimes,ih,value]
      have e : (fun i => env s u (f::fs) (i+1))=env s u fs := by
        funext i;simp [env]
      rw [e];rfl

theorem pulled (s : Int) (u : Nat → Int) (fs : List Form) (f : Form) :
    eval s u (pull fs f)=eval s (env s u fs) f := by
  rw [pull,valPlus,valFixed,mixed];rfl

theorem mixZero (w : Vec) {qs : List Form} (h : ∀f∈qs,eval s u f=0) :
    eval s u (mix w qs)=0 := by
  rw [mixed]
  have e : env s u qs=(fun _ => 0) := by
    funext i;unfold env
    cases b : qs[i]? with
    | none => rfl
    | some f => exact h f (List.mem_of_getElem? b)
  rw [e,noValue]

theorem projectValue (F : List Form) (w : Vec) {qs : List Form}
    (h : ∀f∈qs,eval s u f=0) :
    eval s u (mix w (F++qs))=value (env s u F) (w.take F.length) := by
  induction F generalizing w with
  | nil => exact mixZero w h
  | cons f F ih =>
    cases w with
    | nil => simp [mix,value]
    | cons a w =>
      rw [List.cons_append,mix,valPlus,valTimes,ih,List.length_cons,List.take_succ_cons,value]
      have e : (fun i => env s u (f::F) (i+1))=env s u F := by
        funext i;simp [env]
      rw [e];rfl

#print axioms projectValue
end Chart99
