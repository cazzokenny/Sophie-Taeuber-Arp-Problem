import Plus.Two
namespace Poly.Edge
theorem massJoin (q : Cell) (l r : List Box) : mass q (l++r)=mass q l+mass q r := by
  induction l with
  | nil => simp [mass]
  | cons p l ih => simp only [List.cons_append, mass,ih];omega

set_option maxHeartbeats 2000000
theorem sharpGrid {s n c t w h m k} (d : Setup s (n:Nat) c t w h m k)
    (num : 2*m+k+2=n) :
    ∃ ps, EqualGrid s n ps ∧ (exceptions ps).length=2 := by
  obtain ⟨⟨⟨ul,uo,ue⟩,u⟩,⟨⟨vl,vo,ve⟩,v⟩⟩ := arms d
  obtain ⟨⟨ml,mo,me⟩,mid⟩ := middle d
  have z := d.hc;have a := d.ht; have b := d.hs; have e := d.caps
  have g := d.gap
  have gap : -s+t≤c-t := by
    have := Int.mul_nonneg (show 0≤(k:Int) by omega) (Int.le_of_lt d.hh)
    omega
  have top : OK s n (Top s c t) ∧ ¬para (Top s c t) := by
    simp only [OK,Top,Box.ok,Box.area,para,X,Y,Z];exact ⟨⟨by omega,by grind⟩,by omega⟩
  have bot : OK s n (Bot s c t) ∧ ¬para (Bot s c t) := by
    simp only [OK,Bot,Box.ok,Box.area,para,X,Y,Z];exact ⟨⟨by omega,by grind⟩,by omega⟩
  let ps := Top s c t::Bot s c t::(rows (U s) c w m ++ rows (V s) c w m ++ rows (Middle s c) (-s+t) h k)
  have all : ∀ p ∈ ps, OK s n p := by
    simp only [ps,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨top.1,bot.1,⟨uo,vo⟩,mo⟩
  refine ⟨ps,⟨by omega,?_,fun p hp => (all p hp).1,fun p hp => (all p hp).2,?_⟩,?_⟩
  · simp only [ps,List.length_append,List.length_cons,ul,vl,ml];omega
  · intro q
    simp only [ps,mass,massJoin,u,v,mid,Box.ind,Box.has,hex,Top,Bot]
    have low := q.low;have high := q.high
    clear all top bot ps u v mid ue ve me ul vl ml uo vo mo num e d g
    grind (splits := 48)
  · unfold exceptions at *
    simp only [ps,List.filter_cons,List.filter_append,ue,ve,me,List.nil_append]
    simp [top.2,bot.2]

theorem construction {n : Nat} (hn : 5≤n) (nr : n%3 ≠ 0) :
    ∃ s ps, EqualGrid s n ps ∧ (exceptions ps).length=2 := by
  let m := n/3
  let k := m+n%3-2
  let r := ((n%3):Int)
  let p := (n:Int)
  let D := 2*(p+r)
  have rp : r=1 ∨ r=2 := by dsimp [r];omega
  have eq : p=3*(m:Int)+r := by dsimp [p,m,r];omega
  have eq' : p+2*r-6=3*(k:Int) := by dsimp [k,m,p,r];omega
  have big : 5≤p := by dsimp [p];omega
  have h0 := Int.mul_nonneg (show 0≤p-5 by omega) (show 0≤p by omega)
  have data : Setup (p*D) p (r*D) (6*p+r^2) (3*D) (6*p) m k := by
    unfold D
    constructor
    · exact Int.mul_pos (by omega) (by omega)
    · rcases rp with e|e <;> rw [e] <;> grind
    · rcases rp with e|e <;> rw [e] <;> grind
    · omega
    · omega
    · rw [eq];grind
    · grind
    · grind
    · grind
    · grind
  obtain ⟨ps,hp⟩ := sharpGrid data (by dsimp [k,m];omega)
  exact ⟨_,ps,hp⟩

/-- The minimum is exactly two when repeated shapes are permitted. -/
theorem sharpPrime {n : Nat} (hn : IsPrime n) (large : 3<n) :
    (∀ s ps, EqualGrid s n ps → 2≤(exceptions ps).length) ∧
    ∃ s ps, EqualGrid s n ps ∧ (exceptions ps).length=2 := by
  have h2 := hn.2 2 (by decide) (by omega)
  have h3 := hn.2 3 (by decide) large
  exact ⟨fun _ _ h => twoExceptions hn large h,construction (by omega) h3⟩
#print axioms sharpPrime
end Poly.Edge
