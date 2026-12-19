import Plus.FiveTree10
import Plus.FiveEqual
import Plus.RayLower
import Plus.FiveProof01
import Plus.FiveProof02
import Plus.FiveProof03
import Plus.FiveProof04
import Plus.FiveProof05
import Plus.FiveProof06
import Plus.FiveProof07
import Plus.FiveProof08
import Plus.FiveProof09
import Plus.FiveProof10
import Plus.FiveProof11
import Plus.FiveProof12
import Plus.FiveProof13
import Plus.FiveProof14
import Plus.FiveProof15
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}

/-- A perfect grid partition into five cells would give one of the
separation patterns below. All are incompatible with the partition. -/
theorem noFive : ¬ Attainable 5 := by
  intro h
  obtain ⟨s,g⟩ := fiveReduction h
  cases g with
  | end1 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C01.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end2 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C02.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end3 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C03.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end4 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C04.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end5 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C05.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end6 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C06.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end7 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C07.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end8 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C08.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end9 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C09.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end10 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C10.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end11 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C11.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end12 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C12.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end13 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C13.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end14 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C14.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end15 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C15.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end16 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C16.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end17 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C17.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end18 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C18.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end19 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C19.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end20 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C20.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end21 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C21.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end22 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C22.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end23 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C23.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end24 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C24.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end25 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C25.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end26 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C26.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end27 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C27.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end28 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C28.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end29 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C29.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end30 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C30.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end31 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C31.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end32 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C32.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end33 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C33.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end34 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C34.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end35 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C35.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end36 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C36.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end37 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C37.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end38 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C38.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end39 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C39.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end40 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C40.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end41 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C41.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end42 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C42.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end43 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C43.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end44 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C44.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end45 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C45.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end46 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C46.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end47 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C47.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end48 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C48.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end49 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C49.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end50 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C50.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end51 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C51.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end52 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C52.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end53 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C53.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end54 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C54.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end55 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C55.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end56 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C56.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end57 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C57.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end58 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C58.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end59 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C59.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end60 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C60.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end61 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C61.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end62 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C62.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end63 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C63.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end64 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C64.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end65 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C65.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end66 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C66.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end67 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C67.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end68 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C68.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end69 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C69.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end70 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C70.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end71 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C71.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end72 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C72.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end73 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C73.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | end74 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact C74.exclude g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- Uniform lower bound, with no upper bound on the side length. -/
theorem lowerSix {k : Nat} (h : Attainable k) : 6≤k := by
  have := HalfNet.lowerFive h
  by_cases t : k=5
  · subst k;exact False.elim (noFive h)
  omega
#print axioms noFive
#print axioms lowerSix
end Five
