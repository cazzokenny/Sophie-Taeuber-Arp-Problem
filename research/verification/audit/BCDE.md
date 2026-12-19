# Study 20 · Proof map for the 763-module edition

The [eleven-page supplement](Study20-BCDE.pdf) and [source](Study20-BCDE.tex) accompany the original Study 20 at companion/papers/20-TwoExceptions/paper.tex. Keep the original for comparison. Replace the inference from unchanged ranks in section 6 together with the dependent case analysis. The [694 inventory](RAIL.md) records why a correction is needed. Its open tasks for B are now discharged.

All statements use the three-direction model with rational coordinates cleared to the integral grid. Multiplicities are preserved by lists. EqualGrid allows repeated shapes. Poly.Dissection additionally requires pairwise noncongruence. The only allowed side directions are those of the outer hexagon. The proofs do not concern arbitrary real directions.

| Original item | Main checker | Reading guide |
| --- | --- | --- |
| A, line 121 | [Two20](TWINS.md) | Retained denominator obstruction for two arbitrary exceptions |
| B, line 166 | [Cut20.theoremBGrid](../src/Plus/CutTheorem.lean) | Pages 1–4. Five sides each, parallel unpaired edges, prime p at least seven. Exact order, bound and full equality geometry |
| C, line 270 | [Fit20.theoremC](../src/Plus/FitResult.lean) | Pages 4 and 7–8. [Necessity](../src/Plus/JoinNecessity.lean) only needs the residue and prime p. The converse uses primality of p+2 |
| D, line 333 | [Fit20.theoremD and theoremDP](../src/Plus/FitTheorem.lean) | Pages 7–10. [Two pairs](../src/Plus/FitPair.lean), [orbit recovery](../src/Plus/FitRead.lean), [shared scale](../src/Plus/FitFamily.lean), [second prime certificate](../src/Plus/SplitPrime.lean) |
| E, line 372 | [Mate20.theoremE](../src/Plus/MateResult.lean) | Pages 5–6. The conclusion includes disjointness when both terminal shapes occur |
| §15, line 335 | [Mate20.sectionFifteen](../src/Plus/MateOrders.lean) | Page 11. Unnumbered claim tracked alongside E. The global classification includes both corners and requires no seam. |

## Checking the substitutions

* The aligned layout uses the existing arithmetic. The new [corner cancellation](../src/Plus/CutGap.lean) and boundary control close the inactive gaps. Two opposite orders of adjacent intervals are treated explicitly. In [insertion first](../src/Plus/CutInsert.lean) only complete tiles charge the central slots. A top row prevents equality. In the [mixed case](../src/Plus/CutMixed.lean) every active tile is on one side of the equator, forcing an impossible integer area equation.
* For C the condition on widths concerns the concatenation of the two lists. The [central column recursion](../src/Plus/SplitCorner.lean) preserves the future clip. [Parity at 2](../src/Plus/SplitParity.lean) separates the columns. The [second prime](../src/Plus/SplitTwin.lean) prevents swaps of width and height as well as arm matches. [Coverage](../src/Plus/FitCover.lean) is on individual grid cells. [Measurements](../src/Plus/FitMeasure.lean) use the polygon after clipping. The [physical shape test](../src/Plus/FitLists.lean) is a necessary invariant of congruence.
* For D the unconditioned family has exactly two congruent pairs. One member of each is removed in the proof, leaving p−2 pairwise noncongruent representatives. The two congruences are explicit translations. Distinct parameters survive the dihedral action and all permutations under Poly.SameLayout. The finite index type avoids listing trillions of polygons. The perfect family still assumes the two square tilings. Both families share a lattice scale when that assumption holds.
* For E the [masked seam moment](../src/Plus/MateSeam.lean) forces one positive component at the twin prime. The two non-unit alternatives in the paper imply this component condition for every ordinary central rectangle, which is all that the no-seam argument needs. The [extremal projection](../src/Plus/RectExtremal.lean) counts two occurrences, and neither shape is assumed to stay in an original position.
* For §15, [endpoint classes](../src/Plus/MateClass.lean) at the first two thresholds propagate across the entire completed square by positivity of the charges. The [three choices](../src/Plus/MateOrders.lean) state the same ordered pair of valuations for every rectangle. A seam excludes the all-unit choice. No example of the all-unit case is claimed.

## Internal cross-checks

[cuts.py](cuts.py) uses exact fractions without the Lean functions. It recovers both normalized squares in 33 test layouts, exercises rotation, seam moments and deliberately invalid covers, and checks 13,120 area inequalities. A second part constructs every even split for the eight twin-prime inputs from 11 through 107. It verifies 66 layouts with 5,154 tiles, comparing all 792 dihedral images after reordering vertices and pieces. The final test visits 2,748 endpoint classes across the two axes and both thresholds, checking each masked contribution and the outer moment. The figures use the two layouts at 17. Examples test the construction and carry no general existence implication for perfect squares.

The 39 original sources remain frozen. The remaining unnumbered claims, including the full small-imbalance discussion, still need review. The [working list](../index/outstanding-zh.csv) covers indexed rows only. See also the [reproduction notes](../README.md). This is an internal audit.
