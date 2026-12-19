# Study 05 · rational cuts and descent

The [eight-page supplement](Study05-Descent.pdf) gives an elementary proof of the lower bound at 47, a new route to density for the proof in this collection and the six local constructions. The archival paper is unchanged. The calculations use the prime range starting at 11. The target is a rational parallelogram with full recursive chords in three directions and at least two pairwise incongruent tiles of area 3/p. The complement in the hexagon is unrestricted.

## Main entry points

| Item | Lean declarations | Status and outstanding work |
| --- | --- | --- |
| 05.03 | Density05.atMost, Density05.inHex, Density05.sameMinimum, Curve05.pointThreshold, Curve05.rankThreshold | Threshold equivalence for every bound and equality of plane and contained minima from 19. The curve test with nonzero ordinate is unconditional. An associative addition with the specified identity and doubling rules is an input to the infinite-order test. Rank itself still needs its group interpretation. |
| 05.04 | Curve05.pointIff, Density05.density, Curve05.noRepeat, Curve05.fourPoints, Curve05.infiniteIff | Both directions for gap triples, density in rational intervals and no repeated dyadic abscissa. The finite-order description is proved under Curve05.Law. Construction of this law and the rank identification remain. |
| 05.05 | Gaps05.allCells, Gaps05.Normal.member, Gaps05.sieve | The 32 numbers are verified for four times the number of normalized codes. The quotient bound is open. |
| 05.06 | Gaps05.obstruction, Gaps05.singles | Complete for the ordered bases of rational trapezoids in the paper, with arbitrary positive rational scale. |
| 05.07 | Guill05.examples, Guill05.literalFit | Complete in the recursive rational cut model. Includes the empty contained set at 11. |
| 05.08 | Gaps05.allCells | Exact code counts only. The equality to Selmer orders requires a proof of the descent correspondence and all local images. |
| 05.09 | Entries05.planeChart, Entries05.hexChart | The case split follows under Entries05.Eight. That input requires the missing bridge from the original arithmetic assumption to ordinary points. This row remains partial. |
| 05.10 | Guill05.iffThree, Gap47.noTriple, Gap47.noncongruent, Gap47.threeExamples | Complete. The proof of the exclusion for 282 is independent of the rank criterion, the Selmer identification and Tunnell's theorem. |

05.18 is unchanged. The two outstanding configurations at 17 concern an ambient dissection. They do not follow from a construction of one box.

## Meaning of the formal input

The [tree](../src/Plus/StepCuts.lean) represents legal full cuts in local lattice frames. A terminal parallelogram is recorded by its unordered pair of sides. A proper trapezoid has one parallel pair with side difference equal to its lattice height. At fixed area its height fixes both bases. The record therefore distinguishes congruence types in this model. The [coordinate lemmas](../src/Plus/StepChords.lean) describe the closed children pointwise, including triangular boundary cases and exchanged axes. The impossible triangle branch deliberately keeps only a necessary descendant, so it can be eliminated without defining all pentagons. No conversion from an arbitrary unlabelled polygon drawing is asserted. The cut tree is input, as in the guillotine problem.

The [arithmetic obstruction](../src/Plus/StepLocal.lean) uses only the two area equations. The [fit test](../src/Plus/StepMinimum.lean) is equivalent to actual containment after a rational translation. The [point law](../src/Plus/StepOrder.lean) is an explicit parameter, never a new axiom. The formal iteration uses a zero abscissa at infinity. The tangent formula is totalized at a root, whose double has this same reading. The non-repetition theorem only concerns a starting point off the roots. The [last conic test](../src/Plus/StepMod32.lean) is reduced inside the kernel. The original table's factor of four alone supplies no group-theoretic identification.

## Computational comparison

Run `python3 -B audit/descent.py` from the verification directory. The [separate program](descent.py) enumerates the three half-sums directly, intersects the tests modulo 8 and 3, and checks characters by ordinary modular powers at one sample prime in each class. The proof for all primes is in Lean. At 47 the program keeps the fourth variable in the last test. It also reconstructs the six examples from smaller seeds, checks areas by a polygon sum and intersections by rational clipping, and compares cyclic side words up to reversal and rotation. The words already distinguish every pair. The check does not certify general group statements.

All verification in this package is internal to the project. See [the complete evidence log](../logs/session60.log) and [the statement crosswalk](../index/statements.csv).
