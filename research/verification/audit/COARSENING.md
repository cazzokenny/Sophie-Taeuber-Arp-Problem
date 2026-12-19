# Convex coarsenings at 10, 11, 13 and 17

Read the [eight-page supplement](Study04-05-Coarsening.pdf) or its [source](Study04-05-Coarsening.tex) alongside the earlier [arm reduction](ARMS.md) and [interface classification](INTERFACES.md). The setting throughout is the triangular grid of Poly.Dissection. The normalized outer side is 1 in the exposition and a positive integer s in the kernel statements. Equal area and noncongruence refer to the fine tiles. Coarse regions may have different weights.

## What the input must provide

| Lean statement | Inputs | Conclusion |
| --- | --- | --- |
| [Narrow04.clean](../src/Plus/StepNarrowResult.lean) | One of the four counts and a perfect dissection | No chord and no full Y in the fine tiling |
| [Narrow04.atLeastFive](../src/Plus/StepNarrowResult.lean) | Also a division into convex grid polygons with at least two regions, and containment of every fine tile in a coarse region | At least five regions |
| [Path04.cycleOnly](../src/Plus/StepPathResult.lean) | Also a drawing of the coarse division and an upper bound of five regions | Exactly five regions with one four-cycle |
| [Narrow04.components](../src/Plus/StepNarrowComponents.lean) | A perfect dissection with a drawing of its fine interfaces | A positive component count c with 1 + 4c ≤ k |
| [Path04.excess](../src/Plus/StepPathResult.lean) | A fine drawing with k < 1 + 5c | One of its components is a four-cycle. The theorem supplies five convex regions joined from the fine tiles, with exactly that component as their internal cuts. |

The first two statements require no drawing. The third supersedes the intermediate alternative in Narrow04.fiveOnly. The last statement does not take a second drawing as input. The conditional bounds on c are 2, 2, 3, 4. At 11 this proves the requested bound in the drawing model. At 13 and 17 equality requires all components to be four-cycles. A cycle here is a graph of four trivalent interior junctions with four boundary exits.

The remaining obstruction is a five-region four-cycle with admissible integer weights. General extraction of Net45.Drawing is also outstanding. Items 04.02, 04.08 and 05.18 are still partial. These statements do not decide the existence of any perfect tiling at the four counts.

## Seams and equal arms

1. [StepQuadOrigin](../src/Plus/StepQuadOrigin.lean) finds a seam of a nontrivial parallelogram subdivision. [StepQuadCount](../src/Plus/StepQuadCount.lean) gives the junction bound. [StepQuadBands](../src/Plus/StepQuadBands.lean) and [StepQuadMirror](../src/Plus/StepQuadMirror.lean) implement containment after a half-turn. [StepQuadExit](../src/Plus/StepQuadExit.lean) leaves only a straight cut or full Y in a two-to-four-tile parent of nonsquare tile area. The earlier exclusions finish the four-tile parents in [StepQuadResult](../src/Plus/StepQuadResult.lean).
2. At ten, [StepTenMath](../src/Plus/StepTenMath.lean) excludes square masses and the rational cubic roots. The [internal fork](../src/Plus/StepTenFork.lean), [straight cuts](../src/Plus/StepTenSmall.lean) and [paired arms](../src/Plus/StepTenY.lean) rule out a full Y. [StepPanChord](../src/Plus/StepPanChord.lean) treats complete cuts of a half-hexagon.
3. The [five-piece arm](../src/Plus/StepQuintResult.lean) at 17 cannot occur. Each [half-hexagon](../src/Plus/StepPanResult.lean) at ten contains a forced parallelogram with spans 3/10 and 1. Thus the two halves would repeat a shape. [StepNarrowMesh](../src/Plus/StepNarrowMesh.lean) constructs the small coarse interface directly. It never infers equal coarse weights. [StepNarrowTen](../src/Plus/StepNarrowTen.lean) applies the double-Y criterion with multiplier 2 and prime 5.

## How the finite proofs can be inspected

The two families start in [StepQuintCorner](../src/Plus/StepQuintCorner.lean) and [StepPanCorner](../src/Plus/StepPanCorner.lean). The ten pairs are ordered ab, ac, bc, ad, bd, cd, ae, be, ce, de. The codes are the three increasing coordinate directions x, x+y, y, followed by their reversals. A dot in a pattern leaves a pair unconstrained. Multiple encodings of one arrangement are harmless.

The [arm compiler](../src/Plus/StepQuintCompiler.lean) and [half compiler](../src/Plus/StepPanCompiler.lean) build theorem terms for 1,796 and 1,482 nodes. Their declarations are checked by the kernel. The two root theorems start with no fixed directions. The generated inputs and terms are part of the source inventory. The kernel needs no external search or numerical optimizer.

| Family | Arm at 17 | Half at ten |
| --- | ---: | ---: |
| Admissible direction assignments before tests | 472,392 | 314,928 |
| Strict certificates | 434 | 387 |
| Equality certificates | 29 | 2 |
| Polynomial certificates | 201 | 219 |
| Maximum polynomial degree | 16 | 16 |
| Largest modulus used | 29 | 43 |
| Assignments left after all tests | 0 | 0 |

The [independent integer check](seams.py) parses the saved inequalities and polynomial data from Lean and uses [pair weights](seam_prices.json). It checks convolution identities, trial lengths, residual coefficients, square-root floors, all projective residue tests and the forced shapes in the equality cases. Its coverage calculation uses bit sets, transitive closure and all label permutations. It does not read the two decision trees. Page 8 of the supplement gives disjoint counts in the order of that independent calculation. The geometry and the rational limiting argument are Lean proofs. The number 787,320 counts direction assignments across two local five-tile problems.

## The weighted path at ten

[Path04.noTrioTen](../src/Plus/StepPathTrio.lean) works for every rational path satisfying the four outer price equations. Neither the fifth weight nor distinctness is used. [StepPathFees](../src/Plus/StepPathFees.lean) separates the precision of a whole price from that of its half. A right tip of area less than 3 has a pole at five. [StepPathCases](../src/Plus/StepPathCases.lean) recovers the extra factor of two before applying the local square estimates.

| Left endpoint | Lean proof | Main check |
| --- | --- | --- |
| a ≥ 0 and a+b ≥ 0 | [firstSign](../src/Plus/StepPathFirst.lean) | If the coefficient 5 is not invertible, D+2C is integral at every prime, hence 2. Then 5C and b are integral at five, which forces C itself to be integral there. |
| a < 0 and a+b ≥ 0 | [secondSign](../src/Plus/StepPathCases.lean) | The exceptional offset at seven violates the ordering. |
| a ≥ 0 and a+b < 0 | [thirdSign](../src/Plus/StepPathThird.lean) | The exceptional identities imply a weighted sum of the outer prices is 1. Multiples of 3/5 cannot do this. |
| a < 0 and a+b < 0 | [fourthSign](../src/Plus/StepPathFourth.lean) | A simple pole bound on a half-price suffices. Integrality of C+D contradicts its strict bounds. |

[StepPathHub](../src/Plus/StepPathHub.lean) converts the geometry to the rational statement, treats straight angles and eliminates the trivalent tree. The [independent test](path10.py) matches pairs of fragments for sides 1 to 240. It also checks a positive control at total weight 24. This test is finite. The Lean argument has no bound on s. See the [types and axiom reports](../index/Claims.txt) and [calculation transcript](../logs/recheck64.log).
