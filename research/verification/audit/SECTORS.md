# Narrow sectors and a box of 139 tiles

This supplement uses the eight rows of Study 11, Section 12. Study 15 numbers the same inputs by sector weight. The [five-page note](Study11-15-Sectors.pdf) gives the argument and the [index](../index/statements.csv) records which conclusions remain open.

## Reading the proofs

| Item | Principal statement | Meaning and scope |
| --- | --- | --- |
| 11.01 | [Cycle11.construct](../src/Plus/NarCycle.lean) | Reconstruct both seven-region witnesses from their depths and dilate by any positive integer. The necessity assertion remains open. |
| 11.02 | [Cycle11.allFans](../src/Plus/NarFans.lean) and [Narrow.eightScales](../src/Plus/NarTheorem.lean) | All eight weighted covers, the position and orientation of sector 5, exact allowed scales for the recorded recursive model and the minimum on the list. The assertion that the list is exhaustive remains open. |
| 11.03 | [Narrow.theoremC](../src/Plus/NarTheorem.lean) | Theorem C in Section 13 for every member of the displayed list. A necessary bound, with no assertion of existence at the bound. |
| 11.04 | [Narrow.narrow](../src/Plus/NarCriterion.lean) | Both obstructions and the criterion in the rational trapezoid model. Lean uses m for the numerator called n in the paper, and n for the weight k. |
| 15.03 | [Lattice15.actual139](../src/Plus/NarComplete.lean) | Full lattice witnesses. Each marked sector admits recursive cuts with an isolated 139-tile box, and an exterior repetition. |
| 15.02, 16.01, 17.01 | [Strip.sharp and Strip.zeroCase](../src/Plus/NarSharp.lean), [Lattice15.almost](../src/Plus/NarComplete.lean) | The common lower construction and the zero-count obstruction. The upper bounds allowing positive counts and the allocation statement in 17.01 remain open. |

## Scope of the cut models

The rational proof follows the child that retains the height. Necessity quantifies over arbitrary relations on the detached boxes. Sufficiency uses single units. The mixed Y case passes through [two integer coordinates](../src/Plus/NarSloping.lean) and a [product bound](../src/Plus/NarProduct.lean). This proof has no search bound on the prime.

The [integer tree](../src/Plus/NarTree.lean) records the normalized dimensions, unit areas and necessary equations for each recursive step. For a split in the third direction, rotate the second trapezoid by a half-turn. Their common height and each long base are bounded by the dimensions of the parent. On the triangle, Y and base-cut branches only necessary equalities and inequalities are retained, with arbitrary subsequent output. The impossibility proof excludes even these larger branches. A repeated terminal tag fixes the same box dimensions or the same trapezoid height and long base. A perfect subdivision must pass this weak distinctness test. No converse from arbitrary tags is needed.

The [row validation](../src/Plus/NarRows.lean) proves both extrema and verifies all eight inputs. The six depth strips, the central hexagon and the global coverage assertion are checked separately. Study 11 B still requires an argument that every other candidate is equivalent to one of the eight. The results impose the recursive rule only on the marked region. There is no reduction here from arbitrary straight-line dissections to recursive cuts.

## Construction certificates

The files NarPlanAlpha through NarPlanEight in [the source directory](../src/Plus) encode exact integers. The plans first separate one unit trapezoid, then cut the remaining box down to weight 139. At weight three a Y gives a trapezoid, a parallelogram and a pentagon. For each discarded band, one of its two parallel-strip orientations avoids all 139 interior shapes. Every band is split completely. Existence of the full recursive placement follows by inserting the interior tree into a [partially cut sector](../src/Plus/NarHole.lean).

The labels use the three grid widths, side count and an absolute length difference. Congruence preserves these data. A [bit test](../src/Plus/NarMarks.lean) checks distinct reduced indices of the featured shapes and of one representative per outside band and the final cap. The induction proves that a successful scan implies distinct unreduced labels. No assumption on the modulus is used. Equal area and equal half-perimeter give the same two box dimensions up to interchange. [Translation and reflection](../src/Plus/NarShape.lean) turn this into an actual congruence for repeated boxes. [Actual](../src/Plus/NarActual.lean) spells out the placement, substitution of any valid interior tree, coverage, elementary triangle counts and shape conclusions.

In the factorial construction, the two axis lengths have different divisibility by P. This prevents an earlier strip from reappearing with its axes exchanged. The last bisection supplies one extra copy. The zero-count induction uses [Free](../src/Plus/NarZero.lean) after excluding triangular children. It omits full Ys and cuts parallel to trapezoid bases.

## Reproduce the numerical cross-check

Run `python3 -B audit/sectors.py` from the verification directory. The three text files under sector15 come from the historical private Prime-Scale-proof.zip, SHA-256 `330536ce544ac424b9a240e53e3d2e14e837543f538894c065c609e7bb750c60`. Trailing whitespace and blank lines are omitted. The recorded directions and path weights are inputs. The new [checker](sectors.py) recalculates the outputs.

* Check all six weights, the central remainder, the two minima and each marked sector.
* Recreate all 1,112 interior polygons over the rationals. Check determinant area, strict convexity, containment, grid directions, pairwise separation and sorted side lengths. Compare all dimensions and directions with the integer plans.
* For the alternate exterior in Study 15, Section 10, follow the recorded alternating directions. Reduce the rational half-perimeters modulo 2^89 − 1. All divisions require invertible denominators. Every pair of distinct residues certifies unequal rational values. The final two strips in each band are equal by bisection. The two trapezoids have different heights and there is a unique pentagon.

The last calculation gives the eight k−b counts in the note. The Lean proofs of 15.03 use parallel strips in each exterior band. The alternating counts remain a separate program check. Neither construction proves perfection of a whole marked sector.
