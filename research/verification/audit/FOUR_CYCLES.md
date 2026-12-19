# Four-cycles in convex grid coarsenings

Studies 04 and 05, private edition of 19 December 2026. The [nine-page supplement](Study04-05-FourCycles.pdf) and its [source](Study04-05-FourCycles.tex) give the mathematical argument. The source papers have their original wording. Only statements with all the required Lean hypotheses discharged count as complete in the index.

## What the grid proof covers

All geometric statements use the integer triangular grid and convex strip polygons. The fine input is a perfect dissection of a regular hexagon. A coarsening groups whole tiles into convex grid regions. The index variable is the number of fine tiles. For 10, 11, 13 and 17 the earlier [coarsening proof](COARSENING.md) ruled out two through four regions. The new argument treats five.

| Modules under src/Plus | What is proved |
| --- | --- |
| [WeaveDrawing](../src/Plus/WeaveDrawing.lean) | From unit interfaces, obtain a chord or else a compressed drawing. In the four cases of interest a coarsening with two to five regions has exactly five and a single four-cycle. |
| [WeaveCount](../src/Plus/WeaveCount.lean) and [WeaveBounds](../src/Plus/WeaveBounds.lean) | Walks along unit interfaces through interior sites induce the same component count as the compressed drawing. If the count is n, then 1 + 4n ≤ k. When 1 + 5n > k there is a coarsening of the indicated kind. Eleven already has at most two components. |
| [WeaveGeneral](../src/Plus/WeaveGeneral.lean) | Construct the atlas and counts without a supplied drawing when there is no chord. The weighted prime statement assumes prime k ≥ 11, positive side, the weight equations, two to five regions and no full Y. |
| Ring65 geometry and area modules | Construct the four sides and spokes. The eight representatives give disjoint unit-triangle covers with five positive weights. The weights add up to k. In units of one grid triangle, each area equals 6 times its weight times the squared side divided by k. |
| [Ring65Triangles](../src/Plus/Ring65Triangles.lean) | Reduce the 81 sign cases by the square and descent certificates. Three certificates overlap. The coefficient 117 precludes using one of them at 13. |
| [Ring65Height](../src/Plus/Ring65Height.lean) and [Ring65Finite](../src/Plus/Ring65Finite.lean) | Normalize the height and reduce the desired statements to an explicit table. Its cardinalities and absence of duplicates are proved. |
| [Ring65Recheck](../src/Plus/Ring65Recheck.lean) | Every literal candidate fails strict range or one of the sign conditions, at every positive scale. |

The full declaration list, including individual tilings and the algebra lemmas, is in [the crosswalk](../index/declarations.csv). Search for 04.02, 04.08 and 05.18. The type and axiom check for each reference is in [the transcript](../index/Claims.txt).

## The remaining Lean hypothesis

For each surviving entry r in the table at k, prove `Ring65.Covered k r`. The weights are in the order center, bottom, right, top, left. The premise of Covered allows **all** integer m, n, X, Y with n positive, 0 < m < 2n and the specified five equations after substitution. It assumes neither the sign inequalities nor the full geometric range. The output must match a row up to the positive scale in the theorem. For an equation system with no such solution a contradiction suffices. The target is the universal implication over integers for each row, so the number of rows alone does not measure the remaining proof cost.

| k | All signs × weights | Removed by Lean | Required rows | Coordinates in the external run |
| --- | ---: | ---: | ---: | ---: |
| 10 | 10,206 | 2,142 | 8,064 | 13 |
| 11 | 17,010 | 3,570 | 13,440 | 0 |
| 13 | 40,095 | 7,920 | 32,175 | 3 |
| 17 | 147,420 | 30,940 | 116,480 | 5 |
| Total | 214,731 | 44,572 | 170,159 | 21 |

The last column concerns the full input set. The square and descent exclusions need only be used on the Lean side. `Ring65.finiteReduction` takes a proof of the remaining rows and returns the coarsening exclusion and the component bounds. No extra hypothesis on an input drawing is needed. The result at ten includes a walk between any pair of active interior sites. None of this establishes existence or nonexistence of a fine dissection at any of the four indices.

Reusable pieces include `twoLines`, `rankThree`, `pencil` and `afterDrop` for projection, `twentyOne` for bounded-degree agreement, and `rationalSieve` for a supplied lifting trace. The remaining work includes proving the row-specific projections and degree bounds, verifying their rational root lists, and reconstructing the coordinates with all degenerate cases accounted for. The Lean proof does not import a Python verdict.

## Exact arithmetic run

From the verification directory, use Python 3.11 or later with assertions enabled.

```sh
python3 -B audit/ring_check.py --grid
```

The regular verification script runs the same enumerator without the optional interpolation cross-check. The four files below use the standard library.

* [ring_base.py](ring_base.py) reads the formulas and sign data from the Lean source. This shares input data with the formal proof.
* [ring_resultant.py](ring_resultant.py) produces projected univariate polynomials. The optional grid check compares 21 evaluations for every projection.
* [ring_roots.py](ring_roots.py) enumerates rational heights by modular lifting, removes repeated factors when needed and solves the remaining line restrictions.
* [ring_check.py](ring_check.py) performs the back substitutions and compares the normalized coordinates with the CSV and the Lean literals. A control point with separately chosen weights is recovered for each of the 81 sign cases.

The [extended run](../logs/grid65.log) had 1,060 height hits and 21 coordinate records. An early run cleared only the square of the height denominator and counted 15 rows. The constant term can have degree four. The corrected computation clears the fourth power and checks exact integrality before conversion. The CSV and all formal candidate literals use the corrected run.

In [ring_candidates.csv](ring_candidates.csv), preserve the four sign bits as text, including leading zeros. A bit is one exactly when the corresponding argument on page 5 is negative. Coordinates a, b, c, d are divided by the side. The inside column records strict geometry. Seventeen rows fail that test. The remaining four at k = 10 have different assumed and actual sign words. Two T1 rows describe one point under two different assumed words. These are records with multiplicity, not a count of distinct points.

The arithmetic computation therefore excludes all candidates in the four grids. It is independent of Lean execution and still requires its own formal coverage proof. The three indexed statements remain partial.
