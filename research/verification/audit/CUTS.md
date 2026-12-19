# Straightening, atom decomposition and finite checks

The [proof note](Study29-36-Cuts.pdf) and [TeX source](Study29-36-Cuts.tex) accompany the 2418-module edition. The [statement list](../index/statements.csv) records every original claim and its scope. Each link below goes to a source file in the verification tree.

## Two matched statements

| Item | Proof | Inputs and conclusion |
| --- | --- | --- |
| 29.01 | [Cut68.straightening](../src/Plus/Step68Straightening.lean) | An interior-disjoint rational affine paving, continuous support bars, a duplicate-free selection of equal area and two exceptional terminal currents. The result records extrema, area, fixed horizontal positions, generic order, closed coverage and interior uniqueness. |
| 36.03 | [Atoms68.minimumCuts](../src/Plus/Step68Ranks.lean) | A finite ground set and the preceding rank and restricted block conditions. A nonsingleton crossing component has a nonempty sending exterior and a connected receiver atom graph. Its members are characterized in both directions. |

For 29.01 the [geometric lemma](../src/Plus/Step68Supports.lean) shows that a continuous support cannot enter the open section of a continuing tile. The more general packing proof only needs this exclusion, the tile data and conservation. [Event cancellation](../src/Plus/Step68Events.lean) fixes each abscissa. [Rational comparisons](../src/Plus/Step68Cuts.lean) let the closed cover be tested at any real point. Identifying equal levels preserves the two imbalances. No assertion about lifting a merged network is used.

For 36.03 the [block argument](../src/Plus/Step68Blocks.lean) rules out three disjoint active sending blocks opposite one receiver. After uncrossing, [a minimal mixed set](../src/Plus/Step68Colour.lean) yields an edge across every two-colouring. [The outside argument](../src/Plus/Step68Outside.lean) first handles subfamilies whose union receives. This supplies the induction step to show that the whole union receives. [Component classification](../src/Plus/Step68Component.lean) uses maximality only for the reverse implication and the strong parts. Instantiating all rank hypotheses from arbitrary geometric input remains distinct from this component statement.

## Sixteen additional partial entries

| Items | What is now checked | Missing input |
| --- | --- | --- |
| 12.01, 12.02, 21.01 | [All recorded layouts](../src/Plus/Step68Report.lean), [attainment](../src/Plus/Step68Sharp.lean), [arbitrary-order strip construction](../src/Plus/Step68Alternate.lean) | [Reduces](../src/Plus/Step68Deficit.lean) for arbitrary relevant layouts and complete generation |
| 22.01 | [Seam comparison](../src/Plus/Step68Comparison.lean), [stepped example](../src/Plus/Step68Nine.lean), [component and circuit tests](../src/Plus/Step68Circuit.lean), [forced pair](../src/Plus/Step68Fixed.lean) | Geometric extraction, orientation choices and exhaustive classifications |
| 25.02 | [Integral scaling](../src/Plus/Step68Lattice.lean) from a shifted leading-part identity, norm expansion and reconstruction data | Obtain the data and prescribed minor size from arbitrary rational input |
| 27.01 | [Local core exclusions](../src/Plus/Step68Core.lean) and [fixed-arm widths](../src/Plus/Step68Arms.lean) | Initial split, recursive exception bounds and propagation |
| 28.01 | [All fourteen lower bounds](../src/Plus/Step68Fourteen.lean) through cell coverage and exact congruence counts | Upper bounds and separate double-L assumptions |
| 33.01–03 | [Candidate bijection](../src/Plus/Step68ResidueMap.lean), [finite estimate](../src/Plus/Step68Mass.lean), [trace and path budget](../src/Plus/Step68Paths.lean) | Analytic estimates, geometric paths and junction counts |
| 34.01–02 | [Isoperimetric induction](../src/Plus/Step68Peel.lean), [lifting and chain counts](../src/Plus/Step68ChainRank.lean) | Resolution, bounded column basis and planar incidence data |
| 36.02 | [Primitive binary obstruction](../src/Plus/Step68Binary.lean) up to 209952 | Projection-to-form reduction and general elimination |
| 37.02 | [Progression aggregation](../src/Plus/Step68Intervals.lean) through the power 45/46 | Estimates for exchanges, corrections and squares in progressions |
| 38.01–02 | [Null vectors and boundary rank](../src/Plus/Step68Bands.lean), [generic slices](../src/Plus/Step68Toggle.lean), [cube census](../src/Plus/Step68Heights.lean), [span three](../src/Plus/Step68Span.lean), [symmetry](../src/Plus/Step68Symmetry.lean) | Geometric realization, other slope cases and congruence witnesses |

## Reproducing the checks

From the distribution root, run the following commands.

```sh
python3 -B check_index.py
python3 -B verification/audit/grid68.py companion/calc
bash verification/verify.sh
```

The second command reruns only the new table comparison. With no path argument it checks the packed records and the stepped grid on their own. With the companion path it solves a system for readings at each oriented edge using the supplied rotations and compares every sorted rectangle list, the original record indices and the displayed repeated pair. The nine-tile step is compared at the exact least common denominator.

The full proof run uses Lean 4.28.0 and the repository's pinned imports. Reading the saved index alone does not run the kernel. [Trace68](../index/Trace68.lean) follows proof bodies from eight results and checks that all 137 batch proofs occur in the projection census. [Controls68](../index/Controls68.lean) checks positive and negative examples for packed rectangles, admissibility, triple codes, corner dimensions and the trace recurrence.

The calculation packages have their original provenance. This review compares implementations and kernel output. Human review of mathematical scope and attribution remains pending.
