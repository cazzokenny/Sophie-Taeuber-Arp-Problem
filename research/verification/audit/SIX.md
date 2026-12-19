# Study 01 · six equal cells

The assertion in [SixFinal.lean](../src/Plus/SixFinal.lean) is `SixTiles.noSix : ¬ Poly.Attainable 6`. Together with the two-through-five exclusions, `SixTiles.lowerSeven` makes seven the lower bound for every positive integral side length. See [the English supplement](../addenda/Hexagon-Addenda-613.pdf), pages 7–8. Study 01 reports the stronger minimum nine. Cases seven and eight still need formal proofs. The separate minimum-side search for nine is outside this proof.

## What is quantified

The input comprises a hexagon and a list of six integral support boxes. Positivity, tight supports, elementary-cell coverage, equal area and pairwise noncongruence are inherited from the grid definition. Triangular grid edges and whole elementary cells are essential. The proof places no upper bound on the outer side. It never assumes a finite catalogue of topological types. Equal area here means twice coordinate area is the square of the side.

[SixBase](../src/Plus/SixBase.lean) supplies each comparison as a six-way disjunction. Equality of endpoints is allowed. The proof needs one comparison for every pair and permits several. [SixFork](../src/Plus/SixFork.lean) uses the separator theorem after proving concurrence for cyclic comparisons. Thus a misplaced junction cannot hide a triangular hole. The cut sizes and cyclic group sizes cover the positive partitions of six into two and three parts respectively.

## Logical coverage

* [SixBoard](../src/Plus/SixBoard.lean) has 398 alternatives. In source order these are res0 through res396 and unk0. The historical search label unk0 names the fully resolved Case397. Its proof uses only ten of the fifteen supplied comparisons. The disjunction does not assert realizability or uniqueness.
* [SixCompiler](../src/Plus/SixCompiler.lean) translates rows into applications of earlier theorems, case splits, and the transitive comparison lemma. Every row is submitted as a theorem with a proof term to Lean. Rows in SixTree00 through SixTree11 use 6,429 such theorems. The last row has no comparison hypotheses. The names preserve gaps left by discarding unused steps. No search code or algebra system supplies an axiom. The [entry-point report](../index/Claims.txt) records dependencies of the reduction and the final conclusions.
* [SixBound](../src/Plus/SixBound.lean) proves the scaled lower tangent inequality. The 436 strict contradictions use integer lower bounds at denominator one million. Degenerate rows require only nonnegative widths. A separate signed-area walk and integer charge calculation gives a minimum strict margin of 109/125000 per unit side.

## Equality and irrationality

The 382 polynomial certificates apply only after checking all interval inequalities including endpoints. They need no assertion that the trial support vectors themselves describe tilings. Both ends of a shared weight are charged, and the exterior remainder sums to six times the trial scale. [SixGap](../src/Plus/SixGap.lean) controls both signs of each discrepancy via [SixPrice](../src/Plus/SixPrice.lean) and the earlier rational mesh lemmas. The square of a sum is bounded by twice the sum of the two squares. The linear combination step covers 351 single selections, 30 pairs and one triple. In particular, no algebraic independence of different perimeters is assumed. Nonzero homogeneous residues include the direction with denominator zero.

In the 16 other cases, [SixRigid](../src/Plus/SixRigid.lean) derives congruence from equality of two tangencies in matching orientations. Subtracting the two scaled support vectors leaves a translation. The equality check in SixEqual0 through SixEqual3 exhibits the actual pair and uses the full congruence relation. Equal area or equal perimeter alone would be insufficient.

## Separate implementation

Run `python3 -B audit/six.py` from the verification directory. The Python code needs the standard library and a C++17 compiler. It reads the terminal premises and coefficient lists from the Lean sources. It checks independent weighted witnesses in [six_walls.json](six_walls.json) and additional reference coordinates in [six_rational.json](six_rational.json). For polynomial identities it substitutes into the two-cut area formula at more distinct integers than the degree bound. It tests each prime on the affine line and at infinity. This gives 2,292 area identities, 33,720 exact evaluations, and 16 exact checks using segment intersections and side words.

[The C++ count](six_cover.cpp) reads only the 840 terminal patterns. It ignores every SixTree row. Fix the first five labels, quotient the ten comparisons by permutations of those labels and the dihedral group, and compute orbit sizes by counting stabilizers. The 42,660 prefix representatives have 7,776 possible suffixes each. The stabilizer is used only on the prefix. For any one labelled prefix, a fixed relabelling permutes the entire suffix set. Thus multiplying each representative's count by its prefix orbit size is valid even in the presence of stabilizers.

Direct matching covers 470,017,092,816 labelled words. The 121,864 outstanding representative suffixes disappear in six rounds. A round replaces a comparison by one implied by two others, and accepts the word only if the new word was already covered before that round. This avoids circular reasoning. The resulting total is 470,184,984,576 labelled direction assignments. A word need not be geometrically realizable.

The [transcript](../logs/recheck49.log) includes the run. The computations share the terminal mathematical inputs. This is an internal cross-check, with no external referee report. The independent argument uses a different reduction from the historical junction maps in the paper.
