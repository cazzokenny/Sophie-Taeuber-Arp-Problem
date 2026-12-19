# A direct proof for the five-region obstruction

This is the current proof map for Studies 04 and 05. Read [the nine-page supplement](Study04-05-Closure.pdf) with its [TeX source](Study04-05-Closure.tex). The [earlier reduction](FOUR_CYCLES.md) records the route to eight layouts and the larger algebraic search.

## Statements

All use the original triangular-lattice model. The fine tiles have equal area and are pairwise noncongruent. A coarsening takes the union of whole tiles in each class and requires a convex region for each class. Neither equal group sizes nor distinct coarse shapes are needed.

| Study | Entry in [Gate66Result.lean](../src/Plus/Gate66Result.lean) | Conclusion from a perfect dissection |
| --- | --- | --- |
| 04.02 | Gate66.study0402 | For 10, 11 or 13 tiles, no convex coarsening has 2 through 5 regions. |
| 04.08 | Gate66.study0408 | The internal interfaces have one component at 10, at most two at 11 and 13. The boundary of the hexagon is removed. |
| 05.18 | Gate66.study0518 | At 17 the same coarsening obstruction holds, with at most three interior components. This does not assert existence. |

Gate66.tenConnected includes an actual walk for any pair of active interior cut sites. Gate66.atLeastSix, Gate66.twoComponents and Gate66.componentBound give the numerical conclusions separately. The general component estimate follows from the existing Weave.ifNoSmall. The statements retain the original assumptions, including the external rank criterion in the separate conditional corollary 05.09.

## Why the earlier premise can be avoided

Ring65.finiteReduction asks for coverage of the bare systems used by a particular enumeration. Its type and proof are preserved. For this edition the proof goes through Ring65.Unresolved. A geometric witness supplies a cell with strict interior inequalities, four sign bits and ordered positive region weights. Solving the larger problem for all algebraic inputs independently of those conditions is unnecessary.

The geometric facts are preserved by Gate66.gets and Gate66.Good. The kernel proves the eight families of reports cover the actual residual lists. A valid witness would reach a checked branch and contradict one of its certificates. None of the three statements takes an external candidate table, auxiliary drawing, factorization oracle, computation result or extra completeness premise as input.

## File guide

The modules below are in [src/Plus](../src/Plus). Each file family uses the layout name and then four sign bits. A one denotes a strictly negative form, while a zero includes equality.

| Module or family | Function in the proof |
| --- | --- |
| Gate66Basic and 65 Gate66Case files | Derive 529 weight inequalities by positive products of linear forms in each cell. |
| Gate66Position and 65 Gate66Map files | From a geometric witness derive three equations and a necessary projection of degree at most 20. |
| Gate66Base, Gate66Packet | Compare homogeneous polynomial expressions using a common degree, value at the integer pair (2^192,1), and a proved bound on the sum of absolute coefficients. |
| Gate66Mod, Gate66Factor | Clear common divisors, use a modular inverse of the leading coefficient and check every residue. Retain explicit positive linear roots below 2. |
| Gate66Batch, Gate66Slices and 65 Gate66Run files | Evaluate each ordered weight list. Prove the concatenation of verified batches is exactly the filtered list. A deferred row must be a member of a specified exception list. |
| Gate66Width, Gate66Ends and 5 Gate66Rare files | Verify each deferred factorization with its listed roots. Derive an impossible width, linear constraint, or nonzero constant times a power of the positive side. |
| Gate66Ledger, 8 Gate66Group files, Gate66Tables | Combine the proofs, recover the ordered cell labels, count the rows and rule out Ring65.Unresolved. |
| Gate66Result | Apply the existing coarsening and component arguments, then expose the direct statements. |

The term with zero scale in a batch is a marker for deferred work. The batch theorem yields membership in the exception list for such a row. The corresponding Gate66Rare module proves that every member of that list is impossible. The marker cannot certify an exclusion.

## Exact count and a second calculation

| Tiles | Residual sign cases | Ordered inputs | After weight inequalities | Exceptional rows | Height incidences |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10 | 64 | 8,064 | 671 | 10 | 11 |
| 11 | 64 | 13,440 | 1,228 | 0 | 0 |
| 13 | 65 | 32,175 | 2,864 | 1 | 2 |
| 17 | 64 | 116,480 | 10,107 | 23 | 26 |
| Total | 257 | 170,159 | 14,870 | 34 | 39 |

Run the following commands in the verification directory.

~~~sh
python3 -B audit/gate_check.py
python3 -B audit/ring_check.py --grid
~~~

The first program reads the actual Lean expressions, recalculates all fifteen quadratic coefficients in every filter, compares every surviving weight in order and multiplies the factor lists. At each of the 14,870 inputs it recomputes the projection with integer arithmetic at 21 distinct values. A separate rational-root calculation and back-substitution recover all 39 height incidences and three rational positions. All three occur in the old 21-row file. The T2 position meets a side at equality, and the two P1 positions violate opposite diagonal bounds. The second program covers the earlier, larger set of 214,731 systems. Both use only the Python standard library. They reuse the prior formulas and exact arithmetic routines and run independently of the Lean evaluator.

See [257 cell and size combinations](gate_rows.csv), [39 height incidences](gate_heights.csv), [the geometric audit](../logs/gate66.log) and [the broad audit](../logs/grid66.log). The first column after height in the detailed file is the signed width divided by the side. The column rational_positions counts the positions obtained by solving the remaining equations before imposing the strict interior conditions.

## Scope of the checks

[Trace66.lean](../index/Trace66.lean) follows references in the bodies of constants belonging to the new modules. It stops at the previous imports and checks the presence of every family in the direct proofs. This complements the axiom scan and the kernel replay. The [printed types](../index/Claims.txt) record each statement. The primary compilation checks them as a single file. The second compilation checks consecutive pairs of commands in order-preserving groups. The concatenated output must agree byte for byte.

No source edits to the original papers are required for these supplements. The inventory covers the tracked claims. Separate editorial review of the manuscripts remains appropriate.

## Regression tests

[Controls66.lean](../index/Controls66.lean) checks 20 conditions in five small theorems, separate from the main build. The checks distinguish a strict inequality from equality, test the radix bound at its endpoint, accept an actual P1 certificate, reject six corrupted variants, compare moduli for a quadratic and check list lengths and deferred membership. See the [separate report](../logs/controls66.log).
