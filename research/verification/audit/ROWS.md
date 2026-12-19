# Study 35 · counting pentagons at bounded depth

Read the [four-page proof](Study35-Rows.pdf) with [the original article](../../companion/papers/35-Rows/paper.tex) and [the exact declarations](../index/Claims.txt). This map covers the first theorem on page 270 of the collection. It does not cover the two subsequent regularity propositions.

## Scope and input records

The prime p is at least 11. The input grid uses integral support coordinates and permits repeated shapes. The outer side is p^e M. For the paper's depth convention take M prime to p. A truncated subtraction e−j represents the depth if the cut has valuation j. The proofs need no further coprimality assumption about M once the index e has been set. Q denotes p times the scaled area, which avoids a negative exponent at depth zero.

* **All pentagons.** Rows35.allPentagons starts with an EqualGrid. Any pairwise noncongruent list of five-sided input tiles of depth at most D satisfies the first bound. No resolution is involved.
* **Retained pentagons.** Rows35.pentagonRows takes EqualGrid together with Resolved and OnGrid. It counts any pairwise inequivalent representatives of shapes in the retained set. The resolved drawing is an incidence model of the ordered banks and branch ends in Section 1. The formal data allow a superset of the genuine drawings. They do not test planar realizability or extract a resolution from a grid. Each marked shape must occur in the actual grid. The quadrilateral register has exactly as many pairs as there are four-sided tiles. The list of selected internal runs gives the parameter R.
* **Translation boundary.** A bank has an initial slot and successive branch ends. At each end, one incident angle is acute. The record attributes it to the previous pentagon, the next pentagon or a quadrilateral. A resolved occurrence has a unique identifier, even across inserted zero segments. Each marked side is read along the common first segment and any following segments. A branch continuing past a junction has its start in the selected endpoint register. These are local input incidences, not an assumed list of rows. The proof derives the common-height step, the disjoint charges, the row cover and its size bound. No existence theorem for a resolver on arbitrary coordinates is included.
* **Analytic hypotheses.** The proof uses neither H nor B. The outstanding local hypotheses are documented in [LOCAL-ESTIMATES.md](LOCAL-ESTIMATES.md).

## Proof path

| Step | Lean source and role |
| --- | --- |
| Grid geometry | [RowGrid](../src/Plus/RowGrid.lean) checks congruence, widths, area, the five nonzero sides, and strict base growth. |
| Scaling | [RowScale](../src/Plus/RowScale.lean) proves evenness and the half-cut inequality at every depth. |
| Divisors | [RowDivisors](../src/Plus/RowDivisors.lean) uses a positive target no greater than H, including D = 0. [RowLabels](../src/Plus/RowLabels.lean) shows that the shorter completed side lies strictly between L/p and L, so each prime-free divisor gives at most one reflected shape for a given half-cut. |
| Individual rows | [RowHeight](../src/Plus/RowHeight.lean) keeps all intermediate heights and bounds the number of large cuts from the first such cut. |
| Optimization | [RowEstimate](../src/Plus/RowEstimate.lean) proves the two finite bounds. [RowCube](../src/Plus/RowCube.lean) proves attainment and the stronger inequality p s³ ≤ 4 V² K Q. |
| Resolution | [RowBranches](../src/Plus/RowBranches.lean) verifies the charging rule. [RowSeams](../src/Plus/RowSeams.lean) handles both possible mark orientations. [RowRuns](../src/Plus/RowRuns.lean) combines the banks into at most 12 + 6 R + 2 q uninterrupted rows. |
| Final theorems | [RowTheorem](../src/Plus/RowTheorem.lean) passes from noncongruent grid representatives to the counting model and proves both statements. |

[Independent calculations](pentagon_rows.py) enumerate local frames by base and cut. Signed determinant areas are checked from the five vertices. A dynamic program maximizes the number of threshold crossings over paths of height drops. It includes intervening cuts of every depth. The bank test enumerates the admissible mark words of lengths one through eight and all choices of interruptions between marked neighbours. The [run log](../logs/recheck56.log) records the counts. These calculations are finite cross-checks. They do not constitute a separate peer review.
