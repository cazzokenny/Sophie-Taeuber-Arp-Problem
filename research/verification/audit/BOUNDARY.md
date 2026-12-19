# Study 19 proof map

The [six-page proof](Study19-Boundary.pdf) supplements the [frozen manuscript](../../companion/papers/19-BoundaryCounts/paper.tex). Source page numbers there are internal section numbers. The exact theorem types and their dependencies appear in [Claims.txt](../index/Claims.txt). This review uses the existing three-direction rational model, with a common scale cleared to integral supports. Contact subdivisions are allowed. A perfect tiling requires pairwise noncongruence including reflections.

| Scope | Entry point | Verification |
| --- | --- | --- |
| 19.01 | [Poly.Edge.sharpPrime](../src/Plus/Sharp.lean) | Prior result. At least two exceptions for primes above three. For the construction, Top s k u equals the new cap s k (k−u). |
| 19.02, §§2–5 | [Border19.separation](../src/Plus/BorderTheorem.lean) | Assumes the prescribed tile and a common area. The sign suffices for both arm covers and the chain. It follows automatically when only one other exception occurs. |
| §6 | [Border19.chainBound](../src/Plus/BorderLength.lean) and [chainBoundP](../src/Plus/BorderNumeric.lean) | Sum the horizontal and diagonal spans, telescope the levels and square the resulting inequality. The integer threshold is an upper bound. |
| 19.03, §§7–9 | [Border19.copiesP](../src/Plus/BorderNecessary.lean) | Arbitrary input order. The completed seam follows from separation. Apply [Study 20 E](../src/Plus/MateResult.lean) using unordered terminal side pairs. |
| 19.03, §10 | [Pinned19.criterionP](../src/Plus/PinnedResult.lean) | Signed and two-exception perfect tilings with the specified pentagon are both equivalent to a pair of unit-square tilings with jointly distinct widths. |
| §§11–12 | [Transfer19.transferP](../src/Plus/TransferThreshold.lean) and [mondrian](../src/Plus/TransferPhysical.lean) | Conditional on a suitable template of order at most L. The input sides and coordinates can be rational. This includes integer squares. The proof uses no existence assumption for the conclusion outside that implication. |

## Checks that affect interpretation

* [Fixed position](../src/Plus/BorderFrame.lean). The symbols s, k, t denote the outer side, the short edge and the scaled lower z support of C. The third parameter corresponds to d in the manuscript. The remaining list excludes C. Reordering does not affect coverage, and the pair condition uses a permutation witness in copiesP.
* [Arms](../src/Plus/BorderRegions.lean). The pointwise membership tests use both triangles at every site. The [finite area comparison](../src/Plus/BorderSeal.lean) forces equality of the total count before coordinates of each team are bounded. The [chain](../src/Plus/BorderChain.lean) is a permutation of all remaining exceptions. Its level, interval, strict deficit and number of sides are explicit at each link.
* [Reverse construction](../src/Plus/PinnedMiddle.lean). The first row is reserved for C. Only the suffix after the first cut has weight at most m. [The local argument](../src/Plus/PinnedPole.lean) treats that cut separately. [Assembly](../src/Plus/PinnedLayout.lean) checks the physical supports of the first tile after clearing denominators.
* [Template](../src/Plus/TransferReduce.lean). Removing an entire spanning strip closes the gap and preserves distinct widths after rescaling. The order-two case is [ruled out explicitly](../src/Plus/TransferTemplate.lean). At the endpoint L, the [coset count](../src/Plus/TransferCharge.lean) and [width comparison](../src/Plus/TransferWidths.lean) handle both possible valuation classes. The two orientations of the strip construction share [one inductive proof](../src/Plus/TransferLift.lean).
* [Separate computation](boundary.py). The Python check uses exact polygon vertices, determinant areas, strict support intersection and cyclic edge words modulo reversal. It tests every admissible order from 5 to 101, including 3,461 polygons. It also tests scale transitions at smaller primes, the adjacent squared inequalities and trial division for P, P+2 and L. Examples with repeated shapes do not witness perfect tilings.

The manifest preserves the 122 original rows. The proof map does not certify every informal assertion in the papers or an unconditional perfect example at P. The archive is for private review.
