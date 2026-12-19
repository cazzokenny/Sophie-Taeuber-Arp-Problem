# Studies 05 and 09 · formal proof map

The [proof supplement](Study05-09-Proofs.pdf) records the arguments for items 05.08, 05.09 and 09.01. The 39 manuscript sources are unchanged. For the exact types see [Claims.txt](../index/Claims.txt). Each row of [declarations.csv](../index/declarations.csv) names one checked reference to a Lean declaration. A proof of a conditional statement retains its hypothesis in the type.

## Study 05

The starting point was the [second supplement](Study05-Group.pdf), especially its distinction between a quotient of rational points and a set of locally soluble coverings. The new proofs identify the second set with a Selmer group in the torsor definition. They do not infer that every locally soluble covering has a rational point.

| Mathematical step | Checked code |
| --- | --- |
| A commutative torsor algebra with two labelled commuting involutions has a presentation by two square roots | Sel05.Torsor.normal |
| Each such algebra has a unique isomorphism class in the quotient used for H¹ | Sel05.Torsor.uniqueClass and Sel05.Torsor.sameClass |
| Two presentations agree precisely when both squareclasses agree | Sel05.Pair.isoIff |
| Universal property and equivariance of extension of scalars | Sel05.Pair.baseChange and Sel05.Pair.respect |
| Finite fibres of the tangent doubling equations, both directions, with the two translations and functoriality | Sel05.FinitePt.forward, backward, action and natural |
| The fibre at infinity and its labelled two-torsion action | Sel05.Curve.kernelIff and zeroAction |
| Real and nonarchimedean tests | Sel05.Arch.realIff and Sel05.localPoint |
| Every global class is represented, the representative is unique, and all local conditions agree | Sel05.represent, distinct, fullLocal, comparison and bijective |
| The exact order in every residue class | [Sel05.selmerExact](../src/Plus/StepSelResult.lean) |
| The original conditional corollary and a version with the single required implication | Sel05.chart and Sel05.chartAtEight |

Here H¹ is the set of equivariant isomorphism classes of torsors. The proof works with the explicit group of order four of the split cubic. It uses the invariants and Galois algebra identities to derive the square-root presentation. No comparison theorem with a separate complex of continuous Galois cochains is claimed. The cardinality result needs a bijection of sets. It requires neither a computation of the general cohomology group law nor a rank criterion. The chart uses the external implication stated in the original paper, now only at order eight. In particular it gives no unconditional positive rank assertion in an unresolved cell.

The local fields are constructed from rational Cauchy sequences and from compatible residues at each rational prime. The finite calculations of [coverings.py](coverings.py) are examples. The comparison theorem quantifies over every rational prime and all precisions. The geometric exclusions at 17 in 05.18 are still outstanding.

## Study 09

The root is [Frame09.verified](../src/Plus/StepVizResult.lean). Unpack [FrameResult](../src/Plus/StepVizConclusion.lean) for the geometric assertions and [Marked.Embedded](../src/Plus/StepVizMarked.lean) for a single witness in the resulting dissection. In the latter, one pair of integer scale factors acts on the entire board. A common translation, turn, reflection or composition then carries it into the realized list. Each such operation gives Poly.Cong. Valuations apply at unit hexagon scale before the integer dilation.

* The input template is the 24-rectangle solution of platers and contributors. See [license](../src/LICENSE-Mondrian.txt), [coordinates](../src/Poly/FrameData.lean) and [incidence labels](../src/Poly/Supports.lean). The template is used with its original order. The signed exterior is face 0.
* The support space is the specific trivalent resolution of arm U used in the paper. The formalization spells out the corner and cut readings as Allowed. Independent motion of the exterior of a different resolution is outside the claim. The geometric interpretation of the named coordinates is part of the translation reviewed here. The proof does not extract a general trivalent resolution from an arbitrary Poly.Dissection.
* Frame09.Cert.complement checks an integral decomposition of the identity. The seam kernel is thereby identified with the image of support readings. The variation equations in Frame09.derivatives, force and receiverInArm realize each zero-sum load with fixed exterior. Frame09.fullResponse accounts for the two outer span directions. The rational boundary minors extend to the real field by Frame09.keepRank.
* The original proof of minimality used the support graph. The new proof uses 50 corner positions. The zero pattern and connected pairs are certified over the integers. A nonzero corner of a rank-one block forces equality across a tree on the other 23 faces. The count is then one or 24. See [minor argument](../src/Plus/StepVizMinor.lean).
* The rank condition is expressed by selecting output coordinates with surjective joint evaluation on the kernel of the class tests. Frame09.Grouping.invariant converts failure of strict rank to invariance by averaging. Frame09.Cert.joint and Frame09.rigid prove the uniqueness used in the averaging step using a factor of five. No inversion of the Gram determinant is needed. [The final argument](../src/Plus/StepVizRankBound.lean) uses a dummy zero row to include swapped positions. The characteristic of the field is independent of the prime in the construction.

## Independent calculations

The [additional script](torsors_frame.py) enumerates all ordered nonzero distinct coefficient pairs in six odd prime fields. It finds the preimages of every point by the tangent law, then reconstructs the same fibres by roots. It checks both translations and the cases with a zero root. This gives 810 curves, 12,870 finite fibres, 2,430 branch points and 10,440 finite halves. It independently reconstructs the support labels from the rectangle data, computes connected components for all 50 deletions, checks both Gram cofactors and all 300 gcd divisibility tests. Only the input data and the table of potentials are read from Lean sources. These computations complement the general theorems.

The [session record](../logs/session62.log) lists the run boundaries. This is an internal check. The paper-to-Lean correspondence remains open to external review.
