# Study 25.01 · Quadratic comparison and stable classes

[Stable25.criterion](../src/Plus/StableTheorem.lean) proves both directions
of the first numbered theorem in Study 25, as well as the vanishing of
all area multipliers. The proof starts with the linear perimeter model
specified in that study. It applies to every linearly ordered field and
every group of linear isometries for D = diag(1,3,3). This includes the
shape symmetries. It does not assume an inverse formula, a choice of a
stable partition or a candidate certificate.

## Correspondence

* MatrixData from Study 08 supplies the finite index set, linear A and b
  and the identity ∑‖Aᵢx‖² + (bx)² = ∑xᵢ². The witness has positive
  perimeters and equal strictly positive values of xᵢ²−‖Aᵢx‖².
* A comparison list encodes a finitely supported sum. Repeated terms
  add, and zero weights have no effect. The area coefficients sum to
  zero. The inequality in Form is required at every input.
* Start with one block. Each split uses one common isometry per pair
  across all current columns. The signature lemma proves that these
  literal indicator-column tests give exactly the same partition as
  testing all block-constant vectors. Fixedness holds after at most
  n−1 strict refinements. The finite-index statement orderedCriterion
  uses the ordinary order on Fin n.

## Proof details

At a positive equal-area witness every comparison is nonpositive.
Thus every positively weighted comparison vanishes and its aligned
shape data agree. Its first-order term is zero. The linear part of the
entire form must vanish because the constant term is zero and the form
is everywhere nonnegative. Use the invertible area Jacobian of Study 08
to take the coefficient vector as the image of a test direction.
This makes the sum of the squares of the coefficients zero.

Induct on the splitting rounds. Each edge of positive weight joins
indices already together in the current round. At any block-constant
vector its scalar difference vanishes, so the remaining terms are
nonpositive. Their sum is nonnegative and every positive edge has
aligned outputs. This is exactly the condition for surviving the next
round. The same symmetry works for every column.

For sufficiency orient each block to a representative and subtract the
block averages. The pairwise variance formula bounds the deviation sum
by the energy of this residual. The energy identity makes the difference
nonnegative. The list construction uses both orders with the same
positive scale, reducing them to the chosen order. This accounts for
the factor two in the formal inequality. A single list covers all eligible
pairs. Its construction in simultaneous does not require a positive
solution. Necessity and hence the equivalence do require one.

## Separate exact tests

[The matrix calculation](stable.py) generates 12 rational D-isometries
from permutations of the three centered widths and a sign on the third
coordinate. It checks the metric, composition, and a two-column mismatch
that would pass separate tests on each column. Seventeen models include
a chain attaining n−1 splits and a contraction that moves a mode of a
four-element block into an extra coordinate. The check evaluates the
energy and comparison matrices entry by entry on the standard basis.
After combining repeated weights the latter is zero or a positive
rank-one outer product. The tests cover 504 positive pairs.

The explicit uniform side bound in 25.02 and additional unnumbered
claims in the text require separate verification.
