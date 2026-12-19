# Study 39, Theorem 3 · Where the proof stands

The new formalization proves the gap summation at the end of the theorem. The reduction of arbitrary geometric input to this calculation remains outside Lean. The following is a separate mathematical review of what that reduction requires.

## Checking the reduction

Take a full-row-rank basis matrix and divide the columns by their nonzero coordinate values. Pivot on a minimum-valuation maximal minor. Each entry after pivoting is zero or a signed one-column replacement ratio, so it is integral at the prime. The pivot minor is now one. Reduction preserves rank, and the surviving bases are precisely the minimizers of the original valuation less the sum of column weights. This argument allows a common additive shift in all the column weights since all bases have the same size.

For a frame the form after reduction pairs partner coordinates with units proportional to the signed face weights. The sign on the outside is essential. A proper nonempty set of whole pairs has nonzero weight modulo the prime because there are fewer than p internal tiles. If the coordinate projection onto that set split the reduced space, truncating the all-ones vector would contradict isotropy. For scattered tiles only orthogonality to the all-ones vector is available. A block attaining half its coordinate dimension would be self-orthogonal and hence contain the corresponding truncated vector. This gives the same contradiction. Thus each independent block costs at least one unit of dimension deficit. Nested splitting levels carve disjoint nonempty blocks, giving at most a minus one free gaps. For a nonzero collection of scattered tiles this also explains why the deficit a must be positive.

For the minor estimate one must account for every trapezoid, including the exterior when present. Fix a common independent row set. An ordinary column has at most two opposite unit entries, and the determinant of a square submatrix of these columns is zero or a signed unit by expansion, or by row dependence if no sparse column remains. After multiplying a special column by two, its absolute column sum is at most six. Laplace expansion in those columns bounds the nonzero integer determinants by six to the power t. Only one column per such face is special. The factor two is a unit for the stated primes. In the kernel description the complementary minor identity introduces a common scalar and hence does not change the valuation spread. The argument relies on the paper's incidence model, including its description of the exterior row and its identification of the seam kernel.

## The formal boundary

For a high-to-low greedy basis and a low-to-high one, count selected columns in each upper level set. The difference in the two counts is its connectivity coefficient. The two occurrences of a positive-side gap have coefficients high and low. Their contribution is the width multiplied by the sum of these two coefficients. The central gap contributes a nonnegative extra term. The formula is insensitive to the order in which gaps are listed.

* `Frames39.Spread.layerCake` expands this identity from finite lists and the supplied count equalities. `levelBound` uses the common scaled valuation and the bound on the unscaled minors.
* `frame` charges each gap twice when the partner coefficients agree and cannot both vanish. `trim` and `scattered` prove that deleting the largest gaps covers any permitted set of zero-cost gaps. The result is expressed as a power inequality, avoiding approximate logarithms.
* Missing formal steps include construction and reduction of the two basis matrices, the determinant bound, the greedy count identities, partner duality, and the splitting argument above. Accordingly row 39.03 remains partial.

The independent script `gaps.py` uses modular row reduction at 11. It enumerates every column basis in 48 frame examples and 140 scattered examples, then compares the extreme sums to the connectivity formula. The examples test reduced spaces. They do not test all possible tilings or the valuation lift.
