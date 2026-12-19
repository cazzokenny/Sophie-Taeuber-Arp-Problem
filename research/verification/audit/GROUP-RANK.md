# Study 39, Theorem 2 · An alternative proof of the rank criterion

The statement is on line 69 of the archived source. This note gives a proof using the support identity from Section 1. It avoids the intermediate assertion about a maximal isotropic kernel on scattered tiles. The archived proof and credits remain unchanged.

## Precise setting

Write $V$ for the support space, with one coordinate per tile after choosing a basis. We use the identity
$$
  (Wq)^t Zq=3l(q)^2+\|Jq\|^2
$$
for every $q$, and joint recovery from the rows of $W,Z,J$. In the Lean model these are fields of `Frames39.Support`. This note does not establish those geometric inputs for an arbitrary unencoded plane graph. On the selected four-slot faces the residual coordinates vanish. Their two positive factors multiply to a common area. Parallelogram factors are adjacent lengths. Trapezoid factors are the leg and the arithmetic mean of the bases.

Choose a reference in each class. Add all unselected faces as singleton classes. The number $b$ of nonreference faces is unchanged. Write $E$ for subtraction of the reference value on every face. The reference rows of $E$ are zero and can be dropped. Under a change of coordinates from the support basis to the run readings, the transpose of the column matrix in the paper restricts to $(EW,EZ)$, up to row order. The width is read by $D_z$, the second factor by $D_w$. Any lower bound on this restricted rank is also a lower bound before restriction. No surjectivity of the map to the run readings is required.

## Independent coordinates and the equality case

Set $P=W+Z$. If $Pq=0$ then the left side of the identity is $-\|Wq\|^2$. Both sides must vanish. Joint recovery gives $q=0$, and the square map $P$ is onto. Consequently the nonreference coordinates of $EP$ can be prescribed freely. This proves the rank bound.

Suppose the rank is $b$. For every $t$ with $EPt=0$, both $EWt$ and $EZt$ vanish. Indeed, if one extra width difference were nonzero on $t$, adding a scalar multiple of $t$ would prescribe that difference independently of the $b$ sum differences. If every width difference vanishes, the sum differences force the second ones to vanish too.

Let $q$ be the actual support vector. Choose $t$ with $Pt$ the classwise average of $Pq$. Thus $Wt$ and $Zt$ are each constant in every class. Write $x=W(q-t)$ and $y=Z(q-t)$. Within a class $C$ their sums have opposite signs or are both zero. The identity
$$
 |C|\sum_{i\in C} x_i y_i
 =\tfrac12\sum_{i,j\in C}(x_i-x_j)(y_i-y_j)
    -\left(\sum_{i\in C} x_i\right)^2
$$
follows by expanding the double sum. For distinct indices in a class the summands in the double sum equal
$-A(w_i-w_j)^2/(w_i w_j)$, by positive common products. Singleton classes need no positivity assumption. The sum over all classes of $\sum x_i y_i$ is nonnegative by the support identity at $q-t$. Hence every difference product vanishes. Both factors are constant within each class. For a trapezoid the alternating side data in canonical order are $z+w/2,w,z-w/2,w$. For a parallelogram they are $w,z,w,z$. This proves the stated congruence implication in the four-slot model.

## Checks and scope

* `GroupVariance`, `GroupBlocks` and `GroupSigns` prove the identity, its decomposition over an arbitrary reference partition and the strict equality test.
* `GroupEquality`, `GroupRows`, `GroupRank` and `GroupMatrix` construct the prescribed rows, handle an extra direction, and transfer the conclusion to the run matrix. `Columns.rank n` means rank **at least** $n$ in the equivalent form of a linear postcomposition onto $K^n$. `matrixCriterion` gives the bound and the equality implication as the absence of rank at least $b+1$. Face types, actual positive measurements, and the identification of the two column families are explicit hypotheses.
* The independently computed example ranks use exact rational row reduction in `group_rank.py`. Five families on two through five coordinates test every nonsingleton partition. Of 350 tests, 87 attain the bound, 197 have unequal factors and strict inequality, and 66 have equal factors and strict inequality. These are algebraic support spaces. No reverse implication or geometric realization of those examples is claimed.
* This theorem does not supply the valuation gaps of Theorem 3. The explicit matrix check and the Lean proof were produced in this research session and do not constitute external peer review.
