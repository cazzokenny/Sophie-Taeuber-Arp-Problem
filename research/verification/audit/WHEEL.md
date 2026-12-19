# Study 12 · Theorem C

The statement on page 3 of the individual paper extends the summary on page 1. Both versions are covered. In the spoke-deleted case each ordinary spoke has energy $b$ and each rim edge energy $a$. They are positive rationals with the same exponent at two. Equivalently, $b/a$ is the ratio of odd integers, the definition of `Peel.Odd`. In the rim-deleted case the theorem asks for unit energies.

The vertices of the cycle are numbered from zero. The endpoint is repeated only when the marked edge is a spoke. In `Wheel12.Spokes` the hub potential is zero and the marked vertex has value one. In `Wheel12.Rim` potentials are relative to the hub, so the first and last levels differ by one. Adding a constant recovers the convention with the first terminal at zero. The Lean statements quantify over sequences on the natural numbers and assert uniqueness only at the vertices in the graph. Values outside this range are irrelevant.

## An integer proof of the rational obstruction

The level equation gives $r_i=x_{i+1}/(x_{i+1}-x_i)=r_0+i(1+b/a)$. Choose a common nonzero denominator $T$ and write $Tr_i=R+iE$ with $E$ even. Specifically, multiply the reduced denominator of $r_0$ by the odd denominator of $b/a$. Then even $T$ implies odd $R$. Multiplying the level equations and using the nonzero terminal value gives equality of the products of $R+iE$ and $R-T+iE$ for $0\le i<n$. The two products have opposite parity if $T$ is odd. Thus $T$ is even. Dividing their difference by $T$ as an integer polynomial gives $n$ modulo two. In particular $n=2m$.

Pair position $i$ with $2m-1-i$. Set $r=R-T$ and
$$
 f_i=(r+iE)(r+(2m-1-i)E),\qquad Z=T(2R+(2m-1)E-T).
$$
The paired products of the two sides are $f_i+Z$ and $f_i$. Every $f_i$ is odd, $4$ divides $Z$, and $4d$ divides $f_{i+d}-f_i$ for every $d$. The proof in `WheelBlock` works directly with the polynomial $Q_m$ defined by
$$
 \prod_{i<m}(f_i+Z)=\prod_{i<m}f_i+Z Q_m.
$$
The recurrence starts with zero and uses $Q_{m+1}=Q_m(f_m+Z)+\prod_{i<m} f_i$. If $m$ is odd then $Q_m$ is odd. When doubling a block of length $m$, the second block product and its $Q_m$ are congruent to the first ones modulo $4m$. If $Q_m=d a$ with $d\mid m$ and $a$ odd, the doubled expression is $2da\prod f_i$ modulo $4d$. This follows from the two congruences and $4\mid Z$. Induction gives $Q_m\ne0$ for every $m>0$. This handles $Z=0$ without making an illegal division by $Z$.

Consequently equality forces $Z=0$ and $2r_0+(n-1)(1+b/a)=1$. The terms in opposite positions now sum to one. The computed successive ratios are reciprocal in pairs. The first half of the $r_i$ are negative and the second half exceed one. The recursive levels exist, are positive, decrease to the middle and reflect back to the terminal. This proves both sufficiency and uniqueness.

## The other boundary problem and multiplicities

For a deleted rim edge, use hub-centred levels $u_i$ and define $x_1=1/(u_1-u_0)$, $x_0=x_1-1/u_0$. Extend by $x_{i+1}-x_i=1/u_i$. The hub equation closes this sequence. The interior equations give $x_{i+1}(u_{i+1}-u_i)=1$. Telescoping yields $x_0(u_{n-1}-u_0)=2n-1$. Thus the level at the marked vertex is nonzero, and normalizing gives a solution for the deleted spoke. Conversely the reciprocals of the increments of the spoke solution scaled by $2n-1$ satisfy all the original equations. This verifies both directions without a planar duality assumption.

In the unit case the first-half levels are odd rational units. Their successive differences are not units, since twice each reading is odd. The positive magnitudes of the differences increase strictly over the first half. The spoke levels decrease strictly there. Hence no two labels coincide. For $n=2m$, the first $m$ labels encode rim increments and the next $m$ encode spoke levels. `Counts` gives two explicit edges for each label, equal only for the last label. It proves that two drops have the same absolute value exactly when the labels agree. Under the change of boundary problem corresponding drops multiply to $1/(2n-1)$ with the chosen signs, so the same labels and fibres apply.

## Independent arithmetic check

The program `wheel.py` does not read the Lean code. It lists every rational root of the closure polynomial for each test using exact factorization, discards poles, and checks every original vertex balance with rational numbers. For the deleted rim it instead eliminates the hub equation directly. With $t$ the first reading, $P/D$ the terminal ratio over $n-1$ edges, summing the interior equations gives
$$
 (t+2n-3)D+(2-t)P=0.
$$
The program normalizes the endpoint difference only after testing the roots. It checks the reflection identities and recomputes both multisets of absolute drops. The range and counts are recorded in `logs/wheel.log`. The proof for arbitrary size is independent of these finite tests. Statements A and B about the census of general graphs remain separate.

## Lean entry points

* `Wheel12.weightedCriterion` and `Wheel12.weightedReflection` give the parity criterion, canonical form, reflection and range in the weighted case.
* `Wheel12.unitWheels` gives existence, uniqueness and exact fibres for both unit-energy problems. `Wheel12.rimMirror` gives reflection about the hub.
* The nine `Wheel*.lean` modules import only the existing standard-library project. The integer argument and direct correspondence above are additions to the verification supplement. The paper and its original attributions remain unchanged.
