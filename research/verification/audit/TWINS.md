# Study 20.01 · A denominator forced by two exceptions

Theorem A is on line 121 of the source for Study 20. The entry point is
[Two20.denominator](../src/Plus/TwinTheorem.lean). Given an EqualGrid of
prime size p ≥ 7 with exactly two non-parallelograms C and D, it proves
equality of their absolute imbalances, strict positivity, nonintegrality
at p and divisibility of the reduced denominator by p. Repetitions are
permitted. The argument uses the common lattice scale of the rational
tiling. It does not require the parallel pentagon hypotheses of Theorem B.

## Geometry from the grid

The grid coordinates are x, y and z = x+y. The paper uses −z for
the third direction. The third signed difference therefore changes sign.
All three absolute differences agree. A point support has length zero.
After normalization by the outer side, a row records its supports
a and b, mean side length U, half-difference v and height h = b−a.
The three formulas checked in TwinTile are

* hᵢ = Uⱼ+Uₖ,
* p(Uᵢ hᵢ + Uⱼ Uₖ − vᵢ²) = 3,
* 2vᵢ is the signed difference for x and y and its negative for z.

TwinBoundary clears the denominators of any rational weight function on
the finite set of levels in the dissection. The integer boundary valuation
then applies, even at T-junctions. A parallelogram contributes zero in an
absent direction. In each present direction v = 0 and p U h = 3.
TwinSlabs derives the complete endpoint identity used in the rest of the
proof. The list counts precisely the contributing parallelograms up to
irrelevant zero contributions. No endpoint identity is a premise of
the final theorem.

## Two checks on the arithmetic

1. Write J = b(U+v)−a(U−v). Each exception satisfies J > 3/p − 1/2.
   For h ≥ 1 this follows from the position of the two supports and
   nonnegative lengths. For h < 1 put t = |v|. Independently expanding
   twice the gap gives
   2(J−3/p)+1 = (1−h)² + (Uⱼ−Uₖ)²/2 +
   (h−2t)(4−3h−2t)/2 + 4tR,
   with R = 1+a when v ≥ 0 and R = 1−b otherwise.
   Each summand is nonnegative, and the first is positive.
   The two strict inequalities and the frame moment imply M+2 < p
   in every direction. This avoids the square roots of the paper.
2. Let O be the rational local ring at p and write residues modulo pO.
   Assume the common imbalance lies in O. A pole means U lies outside O.
   At least one pole is forced. If there are two poles and an integral
   third mean, adding its square to the area identity produces a product
   of two poles of order at least two, a contradiction. With three poles,
   test the endpoint identity on the class of each support r defined by
   (t−r)/h in pO. A crossing interval contributes zero modulo pO after
   division by U. Exactly one opposite endpoint matches each support.
   The resulting mean ratios are signs, and the product of each two signs
   must be −1. Among three signs, two agree. This contradicts p ≥ 7.

Only one pole per tile remains. Center the integral class at the lower
support of a pole. Use the weight t−r inside the class and zero elsewhere.
After multiplying by p the first tile contributes 3 modulo pO. The other
tile contributes 0 or 3. Each of M parallelograms contributes 0 or 3,
and the outer frame contributes zero. This would make p divide an integer
between 1 and M+2. A single nonempty class gives the contradiction.

## Reproducible examples

[The separate polygon test](two_exceptions.py) constructs 159 rational
tilings at the 14 primes from 7 to 59, with zero-width or split arms and
different cuts in the middle. It recomputes the 5,085 polygon areas by
the shoelace formula, checks containment and pairwise interior disjointness,
sums the endpoint fluxes, counts each orientation and inspects both
denominators. A separate loop tests two residue identities on 1,008
classes. These tests exercise the conventions. The proof over all
primes is in the ten Twin modules ending at TwinTheorem.

## Study 20.02 · Partial result for parallel unpaired sides

The arithmetic of Theorem B, through page 5 of the study, is now proved.
[Two20.orderOne and Two20.gridSteps](../src/Plus/TwinSteps.lean) use any
one of the three directions in which the lower edge of C and the upper
edge of D have length zero. No absolute placement and no assumption on
the remaining four slots are required. Switch the names of the two
exceptions to reverse the orientation.

Write T and B for the nonzero supports, c for the positive imbalance and
M for the number of contributing parallelograms. The exact flux balance
gives pc(T−B) = 2p−3M. If pc were outside the local ring, T and B would
coincide modulo p. In that class the moment counts internal intervals
modulo p. Since M < p every interval must then be internal. Testing the
two outer supports separately puts both 1 and −1 in the same class,
which is impossible for this odd prime. Thus pc is integral. Theorem A
now makes pc a unit, proving that c has order exactly −1.

The same class argument applied at any center excludes intervals with
height divisible by p. Testing the integral class of T forces all heights
to be integral. Together these facts make each height a unit and its
matching length a pole of order one. The list extraction tracks every
contributing parallelogram in the original grid. A separate calculation
checks all 3,222 such step heights in the illustrated family of 159 tilings.

The [later geometry and rank checks](RAIL.md) prove the bound and equality geometry for residue one. The residue-two case is partial. Theorems C through E retain their previous open status.
