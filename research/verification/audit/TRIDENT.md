# Study 05.13 · Three linked Y junctions

The manuscript is unchanged. The indexed theorem begins at line 717 of
[05-PrimeCuts.tex](../../revision/papers/05-PrimeCuts.tex). The two end
results are [Trident.noTripleY](../src/Plus/TridentTheorem.lean) and
[Trident.noTripleYGrid](../src/Plus/TridentGrid.lean). Their exact types
and dependencies are in [Claims.txt](../index/Claims.txt).

## Coordinates and scope

Use the three coordinates x, y and z = x+y. After choosing axes along the
two links, the path in the open unit hexagon runs from P=(a,b) to Q=(c,b)
to R₀=(c,d), with a<c and b<d. The rays from the three vertices are
respectively (−1,1) and (0,−1), then (1,−1), then (1,0) and (−1,1).
These are the coordinates of the theorem in the paper. The change from
an unlabelled Euclidean picture to those axes is a convention of the
model. No arbitrary-angle cuts are included.

For prime p ≥ 11 the rational theorem rules out four simultaneous
equations pA = 6i with integers 0<i<p. The i may be different. The areas
are doubled in the lattice basis, so the entire unit hexagon has area 6.
The proof uses neither distinctness of shapes nor the equation for the
fifth region. With t₊ = max(t,0), the equations use the following areas.

| Region | Additional restrictions in the hexagon | Area |
| --- | --- | --- |
| L | x ≤ a, z ≤ a+b | tip(a,b) |
| M | x ≥ a, y ≤ b, z ≤ b+c | mid(a,b,c) |
| N | x ≥ c, y ≤ d, z ≥ b+c | mid(−d,−c,−b) |
| R | y ≥ d, z ≥ c+d | tip(−d,−c) |

The formulas in [TridentFrame](../src/Plus/TridentFrame.lean) are

* tip(a,b) = 2(1+a)(1+a+b) − a₊² − (a+b)₊²
* mid(a,b,c) = 2(1−a)(1+b) − (−a)₊² − (1−c)² + (−b−c)₊².

The last term corrects a corner when b+c<0. Reflection (x,y) ↦ (−y,−x)
and reversal exchange the two ends. The two reversal lemmas reduce the
arithmetic to b+c ≥ 0 without losing the equality case.

## Why the four weights follow

The grid result takes an EqualGrid with integral supports of arbitrary
positive side and a TripleY. This predicate prescribes three interior
vertices, two open links and five rays that meet no tile interior.
Straight cuts can contain additional vertices. The hypotheses make no
reference to weights. A rational lattice drawing can be interpreted at
a common integral scale. The rational equation theorem also applies
directly to the unit picture.

1. [TridentRegions](../src/Plus/TridentRegions.lean) proves membership
   formulas for the tight boxes L and M. The support comparisons for
   the three rays and one link imply closure under passage from one
   cell of a tile to any other cell of that tile.
2. [TridentWeight](../src/Plus/TridentWeight.lean) filters the tiles meeting
   a region. Its cell mass equals that region's indicator. A nonempty
   proper tight box contains at least one tile and cannot contain them
   all. The area valuation gives p times its area equal to 6i times the
   square of the side. No pairwise noncongruence assumption enters.
3. The reflected dissection supplies the other two regions.
   [TridentArea](../src/Plus/TridentArea.lean) computes the doubled areas
   and proves the scaling and positive-part identities. The theorem
   gridFees produces the rational path and all four proper weights.

## Arithmetic checks

Write U=1+a, C=1−c and D=1−d. The order of the junctions gives
1<C+D<2. The right tip has a denominator divisible by p, hence C has
a pole at p. At a prime q the predicate O q means integrality at q.
The predicate Small allows at most a simple pole and enforces integrality
at 2, 3 and 7. It holds for all four areas and for their halves. The
proof of Right.cases keeps products as error terms. It avoids selecting
a numerical valuation for zero.

| Signs of a and a+b, with + including zero | End of the argument |
| --- | --- |
| +,+ | In caseI the right-hand equation forces a pole of b+1. Dividing the two left equations leads to a contradiction at p. |
| −,+ | In caseII, put X=1+a+b. The two offsets force X=C+D. The sole possible exception at 7 forces C+D=12/7. This gives a+b=5/7 and c+d=2/7, violating the order. |
| +,− | In exceptionalOffsets the prime 3 gives c−a=2/3, a+2b=−3/2 and d=−2/3. Substitution gives L+3N=1, forcing p to be divisible by 3. |
| −,− | In caseIV the right alternatives leave C+D integral at every prime, contradicting the strict interval. |

The [separate clipping program](trident.py) intersects half-planes and
computes shoelace areas for 14,016 integer paths at sides 2 through 9.
The 6,090 negative, 1,836 zero and 6,090 positive middle sums exercise
both orientations and the boundary. These finite tests check the formulas.
The universal arithmetic exclusion is proved by the Lean code.
