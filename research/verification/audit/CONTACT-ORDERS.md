# Study 02.01 · Recovering the nine-tile layouts from junction orders

The general rigidity argument has no restriction to nine tiles. The 42 finite
certificates in this edition belong to the search in [SIDE-504.md](SIDE-504.md).
The exact statements are in [Claims.txt](../index/Claims.txt).

## What a record requires

The six outward normals in cyclic order are x, z, y, −x, −z, −y, where z=x+y.
A record is a list of cyclic lists of pairs (tile index, outgoing ray).
For successive pairs (i,d) and (j,·), the required comparison on a trial
drawing P is

    h(Pᵢ,ν) + h(Pⱼ,−ν) ≤ 0.

Here h is the upper support and ν is obtained by shifting the ray code
by two positions around the normal list. The last pair wraps to the first.
The drawing may initially have gaps in these inequalities. There is one
global dihedral change of frame and one permutation of the tiles. No
vertex coordinates, contact lengths, similarity ratios or separate
motions of individual tiles are supplied by this hypothesis.

[ContactWords](../src/Plus/ContactWords.lean) encodes the comparisons.
[ContactFinal](../src/Plus/ContactFinal.lean) checks the literal lists in
both directions. For each matched pair, the recorded comparisons give
exactly the ordered contacts of positive length of the tight candidate.
The two lists have length 42, and the junction records are distinct.
This equivalence concerns the support comparisons attached to a record.
It does not extract an embedded graph from an arbitrary dissection.

## Why the coordinates are forced

Let R be the reference drawing at side D and P a trial drawing at side s.
The latter needs only the correct number of tight boxes, their common
area and containment in the frame. Its validity as a tiling is stronger
than the hypotheses of the rigidity lemma.

1. For each tile form the six differences Fᵢ = D h(Pᵢ) − s h(Rᵢ).
   The two scaled tiles have equal area. By mixed area the dot product
   of Fᵢ with the six side lengths of Rᵢ is nonnegative. Equality makes
   Fᵢ a translation. This is [localBound](../src/Plus/ContactDelta.lean).
2. A seam list accounts for every side length, including split sides
   and frame contacts. On internal seams the two normal displacements
   have nonpositive sum. On the boundary the corresponding displacement
   is nonpositive. Summing with the supplied positive integer lengths
   gives a total at most zero. The same total in tile order is at least
   zero by step 1. Thus every tile attains equality, as does every seam.
   See [strictBalance](../src/Plus/ContactSum.lean).
3. Read the certified order backwards. At each step two nonparallel
   normals are already fixed by the frame or by previously fixed tiles.
   They annihilate the translation. This is [pin](../src/Plus/ContactPin.lean).
   Consequently D P = s R in the six supports of each tile, proved by
   [determine](../src/Plus/ContactDrawing.lean).
4. The certificate gives a signed integral combination of reference
   supports equal to one. Apply it to the preceding equalities to get
   s=Dk with k a positive integer. Cancelling D gives P=kR. This is
   [recover](../src/Plus/ContactScale.lean).

## The finite conclusions

* The kernel checks all plans, signed combinations and junction comparisons.
  A record forcing congruent reference tiles also forces a congruent pair
  in every positive rescaling. The 30 excluded records leave 12 distinct
  records, as proved by liveCount and reduceOrders.
* For a perfect nine-tile dissection at any positive integral side,
  terminalIff identifies compatibility with any recorded order with
  being a positive integer rescaling of one of the twelve listed
  layouts at side 504. The converse uses the exact contact comparisons.
* [threeKits](../src/Plus/ContactKits.lean) groups the twelve inequivalent
  layouts into three sets of shapes, with four arrangements per set.
  The matcher tests actual congruences in both directions, including
  reflections. A separating invariant is the sum of the three squared
  widths of tile 7, using zero-based indices. Its values are 795960,
  508104 and 464886. A value for one group does not occur on any tile
  of either other group. Both distinctions persist after common scaling.

## The exact missing assertion

Coverage requires every perfect nine-tile dissection at a natural side
s ≤ 504 with 3 dividing s, no chord and no full Y to satisfy one of the
42 records. These three restrictions already follow from the dissection
and the bound by Screen.side and HalfNet.separator. The theorem coverageIff
shows that Coverage is equivalent to the universal lower bound 504 together
with the classification at equality. Existence is given by Poly.layouts504.
**Coverage is a defined proposition and is still unproved.** An alternative
proof can establish it without following the original enumeration.

## Comparison with the search

[orders.py](orders.py) copies the original enumerator to a temporary
directory and changes only its output at the final acceptance branch.
It compares the 42 exported words and inputs with the Lean source. A
separate calculation intersects all pairs of supporting lines for each
tile. It reconstructs the lengths of all shared segments, compares
both the weighted lists and the cyclic comparisons, and groups the
twelve layouts by dihedral orbits of their vertex sets.

| Internal seams | Records |
| --- | --- |
| 16 | 5 |
| 17 | 36 |
| 18 | 1 |

The original enumerator is a shared input. The independent geometric
comparison checks the terminal data. Upstream enumeration and rejection
of 8,771,792 systems remain outside Lean. The earlier program checks
and their scope are described in SIDE-504.md.
