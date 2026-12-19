> Historical note from edition 694. The remaining cases of B are now proved. See [the 761 update](BCDE.md) and [the replacement proof](Study20-BCDE.pdf).

# Study 20.02 · Theorem B and the rank argument

The source statement is on line 166 of Study 20. Read the [proposed correction](Study20B-Repair.pdf) with the [TeX source](Study20B-Repair.tex). The original paper remains in the frozen companion tree. The correction concerns the necessity argument in sections 6 to 9. Attainment in section 10 is a distinct claim.

## What the machine checks

Use the three-direction rational grid with repeated shapes allowed, prime p at least seven, outer side s and short length k in integer lattice units. Coordinates are x, y and z = x + y. In the paper, c = k/s. The variables t and i in Layout correspond to the left width in grid units and the integer l in the paper. The formulation places the unpaired sides horizontally. The bottom of C and top of D are points. The stronger assumption that all four other sides have positive length is needed by the proposed geometric repair.

| Result | Entry point | Scope |
| --- | --- | --- |
| Exact order at p | [Two20.orderOne](../src/Plus/TwinSteps.lean) | All three choices of axis |
| Moment reduction | [Two20.reduction](../src/Plus/PivotResidue.lean) | Any proposed configuration with pk at most ρs |
| Full aligned layout | [Rail20.layoutOfAligned](../src/Plus/RailCut.lean) | A common coordinate offset for the two outer short sides, either residue |
| Real bound and equality when p = 3m+1 | [Path20.theoremB_one](../src/Plus/PassResult.lean) | No alignment hypothesis |
| Regular seam levels | [Path20.regular](../src/Plus/PassRegular.lean) | The two exceptional levels and both levels of each horizontal-sided parallelogram |
| Order and displacement | [Path20.travel](../src/Plus/PassTravel.lean) | An event-free open interval with regular endpoints |
| Removal first | [Path20.removing](../src/Plus/PassMatch.lean) | Equality of rank intervals and both displacement bounds |
| Insertion first | [Path20.inserting](../src/Plus/PassInsert.lean) | The intervals coincide or touch end to end |
| Remaining cases | [Path20.classify and Path20.inOrder](../src/Plus/PassLimits.lean) | Exact necessary conditions for a strict failure or a displaced equality |
| Strict failure | [Path20.testFailure](../src/Plus/PassResult.lean) | A prime congruent to 2 modulo 3 and reversed levels straddling zero more than one side apart |
| Adjacent intervals | [Path20.adjacentBounds](../src/Plus/PassResult.lean) | Two strict inequalities for the orientation where C has the earlier ranks |
| Numerical estimates | [Path20.separateEnds and Path20.bandLimit](../src/Plus/PassResult.lean) | The area tests after a geometric reduction |

## Two independent parts of the formal argument

For aligned sides, the functions P and Q on the (x,z) lattice count the two orientations of moving cells. A local cancellation gives an integer potential. The potential is constant even at the boundary vertices of a nonmoving tile, and the two pentagons have common value t. Select the nonmoving rectangles on all other levels. At heights irregular at p the mixed differences of their four corner indicators cancel pointwise. Summing against the square of the normalized height shows that their combined doubled area is integral at p. The tile count must be divisible by p but is strictly smaller than p. This forces an empty selection. See [the cancellation](../src/Plus/RailCorners.lean) and [area argument](../src/Plus/RailGap.lean).

On each diagonal the potential rises by one outside the central region. The outer values and monotonicity then determine the [entire potential](../src/Plus/RailProfile.lean). Its increments place whole tiles in the four arms. The grid equality gives the exact central cover and counts the upper left region, including the zero-width case. These statements use the discrete grid directly.

For an arbitrary placement, the two prefixes U and V count active unit slots above and below each horizontal seam. The [seam equations](../src/Plus/PassSeam.lean) follow from grid coverage. Following one rank across each elementary step preserves an adjusted coordinate modulo the rationals integral at p. This yields a displacement test even without a continuous-path formalism.

## The manuscript gap

With insertion first, the claim that preservation of through labels alone identifies the two rank intervals is invalid. Insert two slots at rank 3, then remove two from rank 1. Old slots 1 and 2 disappear. All surviving old labels are unchanged. [Path20.adjacentExample](../src/Plus/PassResult.lean) proves this issue for ordered slots. It gives no polygonal counterexample.

The proposed repair adds the residue calculation, tests the two limiting slice gaps in the adjacent case, and uses the area budget of the paths ending or starting inside the hexagon. The exact identities are checked in Lean only to the extent indicated above. In particular, the full p = 3m+2 case remains partial.

## Next geometric obligations

1. Generalize the no-gap argument to the two exterior through bands during insertion or removal, including an absent band. Deduce the central square or clipped square for all remaining paths.
2. In the coincident insertion case, turn strict separation into a whole-tile region with area smaller than A.
3. For adjacent ranks, prove the two terminal tiles are wholly outside the through bands, use the area estimates and exclude exhaustion by two straight tiles. Supply the reflected orientation.
4. For the mixed equality positions, recover the two straight extensions and compare whole arm counts above and below the midline. Connect the strict pentagon assumptions explicitly.

These are geometric obligations for a proof in Lean. The [regression script](rail.py) only tests examples. It reuses the earlier polygon generator, checks 159 tilings with 5,085 polygons and 212 zero-width arms, then tests 4,512 lists of ranks. Of the 1,240 unequal pairs with unchanged through labels, 476 pass the residue test and all are adjacent. No existence claim for those 476 order models follows.
