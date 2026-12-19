# Studies 04 and 05 · Small arms cut out by a full Y

Private supplement for items 04.02 and 05.18, 19 December 2026. Both remain partial. See the [four-page argument](Study04-05-Arms.pdf), its [source](Study04-05-Arms.tex), the [earlier graph results](INTERFACES.md), [statement index](../index/statements.csv) and [Lean types and dependencies](../index/Claims.txt).

## Which results start with a dissection?

The input is a perfect triangular-grid dissection in the sense of Poly.Dissection, with positive integral outer side s. The table below uses lengths divided by s. All the new Lean names are in the Arm05 namespace.

* [arms and noElevenY](../src/Plus/StepArmNetwork.lean) use the grid definition Net45.ContainsY directly. For a prime p at least 11, a full Y forces two congruent parallelograms with spans 3m/p and 1. Their tile lists are sublists of the dissection, with m tiles each and no cross-list pair congruent. We obtain 4 ≤ m and 3m ≤ p. At 11 this is impossible.
* [thirteenY and seventeenY](../src/Plus/StepArmResult.lean) use the same full-Y hypothesis. Each conclusion gives at least one subdivided box in the appropriate rows of the table. The witness includes all the tile data in Few.Part. The four-piece child at 17 may result from removing a strip from a five-piece arm. The two original regions need not be subdivided in the same way.

| Total p | Tile count of witness | Spans in the lattice basis |
| --- | --- | --- |
| 13 | 4 | 12/13 and 1 |
| 17 | 4 | 12/17 and 1 |
| 17 | 4 | 15/17 and 4/5 |
| 17 | 5 | 15/17 and 1 |

In these coordinates a box is a parallelogram in the original Euclidean plane. The witness satisfies all three exclusions in Residue. Side tests complete cuts in x or y. Slant tests a complete cut in x+y. Fork tests a full Y at a strictly interior vertex in either orientation. The table lists necessary alternatives. It gives no example realizing any row.

## Proof route

1. [Transfer](../src/Plus/StepArmTransfer.lean) and [Network](../src/Plus/StepArmNetwork.lean) relate geometric rays to tile avoidance in both orientations, then take actual tile lists from the three regions. [Three](../src/Plus/StepArmThree.lean) combines the earlier equal-arm result with the exclusions for weights one, two and three.
2. [Trio](../src/Plus/StepArmTrio.lean), [Board](../src/Plus/StepArmBoard.lean), [Junction](../src/Plus/StepArmJunction.lean), [Low](../src/Plus/StepArmLow.lean), [Upper](../src/Plus/StepArmUpper.lean) and [Diagonal](../src/Plus/StepArmDiagonal.lean) analyze the three pairwise separators. A repeated direction isolates one tile. With three distinct directions, coverage of cells next to the intersection fixes the third separator. [Size](../src/Plus/StepArmSize.lean), [Extra](../src/Plus/StepArmExtra.lean) and [Children](../src/Plus/StepArmChildren.lean) supply the arithmetic exclusions for the original arms and for three-tile children.
3. [Bars](../src/Plus/StepArmBars.lean), [Divide](../src/Plus/StepArmDivide.lean), [Trim](../src/Plus/StepArmTrim.lean) and [Four](../src/Plus/StepArmFour.lean) transfer partitions across congruences and split the lists along actual full side cuts. Weight two would force a congruent pair. At weight four, a side cut must leave weight three. At five it must leave four. One span is therefore multiplied by 3/4 or 4/5, respectively.
4. [Slope](../src/Plus/StepArmSlope.lean), [Angles](../src/Plus/StepArmAngles.lean) and [Center](../src/Plus/StepArmCenter.lean) put a diagonal cut in the orientation w ≤ h and 2t ≤ w+h. A triangle would require pt² = 6j. In the trapezoid case the smaller doubled area is w(2t−w) > w². For the five-piece parent this exceeds the allowance for two tiles. In the four-piece cases the cut passes through the centre.
5. [Bisection](../src/Plus/StepArmBisection.lean), [Repeat](../src/Plus/StepArmRepeat.lean) and [Slant](../src/Plus/StepArmSlant.lean) analyze both trapezoids. A transverse cut would require a square, with cleared numerators 313, 433 or 10249. The only remaining direction forces the same strip in each half. Undoing the half-turn proves congruence of two actual tiles.
6. [ForkWidth](../src/Plus/StepArmForkWidth.lean) and [ForkCut](../src/Plus/StepArmForkCut.lean) rule out a Y inside each remaining box. Two sector areas give positive integral weights i and j. In the extra width 4/5 with p = 17, the denominator argument makes u = 5x integral. The equation 17u²(4−u) = 150(4j−(i+j)u) fails for each of 1, 2 and 3 by divisibility.

## Conditional graph reduction

The statements eleven, study04 and study05 also require a coarsening into two to five regions, with Division, Joins and a supplied Net45.Drawing. At 11 this forces a single four-cycle with five regions. At 13 and 17 the relevant rows above or the four-cycle remain. General construction of the drawing, exclusion of the cycle and the chordless boxes, and the separate ten-tile case are outstanding. In particular no theorem here rules out all eleven-piece partitions.

## Independent arithmetic

[arm_boxes.py](arm_boxes.py) generates the boxes again from the strip rule. It checks 11 boxes, 44 oriented junction weight assignments and four candidate trapezoid splits using exact rationals. Its positive control recovers a junction in the manuscript example with spans 49/54 and 1. It checks the arithmetic independently of the Lean proof and makes no assertion about general planar graph coverage. See the [computational log](../logs/recheck63.log), [second replay](../logs/second63.log) and [run summary](../logs/session63.log).
