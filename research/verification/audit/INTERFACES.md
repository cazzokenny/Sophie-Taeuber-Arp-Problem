# Studies 04 and 05 on convex coarsenings

Read the [proof supplement](Study04-05-Interfaces.pdf) or its [TeX source](Study04-05-Interfaces.tex) alongside the [statement index](../index/statements.csv). All results live in the Lean namespace `Net45`. The five completed entries use three mathematical results.

## Geometric inputs

[Division](../src/Plus/NetDivide.lean) describes a convex grid partition with exact coverage of elementary triangles. The [compressed graph](../src/Plus/NetGraph.lean) records straight segments, interior vertices, directions and components. An `Atlas` must match the unit interfaces. This input is supplied, with its incidence and local conditions. Automatic recovery of a compressed drawing from a bare polygon list is outside these results. For the hexagon, [Drawing](../src/Plus/NetCycle.lean) admits a separate through chord, including a chord without interior vertices.

## Proof map

* **04.06 and 05.15**. NetGates, NetGrow, NetFaces and NetDivide construct the polygons left after erasing selected interfaces. NetTotals and NetBirth give the local count. NetGraph and NetKeep retain one component with its actual walls. NetFlux, NetDegree, NetExtreme and [NetComponents](../src/Plus/NetComponents.lean) give the face identity, vertex bound and at least three boundary spokes for a chordless component. See `coarsen`, `balance`, `regionCount` and `components`.
* **04.07 and 05.16**. NetAdj, NetTriangle, NetMedian, NetRank, NetDense, NetLeaves, NetFive and [NetList](../src/Plus/NetList.lean) prove the small graph classification with its degree constraints. The proof of `noBipartite` uses three coordinate medians to force two vertices to coincide. Under the regularity assumptions excluding through chords, full Y configurations and triangles, `sharpened` already rules out the mixed degree tree. The inclusive paper list follows as `graphList`.
* **05.17**. NetWeight extends the regional area condition to closed unions. NetTravel, NetRotate, NetReverse, NetSector, NetTriple, NetRoof, NetDouble, NetAxis, NetDelta, NetTree and NetBranches justify the geometric eliminations in all directions. [NetCycle](../src/Plus/NetCycle.lean) proves `onlyCycle`. For a prime at least 11 with integral positive weights in units of one p-th of the hexagon, a division with two through five regions and no full Y must have five regions and a four-cycle. This is a necessary condition. Neither existence nor impossibility of the cycle follows.

## Remaining implications

[NetGrid](../src/Plus/NetGrid.lean) specializes the dichotomy to equal areas. In `smallPrimeCases`, a coarsening of an 11, 13 or 17 tile grid as above gives a full Y in the original or a four-cycle in the coarsening. The 10 tile case is separate. NetSplit and [NetLimits](../src/Plus/NetLimits.lean) prove `limitFive`, `tenToThirteen` and `seventeen` assuming `NoSmall`. Excluding every convex coarsening to two through five regions remains necessary. Items 04.02, 04.08 and 05.18 stay partial.

The [independent finite checks](interfaces.py) test small interface masks, labelled graphs and double Y areas. These tests do not establish exhaustive coverage of the remaining cases. For the exact types and hypotheses, see [Claims.txt](../index/Claims.txt).
