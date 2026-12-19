# Cut networks for seven to nine tiles

The [proof supplement](Study01-02-Networks.pdf) and its [source](Study01-02-Networks.tex) give the argument and one worked elimination. The two parent entries 01.01 and 02.01 are still partial. The geometric setting is the integer triangular lattice. All conclusions here apply to every positive integer side for which the stated dissection exists.

## Start with the statements

The [face and link supplement](../extension/README.md) builds on these entry points. The three specializations of `Fan70.extract` give `Fan70.Complex` directly from a dissection. See [the source](../extension/FaceCycles.lean) and sections 10 and 11 of the proof supplement.

* [Work69Joined](../src/Plus/Work69Joined.lean) proves single-component extraction, interior path connectivity and the graph parameters from the dissection.
* [Work69Drawing](../src/Plus/Work69Drawing.lean) defines the precise `Dual69.Data` record. Use `Dual69.extract` with an order bound, or use `Dual69.seven`, `Dual69.eight` and `Dual69.nine` directly. No graph, embedding, coarse division, initial contact orders, certificate rows or radius bound are required from the caller.
* [Work69Four](../src/Plus/Work69Four.lean) gives four **distinct** exterior sites. This result needs only the lower bound of seven on the number of pieces. A site is different from a spoke. Two different spokes may have the same site.
* [Work69Cycle](../src/Plus/Work69Cycle.lean) states the outer cycle as successor and predecessor existence, uniqueness and directed reachability. Tiles meeting the exterior at a single point are included.

## Proof map

All module stems in the following table follow Plus.Work69.

| Argument | Files | Verification |
| --- | --- | --- |
| No triangular loop | Arithmetic, Delta | Integer weight of an enclosed triangle and the strict short-side bound, even with intermediate junctions |
| Locating the second component | Location, Leaf, Zones, Bays, Caps, Turn, Opposites, Budget | Path propagation through erased walls, nested reflected end regions and caps, minimum cost four |
| Five coarse regions | Weight, Monotone, Bulk, Marked, Pocket, PocketPara, PocketTrap | The heavy region survives the change of frame and is contained in one recovered region |
| Four-cycle exclusion | Orders, Squares, Wall*, Sweep*, Law*, Complete, Ring | Three parallelogram templates and five trapezoid templates, with all five weight placements tested |
| Path exclusion | Bezout, Cut*, Drop*, Reject*, Sign*, NoDouble, NoTriple, Twin, Hub | Signed identities, polynomial elimination, homogeneous residue checks and transport from the actual walls |
| Distinct boundary sites | WalkSide, WalkCorner, Arc, Four, Spokes | A tile covering a silent open arc of length 2s would have area at least s², too large already at seven pieces |
| Bounds on the network | Rank, Joined | Grow a set of interior vertices along the edges to get nonnegative cycle rank |
| Realized adjacencies | Maximal, Contact, Straight, Glide, Label, Neighbors, Linked | A shared unit edge determines a unique maximal interface, and conversely. The graph is connected |
| Sectors | Sides, Inside, Diagonal, Junction | At least four neighbors for an interior tile, three to six incident tiles per junction |
| Outer cycle | Anchor, Barrier, SingleLaunch, RimLabel, RimCount, Outer, Successor, Predecessor, Boundary, Around, Round, Cycle | One mark on each outer tile. A forward-closed set is constant along the entire rim |
| Fan counts | Charges, TriCount, Fan, FanCount, Choice, Augment, Drawing | Each added pair shares only the junction. The two degree sums are 2(v+k−1) and 2(3k−r−3) |

## Two independent checks of the certificate data

The Lean proofs verify the identities and the finite tests in the kernel. [Trace69](../index/Trace69.lean) follows proof bodies within this batch and counts the row proofs used by the general extraction theorem. The trace stops at earlier imports. The [global audit](../index/AuditAll.lean) instead examines the dependencies of all declarations. [Controls69](../index/Controls69.lean) includes invalid assignments, a root at infinity, and the endpoint conventions when an arc starts at a corner.

For a second calculation run `python3 -B audit/network69.py` from the verification directory. It reads the actual Lean sources. Its ring calculation reuses the earlier polynomial audit and the list of 13 square rows. It re-expands the signed inequalities for the remaining rows, recomputes the 21 projected polynomials by exact interpolation checks and tests the supplied factors. The path calculation uses a separate sparse polynomial implementation with integer coefficients. It builds the signed areas and checks positivity certificates using the stated linear signs. It enumerates compositions directly and matches the residual branches with the filenames. It checks every elimination identity and factorization, including the exceptional case c=0. The script checks the algebra on the supplied geometric domains. The proof that these domains suffice is in Lean.

| Data | Assignments | First exclusions | Terminal check |
| --- | ---: | ---: | ---: |
| Ring | 405 | 65 square, 319 sign | 21 projections |
| Double Y | 224 | 204 sign | 20 eliminations |
| Bent path | 560 | 518 sign | 42 eliminations |

See [the calculation](../logs/network69.log) and [proof trace](../logs/trace69.log). The 62 algebraic path certificates have no one-to-one correspondence with the 62 order-five systems in the earlier program.

## Remaining implications

Study 01 uses junction maps. Study 02 uses disk recursion on the contact graph. The new results provide constraints for either route. They do not assert an embedding equivalence, an exhaustive list of maps, coverage by the permitted direction and length parameters, or the arithmetic exclusions for all remaining candidates.

In particular, the earlier order-five check is no longer needed to exclude disconnected nine-piece dissections. The connected computation in [SIDE-504.md](SIDE-504.md) retains 42 records from 8,771,834 systems. Establishing [the terminal coverage hypothesis](CONTACT-ORDERS.md) requires further work. No new assumption was added to the conditional classification. See [the exact theorem types](../index/Claims.txt) and [outstanding items](../index/outstanding-zh.csv).
