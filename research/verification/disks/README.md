# A complete labelled search for orders seven to nine

[English proof supplement](Study01-02-Disks.pdf) · [TeX](Study01-02-Disks.tex) · [Named lemmas](references.csv) · [Types and axiom dependencies](claims.txt)

For each triangular-lattice perfect dissection into seven, eight or nine pieces, **Rebuild77.actual** constructs a numbered disk that occurs in the executable search. For any choice of the junction order and the anchor, the direction generator produces a matching table. It admits integer positions satisfying the stated necessary tests. Decoding them recovers the original pieces up to one common frame change and a permutation. The side can be any positive integer.

This implication goes from a geometric solution to a search result. The program can return extra tables. For the statements about the minimum number of tiles and the minimum side the outstanding step is to rule out, or match, the tables satisfying the remaining constraints.

## Update in edition 2843

[Linear and junction supplement](../linear/README.md) adds the five-junction bound, a separate rim restriction and exact arithmetic checkers. The directional argument now uses a `Marking` for the physical incidence data. Membership of a numbered chart in the disk list is recorded separately, so a transported chart can be used without re-enumerating the labels. The two edited files are Directions and SearchCompleteness. The theorem Rebuild77.actual keeps its statement. The entries below describe the preceding reduction.

## Reading the proof

The first two files containing executable definitions are [Words](Words.lean) and [Patterns](Patterns.lean). Both are also compiled for the comparison. The [core](../src/Plus) and [link proof](../extension/README.md) are unchanged from the extended 2602 package.

| Source | Main declarations | Role |
| --- | --- | --- |
| [BoundaryRecursion](BoundaryRecursion.lean) | Disk71.surfaceFull, separate, peel, numbered | Eliminate an integer circulation down to a tree. Use the triangle coefficients to justify both branches of boundary recursion with their renumberings. |
| [PolygonEnumeration](PolygonEnumeration.lean) | Polygon72.coverAll, disks | Recover the actual cyclic junction words by covering the fan triangles. Establish the degree bound used to abandon branches and identify the physical contacts. |
| [Turning](Turning.lean) and [Directions](Directions.lean) | Turn73.positiveTurns, signedArc, traceBeam, realize | Count multiplicities of supporting vertices. Prove the interior and boundary turns, the signed length formula including zero exterior arcs, and the geometric restrictions on straight continuations. |
| [SearchCompleteness](SearchCompleteness.lean) | Search74.exhaustive, fastEq | Prove local menu coverage, the safety of pruning partial tables and the equivalence with the executable traversal. |
| [IntegerModel](IntegerModel.lean) | System75.verified, readRows, systems | Read back segment lengths, bounds and the rational mixed-area inequalities from the table. |
| [RecordTransfer](RecordTransfer.lean) | Transfer76.save, coverage | Transport a terminal match to the contact-order classification under renumbering, rotation and reflection. |
| [Reconstruction](Reconstruction.lean) | Rebuild77.actual, smallOrders, sufficient, nine | Recover the tight supports and give both remaining arithmetic objectives precisely. |
| [EndChecks](EndChecks.lean) | Readback.verified42, twelve | Check seven batches of six records by kernel reduction. Prove the count after the individual-piece tests. |

The [proof transcript](proof.log) covers all eleven modules. [Audit](Audit.lean) checks all their environment declarations, traces 64 selected proof dependencies, and emits the types and dependencies of the 371 named theorems and lemmas. These include auxiliary lemmas and certificate batches. The 1,277 theorem entries in Lean's census include generated declarations. The original 4,109 cross-references and the 86 entries for FaceCycles have separate ledgers.

## What is left

* **01.01** needs `∀ s, 0 < s → Rebuild77.Remaining s k (fun _ => False)` at each of 7 and 8. The side is unbounded. One can use the relaxation given by `Rebuild77.forget` wherever the weaker constraints already give a contradiction.
* **02.01** needs `Rebuild77.FinalCheck`. At the 168 positive multiples of three through 504, every table that satisfies `Possible` must match one of the supplied contact orders in the sense of `Transfer76.Matches`. This yields `ContactOrder.Coverage` and then the [existing classification](../audit/CONTACT-ORDERS.md). The reduction to this range uses the existing divisibility result and witnesses.
* For each numbered candidate one may select a convenient permutation and anchor. The existing C++ traversal also quotients by symmetries. Reusing its totals would require a certified reduction from all numbered inputs as well as the arithmetic bound and exclusion certificates. Another option is to check the labelled cases directly. The earlier nine-piece calculation discards 8,771,792 systems before the 42 terminal records. This supplement does not certify that elimination.

The last 42 records pass the coordinate reconstruction and reproduce the old individual-piece decisions, 12 retained and 30 rejected. The separate [record driver](Replay42.lean) checks menu membership for 374 junctions and rejects 42 deliberately perturbed coordinate lists. There are 378 pairs of raw and tight support vectors, one pair per piece. See [record totals](records.log).

## Computational comparisons

For all 15 pairs of order and rim size, [compare.py](compare.py) applies the historical canonicalization to the outputs of two generators and compares the complete sets. For each resulting representative, [verify_angles.py](verify_angles.py) sorts and compares the two full lists of gap and direction strings before the C++ symmetry quotient. It checks the lengths and absence of repeats. The hashes in the logs allow deterministic reruns. This test uses the original canonicalizer and the [original C++ search](../audit/original504) as references. The counts are computational evidence. The completeness proof above concerns the numbered Lean generators.

| Tiles | Lean disk outputs before removing repeats | Canonical disks | Full tables compared | C++ orbits, turn cap 4 | C++ orbits, historical cap 6 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 7 | 1,635 | 41 | 23,196 | 10,696 | 11,673 |
| 8 | 15,129 | 221 | 504,047 | 303,193 | 353,842 |
| 9 | 168,934 | 1,405 | 11,543,964 | 8,771,834 | Already used cap 4 |

[Disk sets](disks.log) · [Gap and direction tables](angles.log) · [Earlier turn setting](loose.log) · [Run summary](verification.log)

## Reproduction

From the verification directory with Lean 4.28.0, Python 3.10 or newer, the Lean C toolchain, a C++17 compiler providing g++ and standard Unix tools, run

```sh
(cd src && lake build Plus)
bash disks/check.sh --proofs
bash disks/check.sh --census
```

The first check now also replays the linear and junction supplement. It builds FaceCycles in a fresh directory, compiles and replays the eleven modules with leanchecker, and compares the proof, record and audit transcripts. The second builds the Lean and C++ executables in a temporary directory. Set ANGLE_JOBS to control the number of concurrent disk tests, four by default. Use `bash disks/check.sh --all` to run both checks and the two arithmetic censuses after the core build. The full `bash verify.sh` also runs the older verification stages.
