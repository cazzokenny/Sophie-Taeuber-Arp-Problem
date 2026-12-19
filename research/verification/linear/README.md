# Interior junctions and arithmetic exclusion

The two representative covers discussed below have since been proved. See [the geometric reduction](../cover/README.md) for the current arithmetic obligations. This file records the preceding stage.

[Proof supplement](Study01-02-Linear.pdf) · [TeX](Study01-02-Linear.tex) · [Theorem locations](references.csv) · [Types, dependency paths and axioms](claims.txt)

For the triangular-lattice problem in Studies 01 and 02, **every perfect dissection into seven, eight or nine tiles requires at least five interior junctions**. Order seven requires at least five rim tiles. If all seven are on the rim there are exactly five junctions and they are trivalent. See [NodeFloor](NodeFloor.lean) and [FourRim](FourRim.lean). All these statements are unconditional in the stated dissection model, for all positive integral sides. A rim tile may meet the frame at one point. A side contact between two tiles requires a segment of positive length.

## Proof route

| Files or declarations | Content |
| --- | --- |
| [SpokeBalance](SpokeBalance.lean), [JunctionBounds](JunctionBounds.lean), [Excess](Excess.lean) | Count signed straight continuations. Summing over three axes gives the valence correction to the spoke bound. |
| [CycleRename](CycleRename.lean), [Relabel](Relabel.lean), [RimReduction](RimReduction.lean) | A cyclic shift and an interior permutation transport the tile order, the oriented incidences and the geometric marking. Either a sector order or its mirror must be justified separately if they are inequivalent. |
| [LinearForms](LinearForms.lean), [TableBounds](TableBounds.lean), [ReadCoordinates](ReadCoordinates.lean), [MixedCuts](MixedCuts.lean), [Certificates](Certificates.lean) | Build all rows from the direction table. Check the integer weights, strict slacks, mixed-area cuts and coefficient bound at the endpoints. A side cap of zero denotes every positive side. |
| [GridProjection](GridProjection.lean), [IntervalSound](IntervalSound.lean) | For each of 168 sides a pair of projected bounds may leave no integer in a coordinate interval. All quotients are exact integer divisions. |
| [Branches](Branches.lean), [DivideSearch](DivideSearch.lean) | Split the generated directions into sublists, prove that the indices are covered, and consume the certificates. |
| [FourRim](FourRim.lean) | The 42 outputs for seven tiles with four on the rim are covered by five disks. The 1,082 tables close at all sides. |
| [NineJunctions](NineJunctions.lean) | Four nodes at order nine would force eight rim labels and a single template with alternating starts. Twelve tables close at all sides. |
| [SmallJunctions](SmallJunctions.lean) | At orders seven and eight with four nodes, the unique interior tile would force a decomposition of the directed rim into four runs. The seven representatives have 108 tables. |
| [LeafProof](LeafProof.lean), [TreeProof](TreeProof.lean) | The all-rim case with four nodes. Groups of six triangulations cover all 42 and 132 initial triangulations, then 336 and 2,880 admissible numbered outputs. The 12 and 25 representatives give 287 and 117 tables. |
| [SevenEdge](SevenEdge.lean), [SevenPair](SevenPair.lean), [K7D010](K7D010.lean) | The only unresolved table in that seven-tile batch is recovered by kernel reduction. The argument uses two decoded tile areas, the strict coordinate bounds and the earlier integer square obstruction. |
| [FilteredSearch](FilteredSearch.lean), [NodeFloor](NodeFloor.lean) | Preserve a geometric realization through the search. Obtain the five-junction and contact bounds with no arithmetic coverage hypothesis. |
| [IntervalExamples](IntervalExamples.lean), [ExtraIntervals](ExtraIntervals.lean) | Exclude each of 37 explicitly supplied joint projections and one single-pair example. The two half-tests on the selected joint example both fail. |
| [RecordLedger](RecordLedger.lean), [ExtraLedger](ExtraLedger.lean) | Check 92 and 18 explicit matches to the historical records, using a single tile permutation and frame symmetry for all required darts in each table. |

The 1,606 tables in the first four exclusion families consist of 1,605 direct contradictions and the one area argument. A word list may have multiple occurrences before cyclic identification. Counts refer to the indicated generation stages. The certificate files with names beginning in K are ordinary Lean modules. They include explicit data terms and kernel computations. Empty branches are checked too. The audit traces the dependencies of the geometric theorems through the covering lemmas and these computations.

## Two outstanding implications

For seven and eight use **Leaf89.reduce** and **Tree88.reduce**. They require a representative cover of the shortened lists and a proof of **Screening85.Small**. For each direction table either give an all-side direct certificate or prove that no positive integral side has a realization satisfying **Rebuild77.Possible**. The area comparison is an example of the latter method.

For nine use **Orbit87.nine**. It requires **Screening85.Covers 9 D** and **Screening85.Checked D Orbit87.extra** for a list of disks D. This route proves the geometric classification via contact coverage. It suffices to check every direction table of every chosen disk by a direct bounded or interval certificate, or to prove membership of the table in one of the two checked lists. The matching result alone does not assert that these lists exhaust the possibilities. The general statements 01.01 and 02.01 remain partial.

## Computational controls

The earlier [disk comparisons](../disks/README.md) supply the 15 rim and order groups. **First pass** retains all 1,667 historical representatives including those unnecessary after filtering. [census.py](census.py) checks the sorted table digests against the earlier comparison. [suggest.cpp](suggest.cpp) proposes rows and multipliers. [Stream](Stream.lean) decodes and tests them. An unproved row is retained. [census.log](census.log) and counts7.txt through counts9.txt record the results. The complete original pass was repeated with identical counts and residual lists.

**Mirror pass** uses [orient.py](orient.py) to add missing orientations. It invokes the compiled direction generator separately on each of 1,244 additional representatives. [LabelsDriver](LabelsDriver.lean) verifies the transport and first filter on every numbered entry. [maps.log](maps.log) stores the mapping digests. The inputs are deterministic and are regenerated by the driver. [second.log](second.log) and second7.txt through second9.txt give the extra counts. The all files append the added disks after the original ordered files. Disk identifiers start at zero within an order.

The left and more files list disk index, zero-based position in the unreduced traversal and gap/direction code in visitation order. Each word contributes its gap digits followed by its direction digits. The Lean table reverses the order of the rows. [bindings.py](bindings.py) reads the two residual lists at order nine and produces literal data for comparison with the ledger modules. Each line of [transports](transports.txt) or [mirrors](mirrors.txt) lists disk, table, historical record, symmetry and the nine images of the permutation.

[locate.py](locate.py) regenerates directions from the disk inputs and compares each listed table at its numeric index with the positional data. This covers the 110 record matches and 38 interval cases. The location reports are [original](positions-base.log) and [mirror](positions-mirror.log).

[profile.log](profile.log) selects exactly the representatives used after the first filter and the five-junction bound. The `four` column counts numbered inputs with four junctions after the first filter. The final column below is unresolved at orders seven and eight and matched at nine.

| Tiles | Numbered | After the first filter | With five or more nodes | Active disks | Direction tables | Retained |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 1,635 | 649 | 313 | 25 | 25,656 | 4,729 |
| 8 | 15,129 | 10,903 | 8,023 | 286 | 682,624 | 41,136 |
| 9 | 168,934 | 137,021 | 137,021 | 2,384 | 18,279,295 | 110 |

The 18,989,181 inputs across both passes include inactive representatives. These are executable comparisons. The per-table certificates for the full runs are regenerated in temporary storage. No claim of kernel coverage of the two passes follows from hashes, logs or native execution.

## Reproduction

Use Lean 4.28.0, Python 3.10 or newer, g++ with C++17 and the standard Lean C tools on Linux. The following commands start in the verification directory.

```sh
(cd src && lake build Plus)
bash disks/check.sh --proofs
```

The driver first builds FaceCycles and the disk layer, then runs [proofs.sh](proofs.sh) on [modules.txt](modules.txt), replays each module with leanchecker and checks [AuditArithmetic](AuditArithmetic.lean). Use a machine with ample memory for the larger reductions. The default is sequential. The basic disk comparison alone remains available as `bash disks/check.sh --census`.

For the proofs and both arithmetic controls run `bash disks/check.sh --all`. Set SCREEN_JOBS and MIRROR_JOBS to control independent arithmetic searches. The [original pass](runCensus.sh) and [mirror pass](runMirrors.sh) compile native executables in temporary directories. The latter expects the proof layer on LEAN_PATH. The full top-level `bash verify.sh` also includes all preceding stages. Run times and temporary disk usage vary significantly by machine.
