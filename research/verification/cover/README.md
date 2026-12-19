# Disk coverage and contact rigidity

The [arithmetic supplement](../algebra/README.md) now provides a full compiled check for the seven- and eight-tile covers together with kernel proofs for the reduction, selected tables and all unary entries. This page records the state before that check.

Studies 01 and 02, private review edition 3031. The [eight-page supplement](Study01-02-Cover.pdf) and its [source](Study01-02-Cover.tex) give the argument. Start with [Reduction.lean](Reduction.lean) for the exact statements. [references.csv](references.csv) locates the named results. [claims.txt](claims.txt) records the dependency and axiom checks.

## What the reduction proves

* The numbered disk searches at orders seven and eight are covered by literal lists of 25 and 286 oriented records. See [AtlasSeven](AtlasSeven.lean) and [AtlasEight](AtlasEight.lean). The numbered records retain multiplicities.
* [RimGroup](RimGroup.lean), [CyclicKey](CyclicKey.lean), [OrbitKey](OrbitKey.lean) and [ExactlyOnce](ExactlyOnce.lean) implement cyclic shifts of the rim and permutations of the other labels. The comparison of the lists of cyclic words preserves repeated junctions. The total choice procedure can use a representative computed from the search itself when the proposals miss a class.
* [BoundaryUnits](BoundaryUnits.lean), [SharedLength](SharedLength.lean) and [SupportRigidity](SupportRigidity.lean) pair the unit edges on both sides of each contact, including sides split between neighbors. The mixed-area equality case forces translations. [NoMotion](NoMotion.lean) applies this to a single frame symmetry acting on the full table. Moving a label would give two congruent pieces.
* [MirrorSites](MirrorSites.lean), [MirrorWords](MirrorWords.lean) and [MirrorSearch](MirrorSearch.lean) reflect the geometric dissection and reconstruct the junction words. See the final reductions for [seven](BasisSeven.lean), [eight](BasisEight.lean) and [nine](BasisNine.lean). The first two use explicit lists of lengths 18 and 180. At nine the cover theorem works independently of the completeness of the proposed list. The numbers 2,384 before reflection and 1,333 after it are executable counts.
* [Stabilizer7](Stabilizer7.lean), [Stabilizer8](Stabilizer8.lean) and [Stabilizer9](Stabilizer9.lean) check 115, 268 and 20 symmetry witnesses. Of the 268 at eight, 21 lie on disks removed by the reflection step. [ShortLedger](ShortLedger.lean) verifies that 20 of the 92 distinct terminal tables retained at nine are eliminated by symmetry. The other 72 have verified terminal matches. A match alone does not establish realizability.

## What remains

The statements `Checks96.Seven` and `Checks96.Eight` require exclusions for every remaining direction table at every positive integral side. The theorem `Checks96.minimum` takes both as hypotheses. The statement `Checks96.Nine` requires bounded certificates, a symmetry obstruction or a terminal match for every remaining table in its search. The theorem `Checks96.classification` takes this as a hypothesis. Neither main statement is closed in this edition.

[counts.log](counts.log) combines the reflected disk selection with earlier arithmetic logs and the symmetry checks. There are 4,388 and 36,019 residual tables at seven and eight in this program tally. At nine the 72 terminal matches are accounted for. The direct and interval columns still need exhaustive coverage in Lean. The counts refer to search records, not geometric solutions.

## Reproduction

Run the following from the verification directory. The first pair needs only the saved inputs and Python. The second check derives the symmetry data again.

```sh
python3 -B cover/check.py | diff -u cover/counts.log -
python3 -B cover/check.py --derive | diff -u cover/derived.log -
```

After the core library has been built as described in the [verification instructions](../README.md), the next commands respectively replay the proof layers, recompute the key census and compare the traversal orders, or run the full project checks.

```sh
bash disks/check.sh --proofs
(cd src && lake env bash ../cover/runKeys.sh)
bash verify.sh
```

[modules.txt](modules.txt) specifies the proof replay order. [keys.log](keys.log) records the compiled key search. [positions.log](positions.log) gives both traversal positions and the direction code for each of the 403 witnesses. The historical and Lean positions differ in 382 rows. The positional comparison uses the full codes. [derived.log](derived.log) records the independent symmetry count. The executable checks provide reproducibility for the census and do not enter the proofs as axioms.
