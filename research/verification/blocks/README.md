# Smaller systems for seven and eight tiles

The [next layer](../seven/README.md) proves all 160 pending seven-tile entries in the kernel and reduces the eight-tile list to 6,126 entries. The figures below refer to edition 3980.

Private verification edition 3980. This layer advances Study 01.01 in the triangular lattice model. The [supplement](Study01-Subsystems.pdf) and its [source](Study01-Subsystems.tex) include the proof of the reduction and two concrete examples. The [preceding layer](../algebra/README.md) supplies the geometry and the original arithmetic archive.

## Main result and limits

[ResidualTask.lean](ResidualTask.lean) contains `Pack104.minimum`. For external databases `B` and `C`, it takes four hypotheses.

| Hypothesis | Obligation |
| --- | --- |
| `Required Residue7.keys B` | Every returned entry at the 160 listed positions excludes its specified rational solutions. |
| `Required Residue8.keys C` | The same condition at 7,687 other positions. |
| `Check102.Seven (forSeven B)` | The complete geometric test for the 18 representatives at seven tiles. |
| `Check102.Eight (forEight C)` | The complete geometric test for the 180 representatives at eight tiles. |

The conclusion is a minimum of nine and constructions at every positive multiple of 504 or 4788. The distinction between a side admitting a construction and the smallest such side matters. This implication does not settle the side classification in 02.01.

The four hypotheses are open in the kernel. The compiled check passes with the reduced banks. The earlier unconditional kernel bounds remain seven through nine. The theorem `Pack104.pointwise` accepts an alternative geometric proof that can skip 65 individual tables already ruled out. The old proof format works through `Pack104.original`. With an unchanged lookup use `Pack104.unchangedBank`, which requires a matching entry or a separate proof for every returned value.

## What was counted

Each key is a zero-based position in [systems.xz](../algebra/systems.xz). A single geometric table can require multiple leaf visits. Several visits may refer to the same key. The input file includes some systems absent from both covers.

| Class | In the certified bank | Requested | Unused |
| --- | ---: | ---: | ---: |
| Univariate | 1,005 | 993 | 12 |
| Strict positivity | 22 | 15 | 7 |
| Matrix | 7,506 | 7,505 | 1 |
| Total | 8,533 | 8,513 | 20 |

| Quantity | Seven | Eight | Total |
| --- | ---: | ---: | ---: |
| Distinct requested keys | 1,304 | 15,056 | 16,360 |
| Requested keys with a proof | 1,144 | 7,369 | 8,513 |
| Remaining matrix keys | 160 | 7,687 | 7,847 |
| Visits to a proved key | 4,059 | 16,773 | 20,832 |
| All leaf visits | 4,459 | 36,893 | 41,352 |
| Every leaf has a proved key | 4,002 | 16,252 | 20,254 |
| Some but not all leaves have a proved key | 0 | 94 | 94 |
| Tables using area equations | 4,388 | 35,993 | 40,381 |

[KeySet.lean](KeySet.lean) verifies each list's length, distinctness and pointwise equivalence to a natural number bit mask. Every merge checks disjointness. [ExactKeys.lean](ExactKeys.lean) verifies that the keys classified as known and the two residual lists exhaust the stated request masks. The exported theorem `exactBank` proves equivalence of the arithmetic requirements before and after removing the proved positions. The masks are tied to the external trace files by the separate [inventory](check.py). The kernel propositions themselves concern explicit lists.

At seven tiles the [smaller bank](SevenBook.lean) contains 5,262 records and omits the eight-tile five-variable families. At eight tiles the [full bank](FullRecords.lean) contains 8,533 records. The required addresses are [Known7](Known7.lean), [Residue7](Residue7.lean), [Known8](Known8.lean) and [Residue8](Residue8.lean). The [unused list](ExtraRecords.lean) accounts for the other 20 certificates.

## Proof structure

1. [DigitBound.lean](DigitBound.lean) proves the signed coefficient argument. A zero integer with every digit strictly smaller in absolute value than the base has all zero digits. [ColumnWord.lean](ColumnWord.lean) checks the proposed monomial dictionary by decoding the chosen slot. A failed lookup contributes a bound at least as large as the base before scaling.
2. [CachedRows.lean](CachedRows.lean) verifies shifted rows and their linear combinations. [PackedHorner.lean](PackedHorner.lean) proves the identities for a polynomial evaluated along a projected form. The final numerator must be empty and each denominator nonzero. The modular tests and the strict linear factors use [PrimeProducts.lean](../algebra/PrimeProducts.lean). The plan generator supplies data only.
3. [Substitute.lean](Substitute.lean) checks the exact pullback from an infeasible system. [Squares.lean](Squares.lean) handles 101 square identities separately. The 3, 55 and 674 other base systems use respectively 46, 741 and 2,398 substitution instances. [WorkedTriple.lean](WorkedTriple.lean) gives a second proof for [one three-variable system](Pattern3x000.lean), including the factorization of the stored degree-six polynomial. Its 33 substitutions reach 390 records, already counted above.
4. [FillRows.lean](FillRows.lean) restores the unused rows and their order. In 3,432 cases one exchanges the omitted area equation by replacing a row with the negative sum of the rows. [Archive.lean](Archive.lean) transfers the proof to each completed record. [StrictEntries.lean](StrictEntries.lean) and [UnaryEntries.lean](UnaryEntries.lean) include all entries of those two types.
5. [TraceSafety.lean](TraceSafety.lean), [BlockSafety.lean](BlockSafety.lean) and [LookupSafe.lean](LookupSafe.lean) allow different proofs of infeasibility behind the same geometric lookup. Every accepted leaf still needs a returned entry, exact equations and any required strict inequality. Missing entries cannot certify a leaf. [SignedTables.lean](SignedTables.lean) adds 30 literal geometric proofs to the earlier 35. The [31 strict cases](positives.txt) include one of the original 35.

## Independent comparisons

* [check.py](check.py) reconstructs all matrix rows with integer arithmetic, expands maps independently and checks the literal strict tables. It reads the original traces, compares both sets of requested positions and both residual lists, and counts leaf visits separately from tables. See [counts.log](counts.log).
* [rebuild.py](rebuild.py) rebuilds all 754 packed plans from the written equations, elimination commands and factors. Its [output](rebuilt.log) checks reproducibility. The kernel proves the proposed identities without invoking Python.
* [RunArchive.lean](RunArchive.lean) reads all 16,597 original rows and compares the 8,533 proved entries for ordered variable names, coefficient lists, strict data and projection. In the matrix entries the old instructions and factors are empty because the new proof uses a smaller system. Other entries retain the full original payload. Four valid controls and twelve deliberate faults test the checker. See [records.log](records.log).
* [replay.py](replay.py) rebuilds the two compact inputs for the compiled disk checker. Matrix payloads covered by this layer are removed. The residual entries retain their payloads. Unused outside slots are filled with empty records solely for this positional file format. A separate trace pass verifies that no leaf requests one of those slots. The 198 output lines must match [the original per-disk log](../algebra/disks.log) exactly. See [replayed.log](replayed.log). This run checks the geometry with the replacement data. It does not supply the two kernel hypotheses about whole covers.

## Preparing the remaining seven-tile cases

[pending.py](pending.py) uses the original instructions for the 160 remaining order-seven records. It constructs a separate packed plan for each of these systems. [RunSeven.lean](RunSeven.lean) reads the original entries directly and runs the new checker on the proposed plans in the Lean interpreter. All 160 passed, with 4,885 derived rows and 6,155 Horner stages. See [proposals.log](proposals.log). The proof modules do not import this driver. Every one of these keys stays on the residual list until a kernel proof has been replayed and integrated.

For example, `python3 -B pending.py 471` from this directory prints the proposed Lean source for key 471. It contains the input, the generated plan and a kernel decision procedure. Compiling a large plan may require further subdivision or a different memory limit. This command generates a candidate only. The aggregate command with no argument writes the interpreter input and is included in the reproduction script.

## Reproduction

At the root of the extracted package, the first command verifies the inventory, transcripts and checksums. The second rebuilds the proofs and runs the computational checks across all layers.

```sh
python3 -B check_index.py
bash verification/verify.sh
```

Use Lean 4.28.0, Python 3.12 without optimization and the [dependencies of the earlier layers](../algebra/README.md). The new Python checks need only the standard library. The verification chain invokes [proofs.sh](proofs.sh) with the absolute output directory containing the preceding proof objects. The new proof scripts use one Lean worker at a time and may take several hours. Some earlier signed examples need over four GiB. The complete check needs additional disk space and the preceding numerical tools.

For an inspection without rebuilding, see [the theorem index](references.csv), [module order](modules.txt), [compiler and replay transcript](proof.log), [per-file digests](builds.log), [audit source](AuditBlocks.lean) and [audit output](claims.txt). The new audit follows references through declaration bodies in this layer, checks earlier results at their use sites and inspects axiom dependencies transitively. All 870 proof modules have separate kernel replays. The two drivers and the audit are excluded from the proof source count.
