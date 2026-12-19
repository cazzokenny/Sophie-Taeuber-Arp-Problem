# Arithmetic exclusion for seven and eight tiles

The [smaller systems supplement](../blocks/README.md) now proves the entire strict family and many matrix entries. The older results below provide the input archive, geometry and comparison run. The verification scripts also invoke the new checks.

Private edition 3110, Study 01.01. See the [eight-page supplement](Study01-Arithmetic.pdf), its [LaTeX source](Study01-Arithmetic.tex) and [theorem index](references.csv). The order-nine bound on side length has its own task in [Reduction.lean](../cover/Reduction.lean).

## Proof boundary

[MinimumCheck.lean](MinimumCheck.lean) proves that acceptance of the bank and both complete lists of records implies the minimum of nine. It also offers a separate obligation for each disk. The final implications import the preceding two geometric covers, the six-tile exclusion and the constructions at multiples of 504 and 4788.

[Remainder.lean](Remainder.lean) gives a version with the certified unary entries removed. For any proposed database `B` the three hypotheses of `Unary103.minimum` are

* `Unary103.Other B` requires acceptance for each returned entry outside the checked list. A key and the complete entry must agree to reuse the proof.
* `Check102.Seven B` requires an accepted block of tickets on each of the 18 seven-tile disks.
* `Check102.Eight B` requires an accepted block on each of the 180 eight-tile disks.

An alternative, `Unary103.pointwise`, also permits discharging 35 literal tables immediately. The bank can be restricted to referenced keys. The compiled Lean checks below succeeded for both orders. The saved output does not supply kernel terms for these three hypotheses. The minimum theorem remains partial. Neither this edition nor the preceding edition claims that the smaller side-length classification has been completed.

## Kernel results

* [SparseArea.lean](SparseArea.lean) through [ReadSystem.lean](ReadSystem.lean) verify consequences over rational points. The proof allows incomplete sets of reducing rows. Horner evaluation carries a denominator whose nonvanishing is proved. [DirectionsMod.lean](DirectionsMod.lean) tests all projective directions, including the direction at infinity, and verifies primality. A linear factor with a positivity requirement is allowed only on its proven domain.
* [ProjectChart.lean](ProjectChart.lean) verifies the matrix identities recovering all coordinates from selected projections and contact equations. [SignTree.lean](SignTree.lean) keeps equality on both sides of a free split. [AreaLink.lean](AreaLink.lean) checks the complete polynomial list and, when needed, the strict affine row. Geometric information comes from the actual table, not the map identifier.
* [TwinTest.lean](TwinTest.lean) uses two inequalities per coordinate to fix the normalized geometry and tests congruence under a dihedral action. [TwinsDone.lean](TwinsDone.lean) and [Endpoints.lean](Endpoints.lean) assemble the 22 equality cases, four extra cuts and nine nonlinear examples. The 35 tables are distinct.
* [UnaryBlock.lean](UnaryBlock.lean) proves that selecting one decisive row is independent of the surrounding rows. The four UnaryRows files encode all 996 such entries, using 31 distinct cores. The other nine unary entries have individual instruction sequences in Elim00 through Elim08. [UnaryBank.lean](UnaryBank.lean) proves length 1,005, unique keys and impossibility for every returned entry. The inventory decompresses each packed row and compares all data to the bank.
* [WholeDisk.lean](WholeDisk.lean) pairs each actual table with exactly one ticket. A linear ticket must verify. A stored ticket must be in the applicable symmetry or literal exclusion list. An area ticket must verify a complete tree. Either length mismatch causes rejection.

[Proof output](proof.log), [per-module hashes](builds.log), [audit source](AuditArea.lean) and [audit output](claims.txt) cover 79 new proof modules and 221 named results. The driver programs and audit are excluded from that module count. The audit follows 144 paths through declaration bodies. The environment contains 1,383 new declarations, including 649 theorem entries after elaboration. Only propext, Classical.choice and Quot.sound occur as axioms.

## Program data and checks

The [inventory](counts.log) distinguishes tables from leaf visits and distinct bank entries. Of 525,819 tables, 485,050 close immediately. Among 40,769 residual tables, 362 close by symmetry. On the shortened lists 247 of the 268 eight-tile symmetry records are used. The other 21 refer to disks omitted after reflection. Only one residual table keeps its historical ordinal.

The residual 40,407 tables comprise 22 equality cases checked individually in Lean, 4 additional cuts and 40,381 nonlinear tables. The latter give 41,352 leaf visits after 971 splits. They use 15,352 matrix entries, 993 unary entries and 15 positivity entries. The entire archived bank of 16,597 passed, including 237 outside the reduced search.

* `systems.xz` is a UTF-8 line file. The zero-based line number is the key. Two informational tokens give a historical label and class. The remaining integers are read by `Sparse97.parseEntry`. Each row stores the permutation, area coefficients, optional strict row, instruction pairs and factors. The variables are followed by a constant coordinate of one.
* `traces7.xz` and `traces8.xz` begin each line with order, rim size, disk, historical ordinal, direction code and map number. The remaining integers go to `Chart99.decodeTrace`. The four extra cuts are included in these files. `fixed.txt` lists the 26 literal records in the order of Strict00 through Strict25.
* `order7.xz` and `order8.xz` give disk, old ordinal, Lean ordinal and full code. [direct.py](direct.py) checks actual disk literals, re-enumerates and remaps by code. [route.py](route.py) uses those codes to order the remaining tickets. [check.py](check.py) independently walks the traces, compares the stored symmetry and proof literals, and verifies the disjoint disposition against the residual streams.
* [RunSystems.lean](RunSystems.lean) checks the exact integer identities. [RunCharts.lean](RunCharts.lean) checks the geometric links. [RunDisk.lean](RunDisk.lean) independently recomputes the direction list inside `catalogOK` for each singleton disk. The [recorded output](disks.log) gives PASS, order, rim size, disk, total, direct, stored and area-tree counts. Stored combines symmetry with equality here. Area trees include the four extra cuts. See [compiled checks](executed.log) and [linear checks](direct.log).
* The six inputs in `bad.txt` deliberately spoil three types of certificates. The driver must reject all six. Hashes and reported counts support reproducibility and are never used to prove an arithmetic equality.

## Reproduction

Run commands from the extracted archive root. Use Python 3.12 without optimization. The inventory and source checks use only the Python standard library.

```sh
python3 -B check_index.py
bash verification/verify.sh
```

The second command invokes earlier checks as well. It requires Lean 4.28.0, the dependencies listed for the preceding layers, a C++17 compiler, a POSIX shell with Bash and xz. For the new compiled pass alone, after the Lake project in verification/src has been built, use

```sh
(cd verification/src && lake env bash ../algebra/run.sh)
```

The compiler reads the project's generated C for the imported modules. The build helper handles Lake's package prefix for the initializer of Plus.Work69Final. It never imports a result from the numerical generator as a theorem. The default is four algebra workers and two concurrent linear batches. Set AREA_JOBS or DIRECT_JOBS to reduce parallelism. The new runs use substantial time and temporary storage. A single kernel replay of the signed example can need over four GiB.

## Optional historical reconstruction

The original private archive is only needed to regenerate the hints. Its SHA-256 is `57c88d3ca248e1fedabd2ccbacb66dabf699fd2b67f0a7ae1af7c4c633fc9a75`. The [historical log](original.log) records 366,205 canonical maps at orders five to eight and 25 rational tuples excluded in 22 exceptional systems. The archive's data, the Lean bank and the reduced direction search have different index sets.

```sh
bash verification/algebra/generator/redrive.sh /path/to/Minimum-Nine-proof.zip
```

This optional command uses NumPy, SymPy, GMP with its C++ wrapper, OpenMP and the original archive. It extracts a fresh copy into temporary storage. The included drivers adapt the original geometry and elimination replay. They reconstruct the consequences, compare all bank entries and direction traces byte for byte, and check the equality tapes. The fast generator reconstructs integer coefficients from modular computations. The exact Lean checker verifies each proposal independently. No numerical approximation in the hint generator is a proof premise.
