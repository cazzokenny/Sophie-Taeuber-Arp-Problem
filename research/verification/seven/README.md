# All arithmetic requests for seven tiles

Edition 5181 extends the arithmetic proof in [the next layer](../eight/README.md). The outstanding list for eight tiles has fallen from 6,126 to 4,375 entries. The remainder of this page describes edition 4492.

Study 01.01, private edition 4492. [Mathematical supplement](Study01-Seven.pdf) · [Full statement index](../index/statements.csv) · [New theorem index](references.csv)

## Scope of the proof

The figures refer to the fixed lists in [the previous layer](../blocks/README.md). An index is the zero-based position of a system in the common archive. The same index may occur at many leaves.

| Tiles | Distinct requests | Proved in 3980 | Added here | Still required | Visits covered |
| --- | ---: | ---: | ---: | ---: | ---: |
| Seven | 1,304 | 1,144 | 160 | 0 | 4,459 of 4,459 |
| Eight | 15,056 | 7,369 | 1,561 | 6,126 | 21,237 of 36,893 |
| Both | 16,360 | 8,513 | 1,721 | 6,126 | 25,696 of 41,352 |

* [SevenFixed](SevenFixed.lean) defines the fixed seven-tile table. `Close105.covers7` supplies an actual entry at every requested index and proves the absence of a rational solution. An implication conditional on lookup success would be insufficient for this statement. The table contains 5,422 records because earlier certified groups are reused as a whole.
* [ExactDomain](ExactDomain.lean) proves that the [list of 6,126 indices](Remaining8.lean) is exactly the set of requests absent from the combined table. There are 10,254 certified records, including 20 outside both request lists. The counts use disjoint unions and a bit test for each natural number.
* [FixedTask](FixedTask.lean) proves `Close105.exactBank` for the safety condition on returned records. The external table for eight tiles must still supply the entries used by the geometric check. The minimum theorem requires safety on the residual list and successful geometric checks for each of the two orders. The seven-tile theorem alone needs just the seven-tile geometric check.

The unconditional interval for the least number of tiles is still 7 through 9. The construction with nine tiles at side 504 is available. Minimality of that side is a separate question in Study 02.01.

## Arithmetic proofs

[ChainColumn](ChainColumn.lean) and [ChainHorner](ChainHorner.lean) verify a shared representation for multiplication by the projection variable. The dictionary includes the shifted monomials used in the calculation. Each Horner step is justified by an identity of polynomials. [CheckRefinement](CheckRefinement.lean) proves that the evaluator using separate positive and negative natural numbers gives the same result as the checked computation. Every plan is submitted to a proved checker in Lean. The search order and the estimated cost of an elimination have no role in soundness.

The seven-tile list uses the previous checker 66 times and the new one 94 times. For eight tiles, 550 five-variable systems give 971 records, and 160 six-variable systems give 499 records. The transfer checks 1,084 affine substitutions and the equations that were used. A further 77 frequent records account for 1,078 visits. Fourteen more records are proved directly.

[TwoMethods](TwoMethods.lean) supplies a second proof of twelve of those fourteen, counted once. One extra elimination removes an extraneous linear factor and yields a degree-ten polynomial with no root modulo 23 and leading coefficient nonzero modulo 23. For the remaining two records, [CutWitnesses](CutWitnesses.lean) checks rational points satisfying exactly the five selected rows. Those rows alone cannot exclude a solution. The full systems are certified separately.

## The eight-tile list by table

[pending.csv](pending.csv) is a reproducible ordering of the 6,126 missing keys, computed by the trace reader. All of these archive systems have seven variables and seven original equations. The first column gives the zero-based archive index. The next three give occurrences, distinct tables, and tables where this index is the only missing key. The last two columns give dimensions. Rows are ordered by decreasing single-key table count, then by decreasing visits and increasing index.

| Missing distinct keys per table | Eight-tile tables using arithmetic |
| ---: | ---: |
| 0 | 20,622 |
| 1 | 15,204 |
| 2 | 108 |
| 4 | 59 |

The first 212 rows each give the only missing key for 14 tables. Those sets of tables are disjoint and total 2,968. A further two keys with 14 visits occur only in tables with other missing keys. This ranking describes the usefulness of obtaining a certificate, without predicting its difficulty or changing the number of individual geometric proofs.

## Verification and reproduction

From the root of the unpacked package the following two comparisons require only Python 3 with the standard library and assertions enabled.

```sh
python3 -B verification/seven/check.py | diff -u verification/seven/counts.log -
python3 -B verification/seven/propose.py | diff -u verification/seven/rebuilt.log -
```

The first script reads the archive and both traces independently of Lean, expands the substitutions and compares the lists, multiplicities and masks. The second reconstructs all 962 plans from their inputs, including the extra five-variable proof. Neither script is used as a logical premise.

For a full rebuild, follow [the toolchain notes](../README.md) and run `bash verification/verify.sh` from the package root. It runs prior layers first. [proofs.sh](proofs.sh) uses their output directory and Lean 4.28.0. It compiles the 512 proof modules in [import order](modules.txt) and replays each with `leanchecker --verbose`. [builds.log](builds.log) records hashes from the original run. The replay compares the [transcript](proof.log), so local binary hashes need not match. Proof modules contain 57,758 lines including witness data. The drivers and audit are excluded from that count.

[AuditSeven](AuditSeven.lean) inspects declarations and dependencies, traces 1,317 paths through proof bodies and checks the types and axioms of 2,236 named results. See [claims.txt](claims.txt). [RunControls](RunControls.lean) accepts one valid input and rejects nine mutations. [RunLookups](RunLookups.lean) compares the short table with the full table, then reads all 16,597 archive rows. It checks ordered variables, equations, strict tests and projections. For reduced matrix entries, earlier elimination instructions and factors are omitted. Results are in [records.log](records.log).

[replay.py](replay.py) runs inside the earlier disk workflow using the compiled Lean driver, routes and traces. It compares each output with the existing transcript, for 18 seven-tile and 180 eight-tile blocks. The seven-tile run requires no external arithmetic record. Eight tiles still use the old payloads for the remaining 6,126 keys. See [replayed.log](replayed.log). This execution checks 525,819 direction tables. The separate individual geometric proofs still cover 65 tables. Establishing the full geometric correspondence in the kernel remains open for both orders.
