# Arithmetic exclusions for eight tiles

Study 01.01, private edition 5181. [Proof supplement](Study01-Visits.pdf) · [LaTeX source](Study01-Visits.tex) · [Theorem index](references.csv) · [Previous layer](../seven/README.md)

## What changed

Each key is a zero-based archive index. The 1,751 new keys are distinct from the old bank. They cover 6,232 visits to leaves of arithmetic trees.

| Order | Distinct requests | Proved in 4492 | Proved here in total | Left | Visits covered |
| --- | ---: | ---: | ---: | ---: | ---: |
| Seven | 1,304 | 1,304 | 1,304 | 0 | 4,459 of 4,459 |
| Eight | 15,056 | 8,930 | 10,681 | 4,375 | 27,469 of 36,893 |
| Both | 16,360 | 10,234 | 11,985 | 4,375 | 31,928 of 41,352 |

The combined bank has 12,005 entries, including twenty outside the two request lists. The smallest feasible order remains between seven and nine inclusive. The separate proof of optimal side length at order nine is still open in Study 02.01.

## Where the proofs enter

* [NewEight](NewEight.lean) assembles the new records. For 39 keys the proof works on the full ordered equations. Another 1,712 use 1,064 six-variable systems. The archive comparison verifies 1,322 affine substitutions and 1,156 row exchanges. The new proofs use the earlier adjacent-column evaluator. Only verified instances and frame reconstructions enter the bank.
* [WindowDomain](WindowDomain.lean) proves that [StillEight](StillEight.lean) is exactly the previous list minus the new keys. It also identifies the difference between the two full request lists and the domain of [CombinedRows](CombinedRows.lean). Each covered index has a witness and a proof of exclusion.
* [TicketKeys](TicketKeys.lean) proves the deletion criterion on trees, individual tickets, rows, disks and catalogs. Decoding must succeed. Both children of a sign split must pass. [MaskedSafety](MaskedSafety.lean) proves that exclusion arguments for the visited entries suffice. [RouteSafety](RouteSafety.lean) isolates the outside requests actually read on a given representative.
* [WindowTask](WindowTask.lean) gives three forms of the minimum theorem. `Filter106.minimum` uses the explicit list of 4,375 external keys. `Filter106.byGroup` uses the 35 disjoint groups. `Filter106.byTrace` asks for exclusions on the external keys of the supplied traces. All require complete geometric witnesses. A missing lookup cannot pass at a leaf. `Filter106.localDisk` shows how the external table can be discarded on a covered representative once its ticket match and index inclusion are proved.
* [RegionKeys](RegionKeys.lean) proves that the 180 masks partition the stated eight-tile request set and that the nonempty residual groups decreased from 38 to 35. The three newly covered identifiers are 84, 2 and 11. The independent reader compares each literal mask with the archived traces in basis traversal order. Establishing the full connection between the geometry and the masks in the kernel is part of the open task.

## High-frequency requests and concrete tables

The 214 most frequently visited keys on the old waiting list are exactly the former gap of representative 84. For its 6,706 area tables the number with complete arithmetic support increased from 3,724 to 6,706. The representative has 482 distinct keys and 6,748 visits. All 214 keys now have kernel proofs. Of these, 212 appear alone in fourteen tables apiece. The final two always occur together in fourteen more tables.

[Swift005](Swift005.lean) proves the exclusions for 10807 and 10808. [Matched000](Matched000.lean) through [Matched013](Matched013.lean) verify both geometry and arithmetic for the fourteen tables listed in [matched.txt](matched.txt). [MatchedRows](MatchedRows.lean) proves that their ordered leaf lists are all exactly the same pair. It combines these tables with the earlier 65, proves distinctness of all 79 direction tables and uses them in the pointwise reduction. [WindowControls](WindowControls.lean) checks the two degree-thirteen residue vectors, rejects either single deletion on the first trace, and checks the decoding failure case.

## Counts and reproduction

| Eight-tile area tickets | All | Retained after deleting outside entries |
| --- | ---: | ---: |
| With arithmetic leaves | 35,993 | 26,762 |
| Without arithmetic leaves | 4 | 4 |
| Total | 35,997 | 26,766 |

[regions.csv](regions.csv) counts every area ticket, including those four on representative 136. The 35 unresolved groups contain 4,375 keys, each used at most four times. [pending.csv](pending.csv) ranks them by the number of tables for which they are the only missing key. Among the 9,231 incompletely supported tables, 9,115 lack one key, 77 lack two, one lacks three and 38 lack four.

From the unpacked package root, with Python 3 and assertions enabled, run

```sh
python3 -B verification/eight/check.py | diff -u verification/eight/counts.log -
python3 -B verification/eight/rebuild_plans.py | diff -u verification/eight/rebuilt.log -
```

The first comparison expands substitutions, reconstructs the ordered systems and checks all key sets, the selected literal tables, the group masks and the routing statistics. The second reconstructs all 1,103 plans from their algebraic data. Neither program is imported by the proofs.

For the complete replay use `bash verification/verify.sh` after setting up the toolchain in [the project notes](../README.md). [proofs.sh](proofs.sh) follows the seven-tile layer. The proof modules are compiled with Lean 4.28.0 and replayed with leanchecker. [AuditEight](AuditEight.lean) checks 3,469 named declarations and 1,875 paths through proof bodies. [WindowArchive](WindowArchive.lean) reads all 16,597 archive rows, comparing the live fields of every saved entry and the seven-tile table. See [claims.txt](claims.txt), [proof.log](proof.log), [builds.log](builds.log), [records.log](records.log) and [regression.log](regression.log).

The algebra workflow builds [RunWindow](RunWindow.lean). [replay.py](replay.py) compares the full output on 198 representatives and 525,819 direction tables with the reference run, then checks the restricted results for the area tickets. It verifies the per-representative totals against the independent reader. These executable checks are recorded in [replayed.log](replayed.log). They do not discharge either complete catalog in Lean.
