# Additional Lean proofs for Study 01

The full, integrated verification snapshot in [verification](../verification/) has 5,181 proof modules. This directory contains **425 additional modules** compiled with Lean 4.28.0 and individually replayed with leanchecker. Their sources, build hashes and saved replay output are separate from that snapshot. The publication checks compared the original sources, object hashes and transcripts. A clean rebuild of the combined edition has not been performed.

## Which conclusions follow?

* **395 arithmetic modules** give 679 distinct eight-piece archive indices that the integrated snapshot still listed as pending. There are 603 six-variable cores and 15 seven-variable cores. Substitutions let one core serve multiple systems. The [archive-to-module map](proved.csv) lists the individual proofs. The [remaining list](remaining.txt) contains 3,696 indices. In total the individual proofs cover 11,360 of 15,056 eight-piece requests, and the previous bank covered all 1,304 seven-piece requests. This inventory comparison is performed outside Lean.
* **28 geometric modules** include a proof of every branch for seven-piece representative 27, covering 152 direction tables. They also settle eight-piece representatives 118, 181, 198–203 and 213. Only 203 has surviving direction tables, four of them. The other eight have empty lists. For representatives 204 and 205 only some branches have proofs. Neither representative is counted as closed.
* **Two supporting modules** establish general counting identities and a list census. [BranchTotals.lean](BranchTotals.lean) proves identities for branch lengths. [Left107.lean](Left107.lean) checks the size and mask of a proposed list of 3,140 indices. Its theorem only concerns the list itself. It does not prove that the complementary systems have been excluded. The outstanding count remains **3,696**.

The new individual theorems have yet to be integrated into the general minimum-count theorem. The full geometric coverage and certificate-matching arguments for seven and eight pieces remain open in Lean. This supplement does not change the 87 fully matched entries in the [122-item index](../verification/index/statements.csv).

## Reproduce

From this directory, run `python3 -B check.py` for the source and arithmetic cross-check. It checks the 425 recorded source and log digests, reconstructs the elimination plans, applies the substitutions and compares the result to the original systems. This requires Python 3.12 with assertions enabled.

For a new kernel replay use `bash replay.sh` with the pinned toolchain. It builds the required Plus modules and the thirty earlier dependencies in [deps.txt](deps.txt), then compiles each entry in [modules.txt](modules.txt), runs leanchecker and compares the output with [proof.log](proof.log). Allow substantial time and memory. [builds.csv](builds.csv) records the original object hashes for provenance. The replay compares the textual transcript, since object files can differ across installations.
