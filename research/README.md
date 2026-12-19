# Perfect partitions of regular hexagons

[39 papers](papers/README.md) · [Collected edition](papers/Hexagon-Studies.pdf) · [Statement index](verification/index/statements.csv) · [Lean source inventory](lean-modules.csv) · [Additional proofs](supplement/README.md)

A perfect partition divides a regular triangular-lattice hexagon into convex polyiamonds of equal area. No two pieces may be congruent, even after reflection. The papers present mathematical arguments, constructions and computer-assisted exclusions. They are research drafts for review.

## Which results can I check?

| Result | Evidence in this edition |
| --- | --- |
| [Minimum number of pieces](papers/01.pdf) | The paper gives a computer-assisted proof of nine. The unconditional Lean bounds are **7 ≤ m ≤ 9**. A proof in Lean that the search covers every seven- and eight-piece partition is still missing. |
| [Minimum side length for nine pieces](papers/02.pdf) | The paper gives 504 and classifies twelve layouts. Lean checks twelve distinct examples at 504. The full lower bound and completeness of the classification still depend on search coverage. |
| [Large counts coprime to six](papers/07.pdf) | Study 07 gives a construction for every count at least 73 coprime to six. Its indexed statement has a formal proof. The paper identifies the external square tiling used in the argument. |

The [index](verification/index/statements.csv) groups the manuscripts into **122 entries**. It records 87 as proved, 34 as partial and one as a conditional count. All indexed entries are proved for Studies 03–07, 09, 10, 13, 18–20, 24, 26 and 29–31. A single entry can cover several statements. The index does not measure every sentence in a paper or establish an independent peer review.

## What is included?

| Directory | Contents |
| --- | --- |
| [papers](papers/) | 39 separate manuscripts and the 292-page collected edition. Studies 11 and 12 are the two supplements to Volume I. |
| [revision](revision/) and [companion](companion/) | LaTeX sources, figures, earlier proof packages and a [map to earlier reports](companion/source-map.csv). |
| [verification](verification/) | The integrated record of 5,181 Lean proof modules, with the checks, enumeration data, and replay transcripts. |
| [supplement](supplement/) | 425 further modules individually compiled and replayed, including 679 additional eight-piece arithmetic exclusions. |
| [data](data/) | Two checked parts of a compressed trace file, restored by the first command below. |

The [inventory](lean-modules.csv) lists 5,606 proof modules by source path and SHA-256 digest, with 593,448 lines including generated data. The number of modules is not a theorem count. Auxiliary readers, audit drivers and historical copies are outside this count.

The arithmetic proofs cover **1,304 of 1,304** seven-piece requests and **11,360 of 15,056** eight-piece requests. The [3,696 outstanding indices](supplement/remaining.txt) remain open in this inventory. Matching the supplementary proofs to the original arithmetic systems uses a separate Python check. The full geometric coverage and the connection to the general minimum theorem remain unfinished.

## Check a download

From the repository root, use Python 3.12 with assertions enabled. The first command in the research directory restores the eight-piece trace file, checks the hashes, and compares the index with the saved proof logs. The second checks the supplementary proofs against the arithmetic archive. These commands do not compile Lean.

```sh
cd research
python3 -B check_index.py
python3 -B supplement/check.py
```

For a fresh replay, use the pinned [Lean 4.28.0 toolchain](verification/src/lean-toolchain) and follow the [verification notes](verification/README.md) and [supplement instructions](supplement/README.md). The full computation takes substantial time and memory. Run the following from the same directory after the checks above.

```sh
bash verification/verify.sh
bash supplement/replay.sh
```

The integrated and supplementary proofs were checked in separate runs. The public packaging checks use the saved records. No single clean build of all 5,606 modules is claimed.

## Credits and versions

CazzoKenny directed the investigation, set the research questions and proposed the side length 504 for study. GPT-6.3 Astra contributed mathematical arguments, constructions, programs, formal proofs and drafts. GPT-6.2 Sol contributed ideas and reading assistance. The [collected edition](papers/Hexagon-Studies.pdf) describes these contributions and credits external work study by study.

Some dated documents retain the word “private” from earlier stages of the project. Their counts describe those stages. This edition uses the public GitHub handle throughout and updates the affected document checksums. The [document checksum table](publication-checksums.csv) links the original verification log to the public files whose credits or document references changed. The proof sources retain their checked contents. The [repository home](../README.md) links to the original releases.
