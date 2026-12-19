# Perfect partitions of regular hexagons

[**Browse the 39 papers**](./research/papers/) · [**Read both volumes**](./research/papers/Hexagon-Studies.pdf) · [Download the repository](https://github.com/cazzokenny/Sophie-Taeuber-Arp-Problem/archive/refs/heads/main.zip)

How few convex pieces can tile a regular hexagon if all have the same area and every shape is different? The sides of each piece must follow the lines of the triangular lattice. Reflected copies count as the same shape.

[Study 01](./research/papers/01.pdf) reports a minimum of **nine pieces**. [Study 02](./research/papers/02.pdf) reports a minimum side length of **504** for nine pieces, with **twelve** layouts up to symmetries of the hexagon. Both minimum claims use computer-assisted lower bounds. The Lean results establish the unconditional bounds **7 ≤ m ≤ 9** and verify the twelve examples at 504. Formal proofs of the full search coverage for the two minima remain incomplete.

[![Six regions and a nine-piece layout at side 504](./figures/Side-504.png)](./research/papers/02.pdf)

At side 504 three pieces stay fixed. Three other regions can each be split into two equal-area pieces. The choices give 2 × 2 × 3 = 12 layouts, illustrated on page 9 of Study 02.

## Reading the collection

| Question | Starting point |
| --- | --- |
| Which counts can be achieved? | [03 · A quadratic family](./research/papers/03.pdf) and [04 · Additional counts](./research/papers/04.pdf) |
| Can the count be prime? | [07 · Every count at least 73 coprime to six](./research/papers/07.pdf), using the external square tiling credited to platers and contributors |
| What connects the geometry to algebra? | [08 · Perimeters and total reality](./research/papers/08.pdf) and [24 · Widths and Hermitian forms](./research/papers/24.pdf) |
| Where do the hypotheses matter? | [13 · Prescribed orientations](./research/papers/13.pdf), [35 · Conditional scale estimates](./research/papers/35.pdf) and [38 · Receiver geometry](./research/papers/38.pdf) |

The [collection](./research/papers/Hexagon-Studies.pdf) includes a reading note and credits. The numbered manuscripts are research drafts awaiting external review. Later studies revisit several questions left open in earlier manuscripts. The problem follows [Érika Roldán’s formulation](https://arxiv.org/abs/2612.12915v1).

## Proofs and verification

The [verification guide](./research/README.md) links the 39 papers to [122 indexed entries](./research/verification/index/statements.csv). The current index lists **87 proved**, **34 partial** and **one conditional count**. The papers and the Lean development have different scopes.

The [5,606 proof modules](./research/lean-modules.csv) comprise [5,181 in the integrated edition](./research/verification/) and [425 individually replayed additions](./research/supplement/). The latter cover another 679 arithmetic systems for eight pieces. The guide gives the reproduction commands, remaining gaps and links to the saved checks.

## Earlier papers and proof packages

Each package contains the paper, LaTeX source, verification code and data. Each follow-up has a single ZIP. The original nine-piece proof archive comes in four parts.

| Question | Paper | Proof package |
| --- | --- | --- |
| How few pieces suffice? | [Nine pieces, with a construction at side 4,788 and an exclusion of counts 2–8](./Minimum-Nine.pdf) | [Four parts](./proof/) · [Assembly](#minimum-nine) |
| How small can a nine-piece hexagon be? | [Side 504 and all twelve minimizers](./followups/Side-504.pdf) | [ZIP](./followups/Side-504-proof.zip?raw=1) |
| Which infinite family is attainable? | [Perfect partitions into 3N² pieces for every integer N ≥ 2](./followups/Perfect-3N2.pdf) | [ZIP](./followups/Perfect-3N2-proof.zip?raw=1) |
| Which other counts work? | [Constructions for 14, 16, 18 and 24 pieces and restrictions on grouping tiles into convex regions](./followups/Hexagon-Counts.pdf) | [ZIP](./followups/Hexagon-Counts-proof.zip?raw=1) |
| What changes at prime counts? | [Connectivity, four elliptic curves and a restriction at 17 pieces](./followups/Prime-Partitions.pdf) | [ZIP](./followups/Prime-Partitions-proof.zip?raw=1) |
| How close can a prime count get to perfection? | [Two repeated pairs for every prime p ≥ 11](./followups/Prime-Gap.pdf) | [ZIP](./followups/Prime-Gap-proof.zip?raw=1) |

[View the four perfect partitions](./figures/Four-Partitions.png) · [View the 17-piece example with its two repeated pairs](./figures/Prime-Pairs.png)

## Which cases remain undecided?

The least attainable prime is still undetermined here. The earlier Prime-Gap construction gives exactly p − 2 shapes for each prime p ≥ 11. Its optimality proof concerns a restricted class of cuts. The full construction in Paper 07 removes both repetitions for p ≥ 73.

For 10, 11, 13 and 17 pieces, the papers rule out grouping all tiles of a perfect partition into two through five convex regions. Existence at those counts remains undecided here.

## Reproduce the checks

Download a proof package, extract it into a separate directory and work in the directory containing its README. Check the distributed files with `sha256sum -c SHA256SUMS` before running the programs. Keep Python assertions enabled. The commands below were tested on Linux with Python 3.12. See each package README for details.

| Package | Verification command | Additional requirements |
| --- | --- | --- |
| Side-504 | `bash verify.sh` | GNU C++17 with OpenMP and signed 128-bit integers |
| Perfect-3N2 | `bash verify.sh` | Python standard library |
| Hexagon-Counts | `bash verify.sh` | SymPy 1.14.0 |
| Prime-Partitions | `bash verify.sh` | SymPy 1.14.0 |
| Prime-Gap | `python3 verify.py` | Python standard library |

For a quick check of all twelve side-504 witnesses, run `python3 witness.py` in the Side-504 package. The full script also reruns the lower-bound computation. The finite tests for infinite families check examples and the implementation. The papers supply the general arguments.

### Minimum Nine

The [original paper](./Minimum-Nine.pdf) gives the construction on page 2, summarizes the enumeration of 366,205 candidate maps and 16,597 polynomial systems on page 9, and works through one eight-piece case on page 11.

Download and extract the repository ZIP or clone the repository. From the repository root, run

```sh
python3 assemble.py
sha256sum -c SHA256SUMS
```

The [assembly script](./assemble.py) checks the [four parts](./proof/) and the SHA-256 digest of the reconstructed `Minimum-Nine-proof.zip` (39,068,879 bytes). It leaves any existing archive untouched. The root checksum list covers the original release and its follow-ups after assembly.

Extract `Minimum-Nine-proof.zip` and open its `Minimum-Nine` directory. Run `python3 nine.py` to check the construction with the Python standard library. The full check requires NumPy, SymPy, a C++17 compiler with OpenMP and the GMP development libraries with their C++ interface.

```sh
sha256sum -c SHA256SUMS
sh verify.sh
python3 worked.py
```

## Earlier drafts

The [original nine-piece paper (v1.0.0)](./Minimum-Nine.pdf) incorporates the lower bounds from these earlier stages.

| Stage | Paper | Source and verification files |
| --- | --- | --- |
| Exclusion of five pieces | [Five pieces do not suffice](./earlier/FivePieces.pdf) | [ZIP](./earlier/FivePieces-source.zip?raw=1) |
| Reduction to eight or nine pieces | [Eight or nine pieces](./earlier/Eight-or-Nine.pdf) | [ZIP](./earlier/Eight-or-Nine-source.zip?raw=1) |

## Contributions

CazzoKenny directed the research, set the questions and requested independent checks. GPT-6.3 Astra developed constructions, arguments, programs and drafts. GPT-6.2 Sol contributed ideas and reading assistance in Chat mode. The papers describe individual contributions and identify external results, including the earlier 32-piece construction by Agent 113 and the integer square tiling by platers and contributors.

Original release, 14 December 2026 · Collected manuscripts, 17 December 2026 · Public proof snapshot, 20 December 2026
