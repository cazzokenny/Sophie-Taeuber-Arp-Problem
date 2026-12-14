# Sophie-Taeuber-Arp-Problem

**Nine pieces suffice, and fewer are impossible.** For nine pieces, the smallest hexagon has side length **504**. At that side length there are **12** partitions up to rotations and reflections of the hexagon.

[Minimum number of pieces](./Minimum-Nine.pdf) · [Minimum side length](./followups/Side-504.pdf) · [Download the repository](https://github.com/cazzokenny/Sophie-Taeuber-Arp-Problem/archive/refs/heads/main.zip) · [Checksums](./SHA256SUMS)

In [Érika Roldán’s formulation](https://arxiv.org/abs/2612.12915v1), the regular hexagon lies on the triangular lattice and its integer side length can vary. A perfect partition divides it into at least two convex unions of whole unit triangles. All pieces have equal area, and no two are congruent, even after reflection.

[![Six regions at side 504 and one of the twelve perfect partitions obtained by bisecting U, M and L](./figures/Side-504.png)](./followups/Side-504.pdf)

At side 504 the pieces A, B and C stay fixed. The three remaining regions U, M and L admit independent bisections, giving 2 × 2 × 3 = 12 layouts. Page 9 of the [side-length paper](./followups/Side-504.pdf) shows all twelve.

## Papers and proof packages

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

## What remains open

**Does any prime number of pieces admit a perfect partition?** For every prime p ≥ 11, the last paper constructs a full hexagon with p equal-area pieces and exactly p − 2 distinct shapes. Two shapes occur twice each. The proof of optimality applies only to a restricted class of cuts. At the target tile area for 139 pieces, a separate construction covers one parallelogram with 18 distinct shapes. The full 139-piece hexagon has 137 shapes.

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

The [assembly script](./assemble.py) checks the [four parts](./proof/) and the SHA-256 digest of the reconstructed `Minimum-Nine-proof.zip` (39,068,879 bytes). It leaves any existing archive untouched. The root checksum list covers all papers, proof archives and preview images after assembly.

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

**Research drafts · 14 December 2026**

The manuscripts and code were prepared with ChatGPT in a user-directed investigation. They are available for independent review and have not undergone external peer review or formal verification in a proof assistant.
