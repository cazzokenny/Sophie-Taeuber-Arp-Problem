# Sophie-Taeuber-Arp-Problem

A computer-assisted solution to the Sophie Taeuber-Arp problem, establishing nine as the minimum number of pairwise noncongruent, equal-area convex polyiamonds needed to tile a regular hexagon. Includes proofs, source code, and verification certificates.

**Research preprint · v1.0.0 · 14 December 2026**  
This draft is available for independent review. It has not undergone external peer review or formal verification in a proof assistant.

## Current result

[Read the paper (12 pages)](./Minimum-Nine.pdf) · [Download all files in one ZIP](https://github.com/cazzokenny/Sophie-Taeuber-Arp-Problem/archive/refs/heads/main.zip) · [Checksums](./SHA256SUMS)

In [Érika Roldán’s formulation](https://arxiv.org/abs/2612.12915v1), the hexagon lies on the triangular lattice. Each piece is a convex union of unit triangles. A perfect partition has at least two pieces, all of equal area, with no two congruent even after reflection.

The paper gives a **nine-piece construction** at side length 4,788 and a computer-assisted exclusion of two through eight pieces for all integer side lengths. The minimum here is the number of pieces as the side length varies. The smallest possible side length for nine pieces remains a separate question.

- **Page 2** gives the construction and the nine distinct lists of side lengths.
- **Page 9** summarizes the enumeration of 366,205 candidate maps and the 16,597 polynomial systems that require algebraic checks.
- **Page 11** works through one eight-piece case by direct elimination.

## Reproduce the checks

Download the repository ZIP above and extract it, or clone this repository. The current proof archive is stored in [four parts](./proof/) that together reproduce the original 39,068,879 bytes. In the repository directory, run

```sh
python3 assemble.py
```

The script uses only the Python standard library. It checks each part and the SHA-256 digest of the reconstructed `Minimum-Nine-proof.zip`. It leaves any existing archive untouched. You can also concatenate the four parts in numerical order.

Extract `Minimum-Nine-proof.zip` and open its `Minimum-Nine` directory. This package includes the LaTeX source, figures, Python and C++ checkers, certificates, and a verification log.

To check the construction using only the Python standard library, run

```sh
python3 nine.py
```

For the full check on Linux, use Python with NumPy and SymPy, a C++17 compiler with OpenMP, and the GMP development libraries with their C++ interface. The package README includes tested versions and the individual commands.

```sh
sha256sum -c SHA256SUMS
sh verify.sh
python3 worked.py
```

The checksum list inside the package covers the extracted files. The [repository checksum list](./SHA256SUMS) covers all three PDFs and the three matching ZIP files after assembly. Run the checksum command from the repository root to check those six files.

## Earlier drafts

The current paper incorporates the lower bounds from these earlier stages. Each row links to the manuscript and its matching source package.

| Stage | Paper | Source and verification files |
| --- | --- | --- |
| Exclusion of five pieces | [Five pieces do not suffice](./earlier/FivePieces.pdf) | [ZIP](./earlier/FivePieces-source.zip?raw=1) |
| Reduction to eight or nine pieces | [Eight or nine pieces](./earlier/Eight-or-Nine.pdf) | [ZIP](./earlier/Eight-or-Nine-source.zip?raw=1) |

The manuscripts and code were prepared with ChatGPT in a user-directed investigation. The current paper gives the provenance and references on page 12.
