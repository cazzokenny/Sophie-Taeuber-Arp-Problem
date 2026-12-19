# Perfect partitions of regular hexagons on the triangular lattice

Research manuscripts, 17 December 2026. This edition preserves the earlier manuscripts in the repository. The [collected PDF](Hexagon-Papers.pdf) includes a reading guide, a statement of contributions, a verification note and twelve separately readable texts.

## Reading guide

| Paper | Result |
| --- | --- |
| 01 and 02 | Minimum count nine and least side 504 with twelve layouts. The exclusions use computation. |
| 03 and 04 | A family of size 3n² for n ≥ 2 and additional constructions at 14, 16, 18 and 24. |
| 05 and 06 | Local arithmetic, coarsening and restricted cutting rules. The Selmer input is explicit. |
| [07](papers/07-Coprime.tex) | A rational rectangle transfer and perfect partitions for every count N ≥ 73 coprime to six. |
| 08 and 09 | The area equations and a 24-tile counterexample to a proposed rank mechanism. |
| 10 | Counting nonhexagons, with a separate conditional application to scale. |
| Supplements A and B | The six-junction cycle and small rational rectangle networks. |

Each source in papers/ is a standalone XeLaTeX manuscript with local figures. Build from this directory with `bash papers/build.sh` using XeLaTeX with Latin Modern and the usual AMS, TikZ, fontspec and fancyhdr packages, Python 3 and PyMuPDF. PDF bytes may change with fonts, software versions and dates. The bound volume uses local page numbers and navigable bookmarks.

## Reproduce the new checks

Run the digest check before regenerating files. The independent audit requires Python 3.10 or newer and no third-party packages. Assertions must remain enabled.

```sh
sha256sum -c SHA256SUMS
python3 -B review/independent.py
cd formal
lake build
```

The [Lean guide](formal/README.md) specifies all dependencies and the precise trust boundary. The proofs use the standard library only. The top-level theorem Poly.exists_prime exhibits the prime example. The models for 73, side 504 and the other explicit counts verify every cell. The finite parts of the general proofs do not alone establish their unbounded statements.

## Evidence and origins

The coordinate corpus, table of candidates, 73-piece witness, external square, independent checker and selected logs are in review/. The original scripts referred to by Papers 01–06 are in the eight legacy packages in the parent repository. Paper 07 supersedes the earlier open question about prime counts. Its 73 is a sufficient threshold. The least possible prime remains undetermined by this work. The large prime from Supplement A is unique only for the stated seven-region compatibility test. The earlier bound of two repetitions applies under the relevant restrictions.

The project was directed by CazzoKenny. His specific inputs include the lead 504 and the decision to test minimal receiving sets jointly with the skew pairing and prime valuations. GPT-6.3 Astra developed the main project constructions, proof arguments and original computations. GPT-6.2 Sol in Chat mode provided ideas and reading assistance. Further AI assistance was used for the revision and formalization. Review remains necessary.

The original problem and early exclusions are due to É. Roldán. The earlier 32-piece construction is due to Agent 113. Agent 15 supplied related reductions. The external square comes from [platers and contributors](https://github.com/platers/mondrian-problem/blob/main/perfect/solution24.csv), Git blob b8f5c6fac34abdac6c30839a60858475fc0d9ba5. Their MIT notice accompanies the data and formal project. No claim of priority over other work or of a least rectangle count is made.
