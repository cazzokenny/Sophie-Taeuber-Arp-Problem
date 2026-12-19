# Hexagon studies

[Read the two volumes](Hexagon-Studies.pdf) · [Study index and verification scope](INDEX.md) · [Report crosswalk](source-map.csv)

These are research manuscripts. The first volume contains ten papers and two supplements. The second volume adds Studies 13–39. Its opening paper gives a counterexample to the orientation conjecture in the published version of Kenyon's *Families of convex tilings*. The geometric interpretation and the distinguishing hypotheses are in the paper. No priority claim is made.

## Routes through the collection

* Start with 01–02 for nine pieces and side 504. Read 03–04 and 07 for families of examples. See 09 for the rank test furnished by the 24-rectangle input.
* For the prime-count investigation, compare the hypotheses in 06, 11 and 14–20 with the two intact rectangular regions of 07. Studies 26–29 retain the restricted negative results and the exact near-perfect constructions.
* Study 13 can be read on its own. For the shape equations, read 08, 24–25 and 30–34. Studies 35–39 separate the counting, transfer and receiver arguments.
* For rational rectangles read 12, 21 and 22. Study 23 concerns a different local replacement problem.

Report numbers in the crosswalk are inventory numbers. They include alternative versions, a survey and a correction. A reference to several studies means the report supports several arguments. Neither the report count nor the paper count measures the number of original theorems. The collection consolidates results rather than reproducing every calculation or failed search. The primary archive is kept separately.

## Corrections and limits of the claims

* Study 23 distinguishes 18 cutting histories from 17 distinct layouts in the fixed frame. The two orders of a parallel pair of cuts realize the same repeated layout. See the explicit check in calc/aux.py.
* Study 32 uses the corrected count of approaches on a through line at a boundary junction. The earlier coefficient should not be used. Study 18 follows the revised Flow argument.
* Study 27 records why the historical first-prime premise fails globally. Study 07 gives a sufficient range. Minimality of the prime 73 is open in this collection.
* Study 35 separates the unconditional finite row argument from H and B. The local difference estimate, classification, band continuation and decay have not received a complete independent proof audit. The stronger scale conclusions are conditional in this edition.
* The five-tile conclusion in Study 38 assumes the specified receiver geometry. No assertion that it always occurs is made.
* The external 24-rectangle input and the public enumeration through order 23 are credited to [platers and contributors](https://github.com/platers/mondrian-problem). See [the public minimum computation](https://github.com/platers/mondrian-problem/blob/main/perfect/search/Minimum.md) and [the license](calc/raw/LICENSE-Mondrian.txt). The transfer to two arms and the separation argument are distinct from that input. Study 21 claims no priority for the overlapping exclusion. The earlier 32-piece construction by Agent 113 is cited in Volume I.

## Reproduction

Run commands from this directory with a POSIX shell, Python 3.10 or later, and the pinned Lean 4.28.0 toolchain. No mathlib checkout is needed. Keep Python assertions enabled. The two Lean projects have separate roots and share a few definitions under the name Poly.

```sh
sha256sum -c SHA256SUMS
bash verify.sh
sh lean/recheck.sh
sh bridge/check.sh
```

The Python runs regenerate some Lean data modules from the raw tables. The final digest test checks that this process left their contents unchanged. The Lean script builds all 42 imported modules and replays each through leanchecker. The bridge uses only the first volume's Poly.Tail. It builds that dependency in ../revision/formal if needed. Run the main project instructions in [the first volume](../revision/README.md) to reproduce the rest of that project.

The individual manuscripts use XeLaTeX. Run `bash papers/build.sh` for Volume II. Use `bash papers/build.sh 13-Orientations` for one paper. Volume I has its own [build script](../revision/papers/build.sh). The supplied combined PDF uses independent local page numbers and clickable contents. The headers, reading guide and bookmarks are editorial additions. Pagination may vary when fonts change.

## Verification layers

The [audit note](AUDIT.md) describes how the new checks differ from the original searches. Source-language reports and private research correspondence are excluded from this patch. The evidence here is computational or mathematical work within the project. No external peer review is implied.

CazzoKenny chose the questions, proposed 504 as a lead, directed the changes of approach and requested formal checks. GPT-6.3 Astra developed project arguments, searches, code and drafts. GPT-6.2 Sol contributed ideas in Chat mode and helped him read and interpret the material. AI assistance was also used for the English revision, independent recalculation and formal proofs. The allocation of work follows the surviving record. No numerical contribution weights are inferred.
