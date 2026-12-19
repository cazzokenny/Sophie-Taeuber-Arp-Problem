# Checking the certificates

Run `python3 -B review/independent.py` from the directory containing review/. It reads no code from any historical checker. It uses exact fractions and integers. See independent.log for the recorded output.

* For each tile, form the intersection of the six extremal strips and recover the original cyclic vertex list. Check twice the area as the box count less the two clipped corners. At the full-layout level, differences of signed segment endpoints give cancellation after arbitrary collinear subdivision. All polygons have positive orientation. Winding numbers on complementary open faces therefore give the exact multiplicity. For the local examples only disjointness and local area and shape claims are tested. The 18-piece arm has its own rectangular boundary.
* Minimize sorted vertex lists over twelve linear symmetries, with translations removed for shapes and the centre fixed for layouts. Side 504 gives 12 orbits and 3 distinct multisets of shapes, each with 4 arrangements.
* For the square, recompute the coordinate grids and the support graphs. Derive the projection from principal two-root minors. Check the linear identities over the integers. Factor first-column differences and separate the surviving pairs prime by prime. This is distinct from computing the gcd certificate directly.
* For the finite part of Paper 07, subtract the strip depth from the residual coordinate, then compare half-perimeters. The Lean computation instead compares short sides obtained by a product recurrence. The analytic tail uses separate estimates in the paper.

## Input key

Nine4788 and Side* are the integer witnesses in the repository's Minimum-Nine and Side-504 packages. Candidates.txt (lower-case filename) is the 42-row input to the last screen. Count12, Count27, Count48 and Count75 are from Perfect-3N2. The remaining Count* files are from Hexagon-Counts. Gap* comes from Prime-Gap, Local* from Prime-Partitions and Prime73 from hex73.json. The 24-tile coordinates in solution24.csv are external data from platers and contributors under the included MIT license.

## Optional regeneration

All required Lean files are checked in. In a scratch copy, `python3 -B review/more.py` generates vertex and candidate modules from the integer records, `python3 -B review/generate_range.py` emits the finite comparisons, and `python3 -B review/frame_lean.py` reconstructs the integer potential table. The proof-relevant inputs appear literally in the generated files. The extraction from earlier ZIPs is separately documented in the private archive. Preserve a clean copy when comparing generated files.

Lean.log records the package build. kernel.log lists the twelve modules replayed with leanchecker, exit code 0. replay73.log records the original full suite. The main paper supplies the arguments carrying the finite arithmetic to the unbounded theorem.
