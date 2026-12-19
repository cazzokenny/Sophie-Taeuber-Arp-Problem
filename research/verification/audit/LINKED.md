# Study 14, two linked junctions

**Result.** For every prime p ≥ 11 and 2 ≤ m < p/3 the only compatible links in a rational arm are parallel to the long side, strictly away from the corner cases, and centred across the short dimension. An explicit half-turn matches the two middle trapezoids. In every pair of recursive unit refinements of these two regions there are two distinct leaves of the same shape, one in each. The proof places no restriction on what happens in the outer regions. This verifies the stated two-junction step of Study 14. It leaves the arm and remainder enumerations in Theorem 1 open.

## Proof correspondence

Read pages 5–6 of the [new supplement](../addenda/Hexagon-Addenda-613.pdf) with Sections 8–10 of Study 14. The original sources are in companion/papers/14-ThreeDirections. The formal proof uses rational positions in the oblique frame and the same normalized recursive branch model as the earlier Lemma 3. Coordinates measure grid directions, so the Euclidean operation exchanging the two middle regions is a half-turn.

| Input or conclusion | Checked declaration or file |
| --- | --- |
| Diagonal connector with positive integer weights | Link.diagonal takes the two pairs of doubled-area equations and builds a path of length one for Zig.noPath, Study 06 |
| Link parallel to either side | Link.Layout uses four doubled-area equations, including the exact corner formula on either ray |
| Opposite endpoint types | Link.Layout.mixed, Link.mixedEnds and Link.Layout.flip use the scaled variables U = ps and V = pt |
| Both rays meet the vertical sides | Link.Sides.poles and Link.vertical force a forbidden sum of weights |
| Both rays meet horizontal sides | Link.horizontal uses the monic equation for Z = 2pt |
| All cases and the converse | Link.Layout.classify and Link.criterion prove the exact surviving positions. Link.witness realizes p = 71, m = 7 |
| Middle polygons | Link.Layout.bases gives both coordinate descriptions, the half-turn, weight, height and longer base |
| Recursive step | Link.half excludes base cuts and full Ys, including odd m. Link.lastPiece follows the trapezoid through leg cuts, Link.linked finds the same shape in the two independent leaf lists |

The diagonal and side-parallel inputs are the two canonical coordinate descriptions in the paper. Their geometric interpretation comes from cutting the parallelogram by the specified half-planes. The Lean statements quantify over these input data. The passage from a general planar graph description to the coordinate model is outside this result. The off-path box relation is universally quantified, even independently between the two lists. A trapezoid tag records its height and longer base. Equality of these data in the normalized orientation suffices for congruence.

## Separate calculations

The original text used a denominator estimate for the mixed case. The new proof replaces it. If V has a pole, U/V is integral locally by the first product. Dividing the second equation by the square of V makes V integral, a contradiction. This removes the need to check the manuscript's auxiliary denominator argument. The vertical case also admits a shorter argument by looking at just the poles of the two offsets. The 505-module edition includes these arguments as results about the same underlying claims.

The Python audit linked.py reads no Lean output and no saved enumeration. It clips the rectangle by half-planes, measures signed polygon areas, and compares the four results against the two cap formulas on 33,124 tests. All nine pairs of strict and equality cases occur, with 7,098 corner hits counted by layout. In a second loop it generates every admissible integer weight list in the converse up to p = 199 with a ≤ b, using integral scale 8mp. All 14,495 layouts passed, including 6,607 with odd m. Polygon vertices agree under the explicit half-turn. It also checks the 121,893 prospective intermediate-base discriminants for all smaller counts in that range and verifies the elimination identities symbolically. These finite tests catch sign, scale and endpoint mistakes. The universal conclusions use the Lean proofs. This is a project-internal second calculation and proof review.

## Existence at order 139

The original 14 December verification bundle supplied an explicit strip construction. The variant with 19 tiles makes one additional straight cut and uses the entire 18-tile arm. The two arm trees have grid height 3808135643440380215066193368678400 and widths in the ratios 54/139 and 57/139 to that height. These large coordinates clear the rational denominators of the strip cuts. No minimality of this scale is asserted.

LinkArms.lean takes exact support coordinates as data. Each binary split has a separating coordinate strictly inside the parent range. The ternary split uses x at least X and y at most Y, x at most X and x+y at most X+Y, and y at least Y and x+y at least X+Y. The apex (X,Y) lies strictly inside all three parent strips. Every split has its own cell-coverage proof. Arm14.Cut.complete deduces coverage by the leaves. Both existence theorems also give Few.Part, which checks unit areas and pairwise noncongruence. This justifies the two positive exceptions in the arm calculation. It does not identify all recursive trees or the shapes forced in every such tree.

The archive Prime-Third-Direction-proof.zip under audit/original14 is the unmodified historical input. Its SHA-256 is 9636ee60206cf02e97ba9b8af095d35f7175ec64402fdd5aa9be04658932969f. Its own script is separate from the twenty project audit programs. It requires GMP development headers and the GMP C++ wrapper. The alternate run changes the modular filters while keeping the original search algorithm. See the transcript under logs. The script audit/linked.py in the new edition uses a separate geometric implementation.

### Historical search replay

The separate 18 December replay used `OMP_NUM_THREADS=3 sh verify.sh alternate` in the extracted historical folder, after checking its own SHA256SUMS. Both generated record tables compared equal to the stored reference files. The console transcript [original14.log](../logs/original14.log) also matched expected/alternate-run.txt byte for byte. It confirms 1,340 arm inputs, 8,569,731 cached box states and the clipped-region summary for 42 primes. The rerun tests the original implementation under changed modular filters. A proof that the search covers every permitted split in Theorem 1 is still needed.
