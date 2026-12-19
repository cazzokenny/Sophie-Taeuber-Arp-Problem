# Hexagon studies · Lean and audit supplement

## Private edition 5181, 19 December 2026

[Study 01, arithmetic exclusions for eight tiles](eight/Study01-Visits.pdf) adds 1,751 eight-tile systems. The kernel now supplies all 1,304 seven-tile exclusions and 10,681 of 15,056 eight-tile exclusions. The [remaining 4,375 entries](eight/pending.csv) lie in [35 groups](eight/regions.csv). The two-branch cases of representative 84 raise the number of individual geometric proofs to 79. Both complete catalogs still need kernel proofs.

The 689 new proof modules contain 77,504 lines including generated data. This gives 5,181 proof modules and 548,605 lines. See [verification notes](eight/README.md), [theorem index](eight/references.csv) and [machine logs](logs/session106.log). The sections below keep the counts for each earlier edition.

## Private edition 4492, 19 December 2026

[Study 01, seven-tile arithmetic](seven/Study01-Seven.pdf) completes the arithmetic requests from the seven-tile traces. The fixed table has a proved answer at each of the 1,304 indices. For eight tiles, 8,930 of 15,056 indices are proved and 6,126 remain. The complete geometric checks for both orders remain hypotheses. A compiled replay checked all 525,819 direction tables with the updated arithmetic data. There are 65 individual geometric exclusions in the kernel.

This edition adds 512 proof modules and 57,758 lines, including generated witnesses. It brings the totals to 4,492 modules and 471,101 lines. See [verification notes](seven/README.md) and [theorem index](seven/references.csv). The following entries describe earlier releases.

## Private edition 3980, 19 December 2026

[Study 01, smaller systems](blocks/Study01-Subsystems.pdf) gives the proof for 8,513 of the 16,360 distinct arithmetic keys referenced by the two covers. The remaining lists have 160 and 7,687 entries. A fresh compiled run with the reduced banks checked all 525,819 direction tables. The kernel has proved 65 individual exclusions. The complete geometric checks and the two arithmetic lists remain open. See the [verification notes](blocks/README.md) and the [theorem index](blocks/references.csv).

This edition adds 870 proof modules and 52,427 lines including generated data, bringing the totals to 3,980 modules and 413,343 lines. Earlier sections describe their respective editions.

## Private edition 3110, 19 December 2026

[Study 01, arithmetic supplement](algebra/Study01-Arithmetic.pdf) follows the actual direction tables through the sign choices and area equations. The compiled Lean check accepted the 198 disk blocks and 16,597 algebra certificates. The kernel checked the reduction, all 1,005 univariate records and 35 explicit table exclusions. The general minimum of nine still has finite proof obligations. See [the remaining tasks](algebra/README.md) and [the new theorem index](algebra/references.csv).

This edition adds 79 proof modules and 5,455 lines, including generated data. The project now contains 3,110 proof modules and 360,916 lines. The earlier entries below describe their own snapshots.

## Private edition 3031, 19 December 2026

[The new proof supplement](cover/Study01-02-Cover.pdf) covers the disk reduction for every triangular-lattice perfect dissection into seven, eight or nine tiles. Seven and eight reduce to literal lists of **18 and 180** disks. The nine-tile list is defined by a proved quotient and reflection rule. A compiled run gives **1,333** representatives. The rule is valid regardless of this count. Rigidity comes directly from the unit edges of a division. A contact symmetry that moves a label contradicts perfection.

[The proof guide](cover/README.md) states the unresolved arithmetic tasks and distinguishes kernel proofs from the compiled counts. [The new index](cover/references.csv) extends the earlier theorem lists. Studies 01.01 and 02.01 remain partial. The 188 new modules bring the total to 3,031 with 355,461 lines including generated certificates. The following sections are earlier snapshots.

## Private edition 2843, 19 December 2026

A perfect dissection on the triangular lattice into seven, eight or nine pieces requires **at least five interior junctions**. With seven pieces at least five must meet the outer boundary. If all seven do, the five junctions are trivalent. The [proof](linear/NodeFloor.lean) covers every positive integral side. See the [proof guide](linear/README.md) and [English supplement](linear/Study01-02-Linear.pdf).

The native runs cover 2,911 representative disks in two passes, including explicit mirrors. All 110 surviving order-nine tables have kernel-checked contact matches. The representative coverage and arithmetic elimination on the full runs still require proofs. Both items 01.01 and 02.01 remain partial. The present release supersedes the progress and build figures in the historical entries below.

## Private edition 2614, 19 December 2026

For seven to nine pieces, [Rebuild77.actual](disks/Reconstruction.lean) now starts at a triangular-lattice dissection and proves that a numbered disk and a generated angle assignment admit positions that recover all the tiles, up to a common frame change and a permutation. [Readback.verified42 and twelve](disks/EndChecks.lean) check the 42 supplied nine-piece records in the kernel and recover the 12 surviving records.

The [proof guide](disks/README.md) states what remains. Entries 01.01 and 02.01 still need the arithmetic exclusions or matching certificates. Of the [122 indexed statements](index/statements.csv), 87 are complete, 34 are partial and one is a conditional count. The new [supplement](disks/Study01-02-Disks.pdf) distinguishes proofs of labelled coverage from program comparisons across all 1,667 representative disks.

There are 2,602 unchanged core modules, FaceCycles and eleven [new modules](disks/references.csv), totalling 318,138 source lines excluding roots and check drivers. The new 5,386 lines include auxiliary lemmas and certificates. See the [session log](logs/session77.log) and [verification transcript](disks/verification.log). The complete command is `bash verify.sh` here. The notes below describe earlier editions.

## Private edition with 2,602 modules, 19 December 2026

An [additional Lean file](extension/README.md) builds the oriented triangles and proves that each interior link is a cycle and each boundary link is a path. Its 86 named results and kernel replay are indexed separately from the core. This brings the additions to 9,945 lines including certificates and helpers, excluding the roots and the verification scripts.

For any perfect triangular-lattice dissection with seven, eight or nine tiles, the internal network is connected at every positive integer side. Four distinct boundary sites are necessary. The proof extracts a simple connected side-contact graph, one directed outer cycle, bounds on the inner degrees and junction sizes, and exact counts for local fan additions. The [proof supplement](audit/Study01-02-Networks.pdf) includes a worked elimination. The [module map](audit/NETWORKS.md) gives entry points and hypotheses.

The full connected searches are still outstanding. Entries 01.01 and 02.01 stay partial. Across the 39 unchanged manuscripts, the [index](index/statements.csv) has 87 complete statements, 34 partial statements and one conditional count. [The 35 outstanding entries](index/outstanding-zh.csv) include both current targets. Counts concern indexed claims only.

See [session details](logs/session69.log), [module digests](index/replay.csv), [the second build](logs/second69.log), [proof dependencies](logs/trace69.log) and [the independent certificate calculation](logs/network69.log). Run `bash verify.sh` in this directory for full verification using Lean 4.28.0 and the earlier computational dependencies. The latest counts take precedence over the historical notes below.

## Private edition with 2,418 modules, 19 December 2026

The [proof supplement](audit/Study29-36-Cuts.pdf) proves two results. A two-terminal selection on continuous supports can be straightened while preserving its level intervals and cross-sectional order. For a nonsingleton crossing component of receivers, the connected proper unions of two or more atoms are exactly the sides in the component. The second statement uses the rank and block hypotheses of Study 36.

All 122 entries in the [statement index](index/statements.csv) have Lean references. The current assessment gives 87 complete results in their stated models, 34 partial results and one conditional count. The [outstanding list](index/outstanding-zh.csv) identifies 35 items. The 39 manuscripts are unchanged. Unnumbered claims may need work even when every tracked item in a study is complete.

See the [proof map](audit/CUTS.md), [check summary](logs/session68.log), [module inventory](index/replay.csv), [second build](logs/second68.log), [dependency traces](logs/trace68.log) and [raw table readback](logs/grid68.log). The 4,376 recorded layouts are checked through complete coordinates and both projections. Exhaustiveness of the reduction and generation is a separate open question.

Run `bash verify.sh` here to verify the manifest, run the calculations and build and replay the proof library. The accompanying root-level check also compares the original graph data with every rectangle. Current counts supersede all earlier release notes below. The historical logs preserve the evidence as originally produced.

## The 2214-module edition, 19 December 2026

[Study 15.02](src/Plus/More67One.lean) now has a sharp answer for the eight marked sectors. At most one full Y or base-parallel trapezoid chord allows exactly k − 1 different shape keys at best. The upper bound uses the triangle-free integer trace of the dissection. The witness includes a recursive cut tree and a lattice cover. In [Studies 16 and 17](src/Plus/More67Result.lean), a direct Y after alternating unit strips from the specified boxes needs at least 15 strips, or 16 when the first preserves width. Later cuts are unrestricted. The upper endpoint 1023 remains open in Lean.

For [Study 15.01](src/Plus/More67Finish.lean) the integer equations along a branch after peeling a box imply the scale restriction or an explicit finite search. A prime power forces a particular divisor of k of size at least 4211. The [coefficient traversal](logs/power67.log) and [factor traversal](logs/factors67.log) yield a single record. Lean verifies its two parity obstructions. Extracting the branch event from every perfect refinement and proving exhaustive rejection of the finite cases are still required.

See the [12-page supplement](audit/Study15-16-Strips.pdf), [proof map and commands](audit/STRIPS.md), [two-build comparison](logs/second67.log), [execution summary](logs/session67.log), [kernel replays](logs/replay67.log), [eight traces](logs/trace67.log) and [46 Python checks](logs/recheck67.log). The current [index](index/statements.csv) has 85 complete, 18 partial, one conditional count and 18 open items. All earlier edition summaries are historical. To repeat the standard suite run `bash verify.sh` here with Lean 4.28.0, Python 3.11 or newer and SymPy 1.14.0. The C++ traversal is an extra check described in the proof map.

## The 1721-module edition, 19 December 2026

Studies 04.02, 04.08 and 05.18 now have [direct theorems](src/Plus/Gate66Result.lean). Starting with a perfect dissection in the original lattice model, they exclude convex coarsenings into two through five regions for 10, 11, 13 or 17 tiles. With the outer boundary removed, the component bounds are respectively 1, 2, 2 and 3. At ten the proof constructs walks, and at seventeen existence remains undecided.

The [supplement](audit/Study04-05-Closure.pdf) and [proof map](audit/CLOSURE.md) explain the 529 geometric inequalities and the exact factor checks. The previous theorem with a coverage premise is unchanged. The new proof carries the necessary inequalities from the input and bypasses that premise. See the [direct proof traces](logs/trace66.log), [height records](audit/gate_heights.csv) and [independent calculation](logs/gate66.log).

The [run summary](logs/session66.log), [module replays](logs/replay66.log), [second compilation](logs/second66.log), [axiom census](logs/axioms66.log) and [44 calculations](logs/recheck66.log) document this edition. The index has 84 complete items, 18 partial items, one conditional count and 19 open items. Earlier sections below are historical reports, including their original descriptions of unfinished work.

## Results in the 1500-module edition

Private verification edition of 19 December 2026. The [supplement](audit/Study04-05-FourCycles.pdf) and [proof map](audit/FOUR_CYCLES.md) start with the grid division. In the absence of a chord the Lean construction recovers the compressed interface graph and interprets its components by interior walks. For a perfect input with 10, 11, 13 or 17 tiles, every coarsening to two through five regions would have exactly five and one of eight four-cycle layouts.

The independent [full grid calculation](logs/grid65.log) excludes all 214,731 inputs. Lean excludes 44,572 inputs by general arguments and rejects all 21 returned coordinate records. The explicit hypothesis of [finiteReduction](src/Plus/Ring65Finite.lean) still requires a coverage proof on the other 170,159 inputs. Items 04.02, 04.08 and 05.18 stay partial. The count for eleven is already at most two.

See the [run summary](logs/session65.log), [kernel replays](logs/replay65.log), [second compilation](logs/second65.log), [axiom census](logs/axioms65.log), [43 calculations](logs/recheck65.log) and [current index](index/statements.csv). Run `bash verify.sh` from this directory with Lean 4.28.0, Python 3.11 or later and SymPy 1.14.0. Run `python3 -B audit/ring_check.py --grid` for the additional interpolation checks. The following sections describe previous editions.

## Results in the 1417-module edition

For a perfect grid dissection at 10, 11, 13 or 17, every convex coarsening with at least two regions has at least five. This follows directly from containment and the two divisions. With a drawing of the coarsening, five regions force a single four-cycle. The ten-piece three-vertex path is excluded. With a drawing of the fine grid, excess component count forces an actual five-region four-cycle. The remaining cycle and the general extraction of a drawing keep 04.02, 04.08 and 05.18 partial.

Read the [supplement](audit/Study04-05-Coarsening.pdf), [proof map](audit/COARSENING.md), [source inventory](index/replay.csv) and [run summary](logs/session64.log). The [kernel transcript](logs/replay64.log) covers all 1,417 non-root modules. The [second build](logs/second64.log) recompiles the 232 additions. See the [complete dependency scan](logs/axioms64.log) and [42 recalculations](logs/recheck64.log), including the two new programs [seams.py](audit/seams.py) and [path10.py](audit/path10.py). The lower sections preserve earlier editions.

Private working edition, 19 December 2026. The source papers and prior checks are unchanged. The two source trees are combined under src with identical dependencies included once. Lean 4.28.0 and the standard library are sufficient. No external package download is part of the Lean build. The independent polygon check uses Python 3.11 or later. The additional symbolic calculation used SymPy 1.14.0.

## Results in the 1185-module edition

The [supplement](audit/Study04-05-Arms.pdf) and [proof map](audit/ARMS.md) reduce the full-Y alternative in items 04.02 and 05.18. With a prime number of tiles at least 11, each of the two congruent arms must contain at least four tiles. This excludes a full Y at 11. At 13 or 17 a remaining box has no complete cut and no internal full Y. The four-cycle alternative remains. The graph results require the specified drawing. Both items remain partial.

See the [run summary](logs/session63.log), [cumulative kernel replay](logs/replay63.log), [second build](logs/second63.log), [axiom census](logs/axioms63.log) and [40 computations](logs/recheck63.log), including [arm_boxes.py](audit/arm_boxes.py). This session covers 1,185 source modules. The 1,160 records from the preceding milestone were carried forward after checking their hashes. All 115 additions since 1070 had a second build and replay in two batches. Earlier entries describe the state of each edition.

## Results in the 1160-module edition

The [new proof supplement](audit/Study05-09-Proofs.pdf) and [formal proof map](audit/BRIDGES.md) cover three additional items. Study 05 has 17 of 18 matches. The table gives exact two-Selmer orders in the torsor definition. Its application to rank retains the original external criterion. Study 09 now has its full indexed statement in the marked arm resolution, with a corner argument for minimality and a strict rank bound over all fields of characteristic zero or greater than 24.

The [run summary](logs/session62.log), [kernel replay](logs/replay62.log), [second build](logs/second62.log) and [axiom census](logs/axioms62.log) document 1,160 fresh replays and a second compilation and replay of all 90 additions. All 39 calculation programs ran again, including [torsors_frame.py](audit/torsors_frame.py). See the [transcript](logs/recheck62.log). Earlier sections below are historical.

## Results in the 1070-module edition

Study 05 now has 15 complete matches among 18 entries. The [second supplement](audit/Study05-Group.pdf) and [proof map](audit/POINTS.md) cover point addition, torsion, positive rank, both minimum formulas, the quotient bound and exact counts of locally soluble diagonal coverings. The comparison with the cohomological Selmer group and the geometric exclusions at 17 are outstanding. The rank criterion for an entry of eight remains an explicit external input.

The [run summary](logs/session61.log), [kernel replay](logs/replay61.log), [second build](logs/second61.log) and [axiom census](logs/axioms61.log) record this verification. All 1,070 source modules were replayed. The 63 additions were rebuilt and replayed in a second directory. The [computational transcript](logs/recheck61.log) retains the 37 earlier reports and adds [coverings.py](audit/coverings.py). The following sections document previous editions.

## Results in the 1007-module edition

Study 05 gains three full matches and five partial proofs. The [proof map](audit/DESCENT.md) distinguishes the unconditional box and arithmetic results from the outstanding group and Selmer implications. The [new supplement](audit/Study05-Descent.pdf) proves a direct exclusion at 47. The [independent computation](audit/descent.py) checks the six boxes and the finite residue tests. See the [run summary](logs/session60.log), [kernel replay](logs/replay60.log), [second build](logs/second60.log), [axiom census](logs/axioms60.log) and [computational transcripts](logs/recheck60.log). The 36 prior computational transcripts are retained. All 1007 modules received fresh replays, including a second build and replay of the 47 additions.

## Results in the 960-module edition

Two entries in Study 08 now have full proofs at the signed support-diagram level. The [proof map](audit/PERIMETERS.md) defines that input and lists all outstanding implications. The [supplement](audit/Study08-Perimeters.pdf) derives an integral basis, the perimeter isomorphism and the rational matrix identity used by the complex-root theorem. Nine other entries in Studies 08, 15–17, 36 and 37 gained partial results. The new [finite scan](audit/last_cut.py) checks both prime ranges in Study 15.02, and the [perimeter computation](audit/perimeter.py) checks thirteen layouts and 4,083 cuts. The finite premise in Study 15 is still external to Lean.

The [run summary](logs/session59.log) separates the [full kernel replay](logs/replay59.log), [second build](logs/second59.log), [36 computational checks](logs/recheck59.log) and [axiom census](logs/axioms59.log). The first 33 external check transcripts are unchanged. All 960 source modules were replayed in this run.

## Results in the 912-module edition

The [proof map](audit/SECTORS.md) and [new supplement](audit/Study11-15-Sectors.pdf) cover Studies 11 and 15 through 17. The new full matches are 11.03 for the eight recorded cycles, 11.04 for rational narrow trapezoids and 15.03 for the isolated box of 139 shapes in each sector. Five items gained partial proofs. Classification of the cycles and the upper bounds with one to three counted steps remain open in Lean.

See the [run summary](logs/session58.log), [combined replay records](logs/replay58.log), [second build](logs/second58.log), [33 computational checks](logs/recheck58.log) and [axiom census](logs/axioms58.log). Earlier entries below describe the evidence available in each previous edition.

## Results in the 857-module edition

Studies 04 and 05 share the component and graph lemmas. The prime corollary in 05.17 forces a five-region four-cycle when a compatible small coarsening has no full Y. See the [proof map](audit/INTERFACES.md) for inputs, and the [supplement](audit/Study04-05-Interfaces.pdf) for the argument. Items 04.02, 04.08 and 05.18 remain partial. The finite exclusions have yet to be formalized.

The [verification summary](logs/session57.log) distinguishes the new checks from retained records. The [kernel replay records](logs/replay57.log), [second compilation](logs/second57.log), [32 computational checks](logs/recheck57.log) and [whole-project axiom census](logs/axioms57.log) cover the 857-module source inventory. The edition notes below describe earlier milestones.

## Results in the 821-module edition

[Study 35, Section 1](audit/Study35-Rows.pdf) has an exact bounded-depth count for pentagon shapes. The first bound starts with every pentagon of an equal-area grid. The second uses the resolved incidences defining retained pentagons and derives the number of continuous rows. The cubic bound improves to s³ ≤ 4 V_D² K A_D. See the [proof guide](audit/ROWS.md) for the precise starting data and the role of each module. The construction of resolved incidences from coordinates and the regularity inputs H and B remain separate issues.

The [verification summary](logs/session56.log), [kernel records](logs/replay56.log), [second compilation](logs/second56.log), [31 calculation records](logs/recheck56.log) and [whole-project axiom census](logs/axioms56.log) apply to this edition. Earlier sections and their logs retain the state of the project at those dates.

## Results in the 810-module edition

[Studies 07, 19 and 20](audit/Study19-20-Layouts.pdf) give a common positive integral side with at least 19,998,292,814,382 inequivalent perfect layouts for P = 119,989,756,886,297. Every layout has two pentagons and P−2 parallelograms. The 798 report overlooked the existing square from platers and contributors. The new proof verifies that input against the transfer hypothesis. The general twin-prime statement retains its hypotheses. The new conclusion at P concerns multiplicity and shape constraints. Study 07 already gave existence at P.

[Study 10](audit/Study10-Counting.pdf) now has a finite shape count with an explicit constant and the ensuing conditional side estimate. The neighbourhood assumption is stated separately. See the [proof map](audit/MATCH810.md), [session record](logs/session55.log), [replays](logs/replay55.log), [second build](logs/second55.log), [30 program runs](logs/recheck55.log) and [dependency audit](logs/axioms55.log). The 763 original module sources and 674 prior signatures are unchanged.

The following dated entries describe earlier stages. The 810 supplement supersedes earlier comments on template availability at P.

## Results in the 798-module edition

Study 19 now has proofs for all three indexed statements. The [English supplement](audit/Study19-Boundary.pdf) and [proof map](audit/BOUNDARY.md) cover separation, non-branching, the exact large-prime bound on chain length, forced repetitions, the three-way equivalence with the prescribed pentagon, and the conditional transfer through 39,996,585,628,697 rectangles. The 810 edition above supplies the template from Study 07.

The [session record](logs/session53.log), [module replays](logs/replay53.log), [second build](logs/second53.log), [28 program runs](logs/recheck53.log) and [dependency audit](logs/axioms53.log) document this private edition. The 763 prior module sources are unchanged. Supplementary results in sections 6, 11 and 12 are mapped to their parent claims, keeping the 122-item inventory fixed. Independent review of the translation and unindexed assertions remains necessary.

## Results in the 763-module edition

The five indexed statements of Study 20 now have grid proofs. The 694 source modules and 472 previously indexed signatures remain unchanged. The article itself is frozen. For a correct reading of section 6, use the [replacement proof and constructions](audit/Study20-BCDE.pdf) and [Lean correspondence](audit/BCDE.md).

* B covers both residues, all unpaired directions and either order of the two pentagons. The proof excludes the adjacent rank case using whole-tile area bounds.
* C connects the original perfect grid predicate in both directions to two equal-area rational unit-square tilings with all widths distinct across the two lists.
* D gives at least (m−1)/2 inequivalent layouts with exactly two repeated pairs, and the same bound for perfect layouts **if the two square tilings exist**. The proof provides a common scale and checks both large primes. The 810 edition supplies the input at the specified prime.
* E treats retained terminal shapes under the stated seam or valuation hypotheses. A separate proof of the entire section 15 trichotomy, including both completed corners, appears on page 11. The proof of E works independently of that argument.

The [session record](logs/session52.log), [replays](logs/replay52.log), [second build of the additions](logs/second52.log), [27 program runs](logs/recheck52.log) and [dependency audit](logs/axioms52.log) document this pass. The project remains private. The dated sections below describe earlier stages.

## Results in the 694-module edition

Study 20.02 is still partial. For primes congruent to 1 modulo 3 the bound and equality geometry are proved in the horizontal grid convention. The other residue has a strict-failure test and a reduction of the equality cases. The claim in section 6 that unchanged surviving labels always identify the rank intervals requires a correction. See the [proof inventory](audit/RAIL.md) and the [proposed repair](audit/Study20B-Repair.pdf). This version preserves the frozen source paper.

The [build record](logs/session51.log), [kernel replays](logs/replay51.log), [26 audit programs](logs/recheck51.log) and [dependency scan](logs/axioms51.log) document that historical pass. The review is internal.

## Results in the 670-module edition

* **Study 20.01 is proved.** At prime size p ≥ 7 with exactly two non-parallelograms, their common absolute difference of opposite lengths, in units of the outer side, has reduced denominator divisible by p. [Proof from grid cuts and illustrative tilings](audit/TWINS.md).
* **Study 20.02 is partial.** With opposite point supports in the same direction the normalized imbalance has order exactly −1 at p. Every contributing parallelogram has unit transverse height at p. The 694-module update above covers part of the real bound and equality geometry.
* **Study 25.01 is proved.** Given a positive equal-area solution in the Study 08 perimeter model, a pair can carry positive weight in a globally nonnegative comparison exactly when the final partition puts its two indices together. All area multipliers vanish. [Proof of the criterion and matrix tests](audit/STABLE.md).
* **Study 05.13 is proved.** For primes p ≥ 11 the normalized rational triple Y is impossible even with repeated shapes. A second statement starts with an equal-area grid dissection and the seven geometric cuts. See [the area equations, grid derivation and local argument](audit/TRIDENT.md).
* **Study 02.01 is partial.** The 42 recorded junction orders now give a two-way criterion for rescalings of the twelve layouts. Among the 42 orders, 30 force a repeated shape. The twelve layouts form three sets of shapes with four arrangements each. The condition still to prove is equivalent to the universal lower bound and the complete classification at equality. See [rigidity and the coverage condition](audit/CONTACT-ORDERS.md).
* [Build and checks](logs/session50.log), [kernel replay](logs/replay50.log), and [the 25 program runs](logs/recheck50.log) record this pass. The older reading copy and logs concern the stages named in their filenames.

## Results in the 613-module edition

Study 01 now excludes six tiles at every positive integral side. The theorem `SixTiles.lowerSeven` gives the lower bound seven, while the nine-tile construction is available. Pages 7–8 of the supplement present the new proof. Read [the six-piece review](audit/SIX.md) for the independent check of all 470,184,984,576 direction assignments, the weighted inequalities and the algebraic certificates. See [the combined build record](logs/session49.log) and [the independent runs](logs/recheck49.log).

The [eight-page English supplement](addenda/Hexagon-Addenda-613.pdf) gives a second proof of the five-piece obstruction and a trace-minimization argument for [Study 24](audit/HERMITIAN.md). The latter proves the Hermitian shape theorem, including representation of every positive definite form. Further results include the sharp integral gap and a total perimeter bound. Pages 5–6 of the supplement treat [two linked junctions](audit/LINKED.md) in Study 14. Theorem 5 has a proof including the forced repetition in the recursive model. The arm and remainder lemmas in Theorem 1 still require formal proofs. The two exceptional arm examples at p = 139 now have certificates for all cuts and all leaves. The original 39 studies retain their numbering and source hashes.

## Earlier results and their scope

The direct separator lemma for three to nine tiles in Studies 01 and 02 starts at `Poly.Dissection`. The separate proof of `Five.lowerSix` excludes five tiles at every scale. The new six-piece exclusion leaves seven and eight unresolved in Lean. See [the new proof](audit/FIVE.md). See [the proof and cross-check](audit/SEPARATOR.md). Study 39 now includes the second theorem in its stated support model. See [the alternative rank argument](audit/GROUP-RANK.md). The third theorem is partial. See [the valuation review](audit/LEVELS.md) for the inputs still required.

Study 12, Theorem C now has a proof for every wheel size. See [the integer argument and dual correspondence](audit/WHEEL.md). The two general graph censuses still need formal verification.

The [613 reading copy](addenda/Hexagon-Studies-613.pdf) preserves the first 292 pages and all their original destinations. Its historical proof index begins on p. 293 and the four addenda on p. 295. The optional script addenda/reader.py uses PyMuPDF to generate this reading copy from the study PDF and the supplied addenda.

## Reading the evidence

* Start with 说明.md and audit/SECOND-READING.md. See index/statements.csv for the paper text and source lines. Index entries are statements or clusters of statements. The headings in index/sites.csv also point to informal results outside theorem environments. The index groups related claims in a work list.
* A proved row points to an end-to-end result in the stated mathematical model. A partial row identifies a remaining implication. An open row has no identified end-to-end proof in this pass. Older checks can still exist. The original evidence and limitations accompany the previous edition, especially companion/INDEX.md and companion/AUDIT.md.
* Poly and Plus include development files, input data and auxiliary proofs. The 2,418 non-root source modules are indexed by SHA-256 in index/replay.csv. This edition adds 204 to the 2,214 earlier modules. Entry points Poly and Plus are checked separately. A successful replay cannot establish the fidelity of a paper translation.
* The underlying statement Poly.Dissection uses integral support strips, elementary cells, pairwise noncongruence and the exact common area. The stronger distinct-spectrum test is only a sufficient criterion. The EqualGrid statements in Studies 05, 19 and 20 allow repetitions.
* Run `bash verify.sh` from this directory to verify the manifest, execute the independent checks and build and replay all modules. For Lean alone use `bash src/check.sh --all`. A fresh build can take time, particularly the large finite blocks. No compiled objects are distributed.
* SHA256SUMS covers the supplement. index/edition.csv identifies the frozen TeX originals relative to the patched repository. The source and coordinate license for the external rectangle tiling is retained at src/LICENSE-Mondrian.txt.

The new audits use separate calculations and replay, with no claim of independent human peer review. The mathematical papers remain research drafts. The working edition does not certify all 39 papers.

## Locating an individual proof

The 1185 modules include data blocks and subsidiary proofs. See index/declarations.csv for 2,894 references to 2,805 distinct names, with types and axiom dependencies in index/Claims.txt. The checked references cover 103 of 122 items. Of those, 81 have proofs in the stated model, 21 are partial and 1 is a conditional count. The other 19 have no complete match. The 651 heading locations are a separate navigation aid. The row count gives no percentage for the full mathematics. See index/release-zh.csv and index/outstanding-zh.csv for the 39 study records and 41 unfinished items.

## Build observations

The six-piece sources include a command that constructs kernel-checked proof terms for the large decision tree. A few unused premises, simplification arguments and binder names produce linter warnings. The retained comparison words can contain hypotheses unnecessary for a specific leaf. All named entry results pass the axiom check.

Lean 4.28.0 reports two unused hypotheses in the 131 area exclusions. The two implications at FiveWall01, lines 6 and 32, retain the separation words used by their callers. The proofs only need subsets of those hypotheses. The checks of the referenced declarations use only the standard axioms listed in Claims.txt. The standalone [suffix audit](audit/suffix.py) additionally checks the polynomial and nonsquare rows of Study 29.

## Reproducing the census

The complete audit also needs Python 3.11 or later, SymPy 1.14.0, GNU g++ with C++17, OpenMP, signed 128-bit integer support and -ftrapv, and temporary disk space for the generated data. See audit/SIDE-504.md for the two enumerations, independent arithmetic and shared inputs. After the per-file kernel replays, index/Roots.lean calls replayFromImports on the Poly and Plus entry modules separately. Finally the declaration and axiom report is regenerated and compared with index/Claims.txt.

## Whole-project dependency check

[AuditAll.lean](index/AuditAll.lean) uses Lean's dependency collector
over the declarations of the Poly and Plus modules in the checked
environment. The [per-module output](logs/axioms63.log) lists the module,
total declaration count and theorem entry count. The theorem entries
include generated equations and auxiliary lemmas. They are unsuitable
for counting paper results. Across both theorems and other entries the
only axiom dependencies are propext, Quot.sound and Classical.choice.
This supplements the named statement checks and kernel replays. It does
not test the accuracy of a translation from a paper into Lean.
