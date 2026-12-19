# Verification record

The claim-level summary is in [INDEX.md](INDEX.md). All commands and output below concern the archived data. Rerunning a search checks reproducibility. Recomputing from its output can test arithmetic without establishing completeness of that output. A Lean declaration establishes its formal statement, including every hypothesis in its type. The project has no certificate for the complete statements of all 39 studies.

## Proof checks

**Study 07.** The main project checks the finite range from 24 through 259, as well as the concrete grid witness for 73 pieces. [Separation.lean](bridge/Separation.lean) closes another part of the argument for every m at least 260. After clearing denominators, the arm lengths satisfy a product law proportional to k. The clipped sequence has product proportional to k F(k) where k F(k) = a k + b. The proof derives monotonicity and the two-step ratio law. It transports the inequalities at the top of one parity down to j. The main project's exact tables then rule out equality between g(j) and q u(i) at the matching parity, for i = 24 or 25 and 2 ≤ j ≤ i. Read the type of Poly.Lengths.CutData.separation for the positivity and initial bounds. Establishing the initial bounds for the geometric arms, excluding opposite parity, treating other indices and assembling the global dissection remain paper arguments.

**Studies 13–20.** Study 13 has two small calculations. The determinants and signed areas verify the proposed geometry. Telescoping the outer edge coordinates independently gives the linear obstruction. Lean checks numerical geometry, corner factorizations and contradictory signs. The passage to the two orientation components uses the definition in the cited article. For 14–20 the closing verification sections separate symbolic identities and finite checks from assumptions on the cuts. Review the exact types in Poly/Arms.lean. The Bézout witness and squarefree implications used there are supplied conditions. Earlier report 16 is retained in the historical archive only.

**Studies 21–23.** The full Twin rerun produced 2,815,119 graphs, 67,562,856 marked instances, 1,835 retained exact records and zero unresolved instances at order 23. The second reader in calc/rectangles.py extracts exact dimensions and a pair of equal widths per retained solution across orders through 23. The 4,376 rows of calc/record-map.csv specify the source line and positions. Drops checks the supplied pairs and Tables checks three layouts. Neither the graph generator nor the translation from raw records is a Lean theorem. The old shared-tile search in Mondrian-Seam was run in quick mode. The projected widths and the fixed 22-tile example are checked separately. Study 23 distinguishes histories from final layouts by comparing the actual parallel chords.

**Studies 24–34.** The companion proves equal-area width sufficiency for the integer support model. For 28–29, calc/cases.py reconstructs the supports and the shape classes of 23 layouts. Each Lean certificate checks rowOK and Balanced, exhibits congruences for the repeated pairs, and tests distinct spectra after deleting duplicates. The generic geometric interpretation is shared with Volume I. These witnesses are lower bounds on attainable diversity. Claims of optimality under restricted cutting rules rely on further reductions and computations. The 16-edge network has a separate exhaustive test of all 65,535 nonempty subsets. For the suffix tests, Lean checks 3,322 modular exclusions and 832 nonsquare tests from supplied lists. Enumeration of the lists is external. For the asymptotic papers the checks concern the indicated identities or finite data, not passage to an asymptotic estimate.

**Studies 35–39.** Transfer checks finite row algebra, the leading-term obstruction and selected cut and path inequalities. It does not establish H or B in Study 35. The number-theoretic inputs to Study 37 are cited in that article. For Study 38, the separate cube calculation checks 31 paired descents and 341 finite-field counts from the archived coefficients. The fixed-colour enumeration uses symmetry, with three choices of the initial colour. The geometric reduction and the rank theorem used with the local data are external to Lean. Frames proves selected polynomial identities, degree counts and inequalities. These are conditional on the hypotheses in the declarations. None by itself implies the existence of a receiver or of a repeated shape.

## Evidence files

| File within audit/ | Scope |
| --- | --- |
| all-kernel.log | Build, printed dependencies and individual replays of 42 modules in the companion. |
| Separation.log | Separate compilation and replay against the first volume. |
| cases.log, rectangles.log, aux.log | Dissections, retained network records and seam and cubic checks. |
| network.log, tails.log | Subnetwork test, 139-tile changes, modular and square tests. |
| independent.log, cube.log | Arithmetic bounds and local arithmetic tests. |
| historical-scope.csv | Earlier record for 73 packages with the commands and scopes used then. One checkpoint was superseded. Selected checks are described as such. |
| Trio-new.log | Additional search of the new three-cut branches. Reused branches are covered by the earlier two-junction run. |
| Twin-full.log | Reproduction of the full Twin search including the rectangle scan through order 23, and prime orders 59 and 61. |
| Hexagon-Core.log, Hexagon-Corner.log, Mondrian-Rigidity.log | Additional archived runs. A transient directory name in the last log was suppressed. |

The complete original programs for these historical reruns are in the separately retained archive. The new Python checks, the two Lean projects and the bridge are reproducible from the patch itself. The legacy baselines and new evidence should be read together. The records document the current level of verification and do not certify every historical claim.
