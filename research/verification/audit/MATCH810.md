# Proof guide for Studies 10, 19 and 20

## One input from Study 07 changes the conclusion at P

The 798 report overlooked a suitable template already in the project. The six-page boundary note records the intermediate argument. Use the [seven-page update](Study19-20-Layouts.pdf) for the conclusion. The [boundary map](BOUNDARY.md) and [equality-case map](BCDE.md) locate the earlier steps. The original 39 articles are frozen. See [Claims.txt](../index/Claims.txt) for the exact types.

1. [TransferBoard](../src/Plus/TransferBoard.lean) reads the existing integer data through Exact.board false. For a rational point in the half-open unit square the two indices are the floors of its coordinates multiplied by the side D. Point membership is equivalent to membership of that indexed cell before scaling. This transfers exact coverage, including boundary conventions.
2. [TransferWitness](../src/Plus/TransferWitness.lean) checks the 24 rectangles at D = 4,435,200. Each area is 819,624,960,000. All 48 side values are distinct. The coordinates are due to platers and contributors. The [MIT notice](../src/LICENSE-Mondrian.txt) accompanies them. Transfer19.rational24 gives a unit-square template using the existing coordinates.
3. At P = 119,989,756,886,297 take m = 39,996,585,628,765. The [transfer](../src/Plus/TransferThreshold.lean) accepts 24 because 2 ≤ 24 ≤ L = m−68. The theorem Transfer19.instantiated produces two rational square tilings, each with m equal-area rectangles and with 2m jointly distinct widths. Transfer19.pinned gives the perfect layout with the prescribed pentagon and one other exception.
4. The [Study 20 D count](../src/Plus/FitTheorem.lean) uses the same square pair separately. Transfer19.families gives both families at one positive integral side. One has exactly two repeated pairs. The other is perfect. Transfer19.perfectLayouts spells out the latter family, giving at least (m−1)/2 = 19,998,292,814,382 classes. All tiles have equal area and are pairwise noncongruent. Two are pentagons, the rest are parallelograms. The unpaired edges are parallel and attain the relative bound 2/P. Layout comparison includes all twelve outer symmetries and arbitrary reordering. The count requires no enumeration of the large layouts or claim that all contain the prescribed pentagon in the fixed position. The analogous statement for other twin primes keeps its square hypothesis.
5. [board24.py](board24.py) checks all 156 elementary cells formed by coordinate cuts, all lengths and areas, the parameter identities and 80 smaller paired examples. The new information at P concerns the shape restrictions and multiplicity. General existence at P already follows from Study 07.

## Counting polygons with at most five sides

* [Study 10 supplement](Study10-Counting.pdf), 10.01. Let A ≥ 1 be integral determinant area and N = ⌈√A⌉. [Shapes10.missing](../src/Plus/MissingBound.lean) bounds the number of pairwise noncongruent integral convex shapes with a vanishing side slot by 6N(1 + ⌊log₂(2N)⌋)². The orientations use three lattice directions. Reflections are allowed. The argument applies even if A has square factors and needs no ambient tiling.
* 10.02. [Shapes10.corollary](../src/Plus/MissingSide.lean) uses cyclic lengths, counts a sublist of distinct shapes and states the neighbourhood estimate as a hypothesis of the size and side bounds. This leaves the analytic and geometric inputs of Study 35 to be justified separately.
* [missing.py](missing.py) checks 96,693 valid triples and a separate finite polygon search, grouping 11,460 oriented inputs into 1,695 classes. Both new scripts are recorded in the [audit log](../logs/recheck55.log).

## Scope of this edition

Four formerly incomplete entries now have proofs in their stated models. The specialization at P strengthens already matched entries. The [61 remaining rows](../index/outstanding-zh.csv) count groups of claims. Further checks of unindexed assertions, fidelity of the translations, manuscript integration, credits and independent review remain. No material was published.
