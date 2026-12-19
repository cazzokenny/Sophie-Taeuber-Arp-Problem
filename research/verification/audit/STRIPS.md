# Narrow sectors, a first full Y and prime powers

The [supplement](Study15-16-Strips.pdf) and its [source](Study15-16-Strips.tex) cover three related questions. The eight inputs come from [the row data](../src/Plus/NarRows.lean) at P = 119989756886297. The study numbers below refer to [the index](../index/statements.csv). This private supplement preserves the earlier manuscripts.

## Proofs and outstanding hypotheses

| Item | Lean declaration | Exact scope |
| --- | --- | --- |
| 15.02 | [More67.maximum and More67.lastWeight](../src/Plus/More67One.lean) | With at most one counted cut the sharp maximum in the counted trace model is k − 1. A counted cut is a full Y or a chord parallel to the bases in a trapezoid. |
| 16.02, 16.03 | [More67.rationalDelay and More67.delay15](../src/Plus/More67Result.lean) | A full Y directly after alternating unit strips needs at least 15 strips and at least 16 if the first preserves width. The initial box has original width and weight k − 1 or k − 2. The upper endpoint 1023 remains unproved in Lean. |
| 17.02 | [More67.noEarlyJunction](../src/Plus/More67Result.lean) | Excludes that prefix, with no limit on later cuts. At every position the two distinguished weights satisfy i ≥ 2 or j ≥ 3. The full late-position exclusion remains open. |
| 15.01 | [More67.Scale.fromJunction](../src/Plus/More67Physical.lean) | The integer width route and Y equations imply S ≥ 185655063, the scale threshold and two distinct prime factors of S below k. |
| 15.01 | [More67.Scale.alternative and powerReduction](../src/Plus/More67Finish.lean) | A first-cut event after a peeled box yields the scale restriction or the residual search. A prime power imposes an additional divisibility condition. The finite search and extraction of this event from a perfect dissection remain separate steps. |

The 16.01 and 17.01 maxima at two and three counted cuts remain partial. The conclusions for the eight sectors do not imply a result about arbitrary cuts or arbitrary hexagons.

## The one-count argument

The model records the child dimensions, integral weights and area equations left after the sector's triangle exclusion. AtMostOne includes the length test and either a Free or a Once record. Shape keys distinguish boxes from trapezoids. The [counting proof](../src/Plus/More67Shapes.lean) removes duplicate keys, proves the resulting list has the desired cardinality and carries over the previous lattice witness. The lower bound has a recursive cut tree, a cover and labels. There is no new classification of arbitrary planar diagrams into these records.

The reduction in Count15 turns distinct keys into a rational root of one of six equations. The [branch proof](../src/Plus/More67Path.lean) tracks all alternating widths. Its endpoint More67.impossible excludes Possible directly. Count15.criterion with its previous Cleared hypothesis remains available to old callers. The new result does not use that criterion.

* The enlarged ranges cover 12,326,892 indexed positions, including 24 extra endpoints. The 75 short blocks contain 12,900 polynomial tests over 305,704 residues. The quadratic branches also use the [square-class tests](../src/Plus/More67Square.lean).
* For a long cubic branch, [forced divisors](../src/Plus/More67Risk.lean) and [an upper estimate](../src/Plus/More67Window.lean) are incompatible. There are 153 prime blocks and 24 lists covering 837 intervals, with 61,604 prime occurrences and minimum endpoint slack 6.
* [The unrestricted early Y proof](../src/Plus/More67Delay.lean) allows arbitrary positive integral child weights consistent with the remaining weight. Its 144 nontrivial widths yield 7,703,960 divisor occurrences. The cube bound leaves 467,059 in 566 certificate blocks. Exactly 307,131 congruences are soluble, with zero solutions in the open geometric interval. These counts include repeated divisors across distinct widths.

## The scale argument

The starting side is 4PkS. The [width path](../src/Plus/More67Width.lean) begins with a box of weight strictly less than k. Each step either preserves the width or multiplies it by the ratio of retained to previous weight. The proof keeps two factorial divisibilities until reducing the fraction. Its coprime numerator and denominator have product dividing k!.

For the [integer Y equations](../src/Plus/More67Raw.lean), cancellation of a common cube before using coprimality gives integrality. The [factor argument](../src/Plus/More67Height.lean) gives U = EF with E and F coprime, E ≥ 17725437 and F ≥ E. The [scale argument](../src/Plus/More67Scale.lean) leaves a nontrivial divisor of gcd(S,(k−1)!) after removing any one prime. The least of the eight resulting bounds for 4PkS is 2879754264695600474040784576.

For a chord, [selection of an end](../src/Plus/More67Section.lean) starts with the old bases, section length, two heights and the area equalities. The [geometric bounds](../src/Plus/More67Outer.lean) give a primitive triple. The [three gcds](../src/Plus/More67Chord.lean) yield U = uvw with pairwise coprime factors and a = Au², b = Bv², c = Cw². If U exceeds six trillion then removing any one factor leaves a product with square above three trillion. The remaining [Search definition](../src/Plus/More67First.lean) records the exact bounds for smaller U. More67.Scale.fromEvent explicitly takes the exclusion of those records as a premise.

## Two independent traversals for the prime-power subcase

If S is a prime power, More67.Scale.powerReduction gives q < k and a divisor d of k with d ≥ 4211, either uw or vw. Set d = yw and call the other factor x. The two traversals search a superset. They use both orders of the base sums and do not require x itself to be a prime power.

1. [Python](power_check.py) starts with the 42 row divisors counted with multiplicity. It considers 25,990,866 coefficient pairs, with immediate rejection of impossible ranges. For fixed y, write the sums as Ay² and Bx². The gap gives the integer window around the square root on page 11. The last step solves a linear congruence for the old weight.
2. [C++](power_scan.cpp) starts with x. It visits 73,778,833 factor positions, bounds the sums directly and scans parent weights using wide integer arithmetic. It uses neither the square-root window nor the modular inverse from the Python implementation.
3. Both [first](../logs/power67.log) and [second](../logs/factors67.log) runs return just one pre-weight record. At k = 1575863 the sums are 523874329906 and 523874276890. Their integer combinations are even but the required difference is 139788066772536005. [Controls67.powerParity](../index/Controls67.lean) proves the two contradictions. The claim that the list exhausts the subcase is still computational. The full six-trillion search covers more cases.

## Reproduction

From the verification directory, run the following independent checks. The separate second traversal uses a C++17 compiler with 128-bit integers. The standard verification script runs the Python checks.

```sh
python3 -B audit/strip_check.py | diff -u logs/strips67.log -
python3 -B audit/power_check.py | diff -u logs/power67.log -
tmp=$(mktemp -d)
g++ -O3 -std=c++17 audit/power_scan.cpp -o "$tmp/scan"
"$tmp/scan" | diff -u logs/factors67.log -
```

Run `bash verify.sh` for the standard suite, including a rebuild, non-root kernel replay, both roots, the full dependency census, the [proof traces](../index/Trace67.lean) and the six groups of regression tests. The trace walks actual proof references within More67 and stops at older imports. The [execution summary](../logs/session67.log) distinguishes the checked source inventory from the two compiled outputs. The statement index links 3,449 references to 3,215 distinct declarations across the series.
