# Study 02 · Rechecking the finite search

The statement requires both a minimum side and a classification at equality. This audit separates the geometric reduction, the enumeration, the arithmetic exclusions and the final candidate test. It uses the private manuscript and the six input files from the original Side-504-proof archive in original504. The new readers are in this directory. All of the comparisons concern the actual finite sets or exact integer calculations, except the column totals in grid.py, which only check transcription.

## Disks

The first enumerator removes a boundary triangle and splits the boundary or exposes a new boundary vertex. Screen.Disk.enumerate proves both directions of the recurrence for its inductive certificates, with a depth bound of r+2g−2. The proof does not take a spatial subdivision and derive one of these certificates.

The second enumerator in flip504.py starts with a polygon fan. It inserts a vertex in each possible face and explores diagonal flips. To check why this works, fix an interior vertex of degree at least four. Its link is a simple cycle. If no edge at the vertex can be flipped, all chords joining a pair of neighbours two steps apart in the link already occur on the other side of the link. Two such chords alternate and therefore cross on that side, which is impossible. One can thus reduce the degree by one and repeat. When the degree is three, remove the vertex and fill its link. This reduces the number of interior vertices. With no interior vertices, flip diagonals to extend the fan at a chosen boundary vertex until all the triangles contain it. Reversing these operations gives exactly the two types of moves in the new reader. Intermediate triangulations of low degree must be retained. Only after this phase does the reader filter by the minimum interior degree and delete admissible edges to recover faces of lengths three through six.

The readers use different boundary encodings. For comparison, put each output in a common normal form by trying both senses of the boundary and all starts that minimize the incident-degree sequence. Assign internal numbers on a depth-first walk. Sort the cyclic face words and take the least resulting list. Equality of words supplies the vertex bijection and oriented faces. For each boundary length the two sets agree by exact set equality. The SHA-256 digests in flip504.log are for later comparison. They are not used to decide equality.

## Directions and coordinates

The original direction search uses successive angle gaps at each junction. directions.cpp instead chooses subsets of six rays containing an anchored ray and reads the consecutive differences. It matches the opposite ray on a visited neighbour. The second search uses its own visit order and computes symmetries by extending the image of a directed boundary edge across successive faces. A flat continuation is detected by propagating rays from the boundary inward. The two procedures compare sorted lists of complete gap words on each disk. Each trit is gap minus one and the word length is fixed on a disk. The program checks length at most 40, and 3⁴⁰ is less than 2⁶⁴. No hash equality is involved.

| Outer cells | Disks at order nine | Matching direction assignments |
|---:|---:|---:|
| 4 | 298 | 103274 |
| 5 | 213 | 763521 |
| 6 | 190 | 2301142 |
| 7 | 186 | 3296832 |
| 8 | 263 | 2011473 |
| 9 | 255 | 295592 |
| Total | 1405 | 8771834 |

For the four disks at order five there are fourteen direction assignments. Each possible outer cell of weight five is tested, giving 62 systems. For every direction assignment the matrix check verifies the identity submatrix on the designated free variables, computes each internal displacement and checks that it is exactly a multiple of its assigned ray. This supplies the lower bound on nullity. A complementary rank computation on the original edge equations modulo a prime gives the upper bound, since a nonzero minor modulo that prime is nonzero over the rationals. The check starts modulo two, with 101 or 103 as alternatives. It also reconstructs supports by determinants, recomputes the strict rows and recomputes the arcs from signed displacements and turns. The transformation from the geometric problem to these data still requires the manuscript's arguments on incidence, connectivity, turns and separators.

## Integer screening

Screen.span follows by subtracting the two omitted corner squares from the doubled bounding rectangle. Screen.sumBound and Screen.row504 use a lower bound specified by an inequality of integer squares. The mixed inequality is proved directly with the rounded bound. No square-root routine or trial-point accuracy is required. Screen.combine propagates strictness through positive weights. Screen.boxRule includes the limiting strict-row case used by Study 01. Screen.coordinate fixes one coordinate and takes the full absolute-value bound in all other coordinates.

Screen.side derives divisibility by three from the actual common cell count of a nine-piece dissection. Screen.gridExact proves the equivalence between the raw fractions and the least common multiple test on reduced denominators. The grid reader also computes the count from Euler's totient function. Screen.empty and Screen.allFixed apply the interval and least common multiple exclusions at arbitrary input sizes.

The second arithmetic reader is inserted into a temporary copy of the search by side504.py. It recomputes tangent coefficients by applying the cyclic second-difference operator to the affine bounds instead of the trial vector. For each box exclusion it evaluates the individual inequalities at the maximizing corner before summing. For a coordinate projection it checks the two neighbouring grid entries at each proposed endpoint with the exact sign convention. Monotonicity suffices for the rest of the interval. It independently finds the first admissible multiple by stepping through multiples of the previous value. It uses the original optimizer's proposed multipliers. Thus it tests the certificate arithmetic independently of the original acceptance test while sharing the source of the proposed certificates. The checked executable uses signed overflow trapping.

| Order | All systems | Box | Empty interval | Excess denominator | Fixed |
|---:|---:|---:|---:|---:|---:|
| 5 | 62 | 32 | 30 | 0 | 0 |
| 9 | 8771834 | 8603452 | 168312 | 28 | 42 |

The last 42 records reproduce the original file byte for byte. Screen.fixed handles any positive integer multiple of the normalized entries and any reordering and dihedral orientation. From membership up to that scaling and symmetry, the dissection hypotheses and the bound on the side, it deduces the side is 504, the multiplier is one, and the layout belongs to one of the twelve classes. Poly.layouts504 provides the twelve actual examples and Poly.inequivalent separates them.

## From junction words to the table

The later proof in [CONTACT-ORDERS.md](CONTACT-ORDERS.md) removes the
assumption that a dissection already has the candidate coordinates up to
integer scaling. The support inequalities from a surviving junction
record suffice. The kernel verifies the converse as well.

## Scope

The second calculation supports the finite evidence in the paper. A complete Lean proof still has to show that every admissible dissection at side at most 504 meets a recorded order. Following the search would require extracting the disk and directions, certifying the finite filtering, and relating its output to the terminal words. The C++ and Python programs are outside the kernel. Neither the recurrence theorem nor the filtering rules assert that an arbitrary input system belongs to the enumerated family.
