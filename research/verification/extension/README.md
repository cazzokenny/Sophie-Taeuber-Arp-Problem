# Triangular faces and links of tiles

The [Lean source](FaceCycles.lean) supplements items 01.01 and 02.01 of the private 2602 edition. The 2,602 core modules have their own index. The additional file here contributes 1,449 lines, with a separate list of [86 named results](references.csv) and a [transcript of their types and dependencies](claims.txt). See also the [proof supplement](../audit/Study01-02-Networks.pdf), sections 10 and 11.

## Entry points

* `Fan70.seven`, `Fan70.eight` and `Fan70.nine` take a dissection in the integer triangular lattice model. `Fan70.extract` accepts the whole range from seven through nine. No additional face labels or geometric embedding are supplied by the caller.
* `Face70.loop` gives the cyclic order of incident tiles at an interior junction. `Face70.bothFaces` and `Face70.unique` assign the two orientations of a contact to different faces, allowing the exterior face.
* `Fan70.Complex` packages the conclusions. Inserting a fan in each local polygon yields 2k − r − 2 triangles, where k is the tile count and r is the outer cycle length. Each directed edge has exactly one incident triangle or outer step. The triangles have distinct vertex sets. They are connected by common edges even after the exterior is discarded. Every nonempty subfamily has a free edge.
* `Fan70.spine` records the effect of deleting one free edge per triangle. The remaining k − 1 edges suffice to test consistency of labels at all corners. Splitting a tile with disconnected link would require these edges to connect k + 1 labels. `Fan70.noPinch` rules this out. `Fan70.Link` and `Fan70.links` then give a single cycle at each interior tile and a single path at each boundary tile.

These facts constrain the input to the disk enumeration. A proof that its recursion generates every possible input, the direction and metric checks, and the exclusions of the remaining candidates are still required. Both parent items remain partial.

## Replay

From the verification directory, build the core with `(cd src && lake build Plus)` using Lean 4.28.0. Then run `bash extension/check.sh`. The same step is included at the end of `bash verify.sh`. It compiles the supplemental module in a temporary directory, runs leanchecker and executes [Audit.lean](Audit.lean). The three transcripts must match the supplied files byte for byte. Two independent builds produced identical transcripts.

The audit traverses 312 declarations, including generated entries. Its 221 theorem entries and 91 other declarations depend only on propext, Classical.choice and Quot.sound. Fourteen dependency checks under `Fan70.extract` cover the core extraction and the new face and link arguments. The three specializations are also traced back to this theorem.
