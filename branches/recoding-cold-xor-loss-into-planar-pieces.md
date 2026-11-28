# When recoding cannot make the cold loss a small planar calculation

The marked planar histogram and residual trellis give an exact source sampler on some connected proper formulas with extensively many cubic terms. The following connected gap instances rule out extending its parameter guarantee to all inputs by changing parity coordinates, branching on a few parities or splitting the retained terms among more planar pieces. The obstruction already occurs on a family whose SAT decision is easy once its signs are read. [Constructive algorithm](marked-planar-histograms-for-omitted-clause-parities.md) · [Source family](uniform-packet-failures-on-redundant-xor-clauses.md)

## Scope and bounds

Take the established tripartite packet matrix with \(r\) rows, \(n=r/8\) original bits and every subset of at most \(d=\lfloor r/2^{24}\rfloor\) rows independent. The family exists for arbitrarily large \(r\). Four proper clauses per signed row give \(m=4r\) and at most 96 occurrences per variable. In eighth-cost units the native loss is
\[
 8V_y(x)=4r-4\sum_{i=1}^r(-1)^{y_i+D_i\cdot x}.
\]
Use either a consistent signing or the published signing farther than \(r/4\) from the image. They are opposite promises on the same scopes. The independence property is the only special property of the matrix used in the width proof.

Allow any \(k\le d/128\) independent affine parity pins on a nonempty branch, any invertible affine coordinates on that subcube, and deletion of coefficients of total absolute eighth-cost at most \(3r/4=3m/16\). At clause weight \(2^{-256}\), this is the published sufficient budget for additive \(6m\) bits of log-partition error. Each surviving character is assigned to a retained planar pair graph (singleton fields use a common reference) or to the residual trellis. Even the best residual ordering has width at least \(2d/3-k\), and its rank is at least \(d-k\). Thus neither residual algorithm in the published time bound supplies a polynomial certificate on this family.

More generally allow a subcubic tree of pieces. Each leaf holds a subset of characters that can be represented by a simple planar graph's edge differences under a rank-preserving choice of parity coordinates for that piece. Singleton leaves are allowed; the coordinates may differ between leaves. At each edge measure the dimension of the span common to the directions on its two sides, in the actual pinned quotient. Some edge has width at least \(d/12-2k\). This rules out a logarithmic width guarantee for stitching planar pieces by explicitly tabulating all shared parity values. It leaves open compressed messages, hidden-spin constructions and estimates whose error exploits cancellation beyond the absolute-coefficient deletion budget.

## What pins and planarity can remove

Quotient the character vectors by the span of the \(k\) pinned directions. Affine right-hand sides and changes of origin can change coefficient signs. Distinct quotient vectors remain distinct Walsh characters. Group equal images, adjoining a distinguished formal zero to the group whose image vanishes. Join each group by a tree and label its edges by the sum of the two original rows, or by one row at an edge incident with zero. Every label belongs to the pin span. If there were \(k+1\) such edges, they would involve at most \(2(k+1)\le d\) original rows for sufficiently large \(r\). Those rows are independent. The incidence vectors of forest edges are independent, even when the single zero vertex's coordinate is dropped. Consequently their \(k+1\) labels would be independent inside a \(k\)-dimensional space. At most \(k\) forest edges exist. Removing every original row in a collision or with zero image costs at most \(2k\) rows.

Every other coefficient still has absolute value four. The allowed deletion can remove at most \(3r/16\) more. There remain at least \(M=13r/16-2k\ge3r/4\) clean rows (use the actual larger count when available). Adding any further directions to either side of a cut cannot reduce its intersection dimension.

For distinct edge directions of a simple planar graph, the rank is the number of nonisolated vertices minus the number of nontrivial connected components. This remains true when the common reference spin is fixed. On each connected component the Euler edge bound, including the one-edge case, gives at most three edges per rank dimension. The same bound holds for any subset of a leaf, and survives a rank-preserving recoding. One planar part therefore consumes at most \(3n\) clean rows. The residual contains \(L\ge 7r/16-2k\ge3r/8\) clean rows.

In any order of those \(L\) original rows, split them into \(\lceil L/d\rceil\) consecutive blocks of length at most \(d\). Each block is independent before pinning. The sum of its rank overlaps with the preceding spans is \(L-\operatorname{rank}(\text{rows})\ge L-n\). The first overlap vanishes. A prefix/suffix cut thus has width at least \(d(1-n/L)\ge2d/3\). The image of that intersection loses at most \(k\) dimensions under projection. Reinserting other residual terms into the order leaves a cut containing both projected subspaces. Any \(d\) of the selected rows also retain rank at least \(d-k\).

## Any tree of planar pieces

Give each leaf weight equal to its number of clean rows. Detach every leaf of weight greater than \(d/2\) as one component. Root the remaining tree at a subdivision of an edge, or at a leaf edge before cutting, with zero weight at internal vertices. From the bottom up cut off a remaining subtree when its accumulated weight first reaches \(d/2\). Each child contributes less than \(d/2\) by that point, so every such component has weight at most \(d\). Keep the remainder at the root. Zero-weight branches may be discarded. The \(f\) cut edges each detached at least \(d/2\) distinct rows, hence \(f\le2M/d\).

A detached heavy planar leaf has rank at least its weight divided by three. In every other component all its original rows were independent, so their projected rank is at least its weight minus \(k\). The sum of component ranks is at least \(M/3-(f+1)k\), while their union has rank at most \(n\). When rejoining two adjacent components, their rank overlap lies inside the intersection across the corresponding edge of the original tree. Merging along all cut edges costs at most \(fW\) in rank, with \(W\) the largest such width. Thus
\[
 fW\ \ge\ M/3-n-(f+1)k .
\]
For large \(r\) the stated bounds preclude \(f=0\). Since \(M\ge3r/4\) gives \(M/3-n\ge M/6\), division yields \(W\ge d/12-2k\). This argument applies to branching rules that choose subsequent pins adaptively, on each nonempty branch of the stated codimension.

## What survives after algebraic decoding

With complete signed packets, Gaussian elimination decides consistency and produces a perfect old word whenever one exists. On the connected packet promises this decides the cold physical bit via the neutral reduction at every original strength and order. A far signing is inconsistent, and the gap promise is essential to infer its cold bit from inconsistency. This operation can avoid computing the cold partition.

An extensive visible affine subsystem can also coexist with the original SAT difficulty. Given any proper perfect-completeness gap formula \(F\) with \(s\) clauses, use the NO loss promise \(3s/32\) from Håstad's theorem with \(\epsilon=1/32\). Make eight copies of each clause on the same variables. Let \(a_i\) be one old variable in clause \(i\). With fresh \(v_0,\ldots,v_s\), append four proper clauses printing \(v_{i-1}\oplus a_i\oplus v_i=0\) for each \(i\). Every old component now meets the chain and the whole instance is connected. Its \(12s\) clauses include \(4s\) packet clauses. For every fixed old word, every chain failure vector has precisely two completions, one for each value of \(v_0\). Hence
\[
  \min V_{\rm joined}=8\min V_F,\qquad
  Z_{\rm joined}(\eta)=2(1+\eta)^s Z_F(\eta^8).
\]
The joined NO minimum is at least \(3s/4=(12s)/16\); YES remains perfect. Enforcing all designated packets leaves every original assignment available. After dividing out the known factor, the full cold score still depends on the original formula. A promise-wide shortcut needs to solve or bypass that residual. [Håstad, Theorem 6.5](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf) · [Neutral physical transfer](finite-clause-penalties-on-neutral-path-parities.md)

## Finite checks

Run the following with Python 3 and NetworkX.

    python3 -B experiments/check_recoded_planar_packet_cuts.py

The checker exhausts all 1,023 one-parity pin spaces of two disjoint six-row circuits; the worst pin spoils exactly two rows. On the 120-packet fixture it erases 22 rows, recodes surviving directions in 24 star or path bases, and tests planar packing, 72 residual orders and 48 trees. The sampled planar pieces contained 13–16 rows, and the measured residual and tree widths were 13. The all-orders theorem uses growing matrices; these measured widths refer to the tested finite decompositions. Literal enumeration of 4,608 extended assignments on two old formulas checks the chain multiplicities at every loss, including a disconnected old input and the eight-corner NO formula. [Checker](../experiments/check_recoded_planar_packet_cuts.py)
