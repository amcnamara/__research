# Which prescribed girth covers survive in the signed print

December 15, 2026. Family 947. Comparison for [the prescribed girth substitution](preserving-every-cover-at-each-prescribed-even-girth.md). [Public reading and checks](../experiments/reading_three_girth_ports_from_the_signed_rare_rows.py) · [earlier permutation tables as input](../experiments/checking_signed_choices_on_the_reported_prescribed_girth_tables.py).

**Decision.** Treat both complexity classifications as prior work. The November construction preserves each exact cover once. In the project's compact signed print a separate multiplicity appears. On both sets of finite controls the signed rows themselves reveal the hidden replacement sets. Compressing these sets restores a small cubic calculation that produces actual words.

## Prior overlap

[Döcker, Dorn, Van Santvliet and Willger, version 1, November 23](https://arxiv.org/abs/2611.31145v1) is the sole version listed at the check. [Corollary 6.7](https://arxiv.org/pdf/2611.31145v1#page=23) gives decision and counting hardness on the three-partitioned linear source with 3-connected incidence graph. [Proposition 8.2](https://arxiv.org/pdf/2611.31145v1#page=32) identifies assignments with matchings by interchanging the roles of elements and triples. [Corollary 8.4](https://arxiv.org/pdf/2611.31145v1#page=33) gives the resulting matching statement. Linearity excludes incidence four-cycles and by itself supplies no prescribed longer girth. [Question 9.1](https://arxiv.org/pdf/2611.31145v1#page=35) asks for the exact value $2r$ for each fixed $`r\ge4`$.

Searches under 3DM, cubic exact cover, high-girth positive exact-one and the paper number led first to the [settled entry 275](https://isitsolved.com/posed?status=settled#p275). That label includes claims. A [tracker search by the arXiv number](https://isitsolved.com/api/claims?q=2611.31145) identified [claim 2110](https://isitsolved.com/claims/2110), marked claimed with no Lean verification. The decisive evidence was [the written argument, sections 1–4](https://github.com/kolinhuang0427/open-math-results/blob/4b2f97a9d9ae2fe971a91fdbc8f9bf414ed4acff/targets/docker-2611.31145-cubic-3con-3dm-girth/PROOF.md). The commit is dated November 28 at 16:51:55 UTC. Its proof blob `f8a2570d16d733ba045b759908b4a8751ee640b5` is unchanged at `313fcff443d5470f67193aefae7e4f8baecf1ca0`. The [internal audit](https://github.com/kolinhuang0427/open-math-results/blob/4b2f97a9d9ae2fe971a91fdbc8f9bf414ed4acff/targets/docker-2611.31145-cubic-3con-3dm-girth/AUDIT.md) records corrections. This comparison grants that result. The finite tests below do not independently validate the whole existence proof.

The prior argument joins two odd cycles using conditioned permutations to force one assignment on a subformula. This sets a family of variables to zero in subdivided edges of a bipartite graph with one vertex deleted. A prescribed cycle remains inside the piece. The three neighbours of the deleted vertex then agree, with just one extension for either bit. Sections 3 and 4 require 3-connectivity after adjoining the deleted vertex and preserve vertex connectivity by substitution. Every crossing cycle needs at least two pieces, with internal distances at least $`2r-2`$ and four external incidences. The gadget can be fixed separately for each $r$. All these points match the two questions including parsimonious counting. No polynomial dependence on a variable girth parameter is implied.

One check of the asymptotic estimate can be made symbolically. In Lemma 1 of that argument let $E$ be the displayed base-two exponent and put $`t=\alpha/(2-\alpha)`$. Expanding the entropies and differentiating gives

```math
 E'(\alpha)=\log_2(32t^2(1-t)^4)
 \le\log_2(512/729)\lt0
 \qquad (0\lt\alpha\lt1).
```

Indeed the maximum of $`t(1-t)^2`$ is at $`t=1/3`$. Since $`E(0)=0`$ by continuity, every tail bounded away from zero has a uniform negative exponent, enough even with any fixed polynomial loss in the pin count. The different planted distribution in the [project proof](preserving-every-cover-at-each-prescribed-even-girth.md) also transports degree and probe certificates. That distinguishes the later investigation from the classification.

## A public test using two of the three shores

Start with [the compact signed reader](rainbow-matchings-on-the-two-pure-shores-of-the-compact-sat-source.md). It requires the graph of rare rows to be connected. For each numbered triple regard its first two incidences as the endpoints of an edge of this graph. The third coordinate is still used when checking the candidate pieces. The layer to find has one piece per old triple, all of a common *unknown* size bounded by a fixed cap.

A sufficient hypothesis is that the old graph on these two shores is 3-edge-connected. In every copy delete the outside incidences and keep the edges between internal first- and second-shore rows. Require this graph to be connected and bridgeless. In the full projection the copy replaces an old edge, with one connecting edge to each of the old endpoints. The third port, which misses an internal occurrence on the third shore, is an internal projected edge.

Use the [fundamental cycle columns](recovering-three-edge-attachments-of-numbered-prism-matchings.md#recognition-before-contraction). A bridge would give a zero column. In a connected bridgeless graph two distinct edges have equal columns precisely when their deletion disconnects it. Indeed, their pair then has even intersection with every cycle, which characterizes cuts by summing the fundamental tree cuts. The reader tries all pairs in all equal classes. Record the set of numbered triples incident to the vertices on each small side, retaining the two connecting edges. Group by the number of recorded triples.

Under the sufficient hypothesis the size of a full piece recovers exactly those pieces.

* The two connecting edges of each piece form a cut, leaving the rest connected because deletion of an old edge keeps the old graph connected. Their outside alternative touches more than a piece.
* Removing one edge from each of two different replacements leaves both interiors connected. Even if each loses its connection between old endpoints, those old vertices stay connected by the hypothesis. Each interior retains an attachment. Thus this is no cut.
* Any other cut pair in one replacement isolates a proper part of its interior. The rest of the graph outside that replacement stays connected. If an attachment is removed and one interior edge is removed, the interior stays connected to the other end. For two removed interior edges, both attachments stay with the outside, so the isolated side misses both connecting triples. In particular it cannot supply the full size.

On an arbitrary accepted input the reader checks an actual partition. Every shore row must lie entirely in one piece or meet three distinct pieces. Each piece must have exactly one external port on each shore, all distinct. Enumerate the internal exact covers with these ports left open, testing for just two solutions with boundary words 000 and 111. Every variable has an internal use, so branching on the next uncovered row lists every assignment exactly once. Collapse each piece to a single triple connecting the three external rows. This gives a bijection on covers, with explicit reconstruction in both directions, regardless of which accepted size worked. Run the [cubic reader](which-colour-survives-the-cubic-equations-on-a-signed-choice.md) on that smaller list. If its rank or cost test fails, the trial can be declined.

The cycle columns, all candidate pairs and the checked partitions cost polynomial time. For fixed piece cap $B$ enumeration costs at most $`2^{O(B)}`$ per piece. The implementation uses 361. No external ports, root labels, or choice of a correct decomposition are inputs to the reader. The proof of soundness uses the checked partitions, so there is no need to infer an infeasibility answer from a missing decomposition.

## Two different counts

If the old incidence equations over the binary field have homogeneous nullity $d$, a piece has internal nullity $k$, and the number of old triples is $m$, the new nullity is

```math
 d+m(k-1).
```

Indeed, summing the internal homogeneous rows of each shore gives the same sum of all local coordinates except its missing port. The three port values therefore agree. The difference of the two internal covers hits value one, so projection onto that bit is surjective with a kernel of dimension $`k-1`$. The external rows apply the old equations to these common values. In particular the parity dimension can grow substantially even though each old cover has exactly one new cover.

For the actual print with $q$ elements on each shore, one rare site per triple is true precisely for the chosen triples. In each third-shore group the chosen site forces its two majority bits to zero. In the cyclic order the next pair has first bit one and the previous pair must be nonzero. The two remaining second bits cannot both vanish. If the next second bit is zero, there are two previous pairs. Otherwise there are three. Groups are disjoint in the majority bits. Thus a cover gives $`5^q`$ full assignments, a known factor with polynomial bit length. This uses the same majority count as the [parallel query calculation](how-many-spare-labels-must-move-to-answer-a-signed-query.md). To retrieve the cover count from a signed count divide by that factor. The cover correspondence alone does not imply a parsimonious transfer to signed words.

## Signed replay

The two [project controls](../experiments/testing_unique_matching_extensions_at_girth_eight_and_ten.py) start at 126 triples. The named girth below belongs to the expanded triple incidence graph. The subsequent signed print has its own small repeated scopes. Permute names, negate individual sites consistently, reorder clauses and permute literals using seeds 37 and 38. Read only those clauses. Check the hidden map after recovering a partition and the solutions. The third and fourth columns give the uniform piece size and the number of printed clauses per sign.

| Source triples | Girth | Piece | Clauses | Binary dimension before and after | Covers |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 126 | 8 | 49 | 30,870 | 280 to 28 | 35 |
| 126 | 10 | 112 | 70,560 | 154 to 28 | 35 |
| 9 | 8 | 265 | 11,925 | 29 to 2 | 3 |
| 12 | 8 | 265 | 15,900 | 38 to 2 | 0 |
| 9 | 10 | 361 | 16,245 | 29 to 2 | 3 |
| 12 | 10 | 361 | 21,660 | 38 to 2 | 0 |

In each trial there is exactly one repeated pair of columns per old triple, with no larger classes. The internal parity dimensions in size order are 3, 2, 4 and 4. The table evaluates the dimension formula above. On the project controls the [older contraction](../experiments/undoing_public_ports_before_choosing_a_signed_triple.py) requires a shore size divisible by five. Neither 2058 nor 4704 is divisible by five, and before compression both nullities exceed the implementation's 36-coordinate budget. Both new reads give 13, zero and 22 for the first three old trials. All 140 representatives on the project signs and 12 on the earlier signs have zero loss. The larger project signs also pass the selector probes. The separate shortened checks each use 3,144,952 positions and the heavy check declines. The odd and fixed 2,048-assignment checks pass.

Run the public reading script above with Python 3.14. For the four external rows of the table, pass a local copy of [the pinned data file](https://github.com/kolinhuang0427/open-math-results/blob/4b2f97a9d9ae2fe971a91fdbc8f9bf414ed4acff/targets/docker-2611.31145-cubic-3con-3dm-girth/verify.py) to the second script. It checks the SHA-256 digest and reads just two literal permutation tables without running external code. Section 5 of the November argument describes both short bases as having nine variables. The negative in the accompanying verifier actually uses twelve, reflected here. The finite description error has no bearing on the general reduction.

Thus the published high-girth constructions leave a way to recover and test a smaller source on these controls. No transfer is claimed for a disconnected rare projection, a large irreducible remainder outside the cubic test, or arbitrary signed satisfiability. Both the unconditional and the external-premise class goals remain open.
