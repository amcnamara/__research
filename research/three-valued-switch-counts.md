# Why a remainder modulo three counts two-colorings

Choose a collection of vertex triples. A proper two-coloring gives each vertex one of two colors and uses both colors in every triple. This is the monotone not-all-equal constraint. For a triple $(u,v,w)$, install a switch whose rails join $u$ to $v$ and $v$ to $w$. A coloring is proper on this triple precisely when at least one of its two rails crosses the cut between colors. [Schaefer's classification of Boolean constraint languages](https://doi.org/10.1145/800133.804350) · [Path and cut definitions](../PhysicalPnp/ClauseSyndromeReplicaColor.lean)

Install two copies of every such switch on the same junctions. A local Fourier factor is $3$, $1$ or $-1$. Squaring it modulo three gives zero when neither rail crosses and one in the other cases. At the all-even target all surviving colorings carry positive sign. If the hypergraph has $r$ vertices, the resulting physical count $N$ satisfies

$$
2^r N\equiv \#\{\text{proper two-colorings}\}\pmod 3.
$$

To make an actual two-terminal file, add an isolated switch on three fresh junctions. Request the two ends of its left rail. That switch must take its left position and then contributes exactly one choice. Setting it to left and every hypergraph switch to off gives an explicit common word on every file. For $m$ triples the emitted file has $2m+1$ switches. The public rails have distinct ends whenever consecutive vertices in each triple differ. [Encoded geometry, supplied word and volume theorem](../PhysicalPnp/ClauseTwoTerminalReplicaColor.lean)

Two five-vertex examples each use two triples and encode into 112 bits. They have the same known pin word. The first has 9 successful tapes and 18 proper colorings. The second has 13 tapes and 20 colorings. Multiplying the physical count by $2^5$ gives residues 0 and 2. On the seven triples of the Fano plane, the independent test finds zero proper colorings and 75,483 successful tapes. Exact zero of a color-count residue also occurs for a single triple with six colorings. [Kernel-checked matched examples](../PhysicalPnp/ClauseTwoTerminalReplicaColor.lean) · [Independent transfer-table and coloring census](../scripts/CheckReplicaMeters.lean)

## Removing a vertex that occurs only once

Attach a triple to one old vertex and two fresh vertices. Any proper old coloring extends in exactly three ways, so the new physical count has residue zero. With just one fresh vertex and two old ones, the two old colors determine whether that fresh color has one or two choices. Modulo three the extension factor is $+1$ for equal old colors and $-1$ for unequal old colors. If a parity sign has already been placed on the fresh vertex, summing it out instead enforces equality of the two old colors and attaches a signed weight. The Lean identity allows an arbitrary weight on every old coloring, so these local eliminations can be used inside a larger computation. The remaining case includes incidences where every vertex participates in multiple triples. [Exact leaf identities](../PhysicalPnp/ClauseSyndromeReplicaColorLeaves.lean)

## A second expression with three ordinary choices per triple

Select two of the three labeled positions at every triple and require every junction to occur an even number of times among the selected positions. Let $E$ be the ordinary nonnegative count of these selections. Then the coloring count is $(-1)^m2^rE$ modulo three. Repeated vertex names still have distinct positions. A four-vertex star realizes the local two-position requirement by perfect matching its remaining vertices, with one matching for each admissible selection. For arbitrary switch boards, all odd copy levels preserve the one-copy residue modulo three. Every positive even level gives a signed one-copy residue at a translated target. The incidence representation leaves an explicit counting problem on the core. A global planar or polynomial-time matching algorithm for arbitrary cores remains open here. [Even selections, local matching and classification of replica levels](../PhysicalPnp/ClauseSyndromeReplicaColorPairs.lean)
