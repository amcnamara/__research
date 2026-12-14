# Counting Hamiltonian square exchanges from a supplied cycle

A supplied Hamiltonian cycle in a simple three-connected cubic plane graph gives a determinant for the exact total weight of the Hamiltonian cycles obtainable by one simultaneous batch of square exchanges. All candidate squares enter the determinant, including overlapping candidates. A separate planar dimer computation bounds the weight of cycles outside this family and can certify the near-certain value of a queried edge, even when the supplied cycle has the opposite bit. On the prescribed-edge reduction's canonical seed, every cycle reachable by square exchanges misses exactly the same number of old pins. [Single-edge sampling promise and multiplicity compiler](sampling-seeded-hamiltonian-cycles.md) · [Canonical seeded pin instances](prescribing-planar-hamilton-edges.md)

## The signed chord determinant

Let $C$ be the supplied Hamiltonian edge set and $`M=E(G)\setminus C`$. A square is eligible if its four edges alternate between $C$ and $M$. Flipping its boundary exchanges the two used edges for its other pair. Distinct vertex-disjoint eligible squares always give a two-factor after simultaneous flips. Count final edge sets without rootings or directions.

Except for $`K_4`$, every four-cycle in this host is facial. A side containing off-cycle vertices needs attachments to at least three distinct boundary vertices by three-connectivity. There are only four third-edge ends in total. Hence one side has no off-cycle vertices. A diagonal on that side would consume two third-edge ends, leaving at most two attachments for any off-cycle vertices on the other side. For more than four vertices the empty side must therefore be a face. Handle $`K_4`$ by listing its three Hamiltonian edge sets directly.

Mark the midpoints of the two used edges of each eligible square along $C$, and join its marks into a chord. A used edge belongs to at most one eligible square: the unique matching edge at each endpoint forces the next edges in the square, and simplicity fixes the possible fourth edge. Give the marks their linear order after cutting the circle between marks. For square $i$ let $`a_i\lt b_i`$ be its two positions and use the skew matrix
```math
 K_{ij}=
 \begin{cases}
 1 & a_i\lt a_j\lt b_i\lt b_j,\\[0pt]
 -1 & a_j\lt a_i\lt b_j\lt b_i,\\[0pt]
 0 & \text{otherwise}.
 \end{cases}
```

For a vertex-disjoint set $X$, the number of circuits after these flips is $`1+\mathop{\mathrm{nullity}}\nolimits_{\mathbb F_2} K[X]`$, and its Hamiltonian indicator is also the **integer** determinant $`\det K[X]`$. To see both, attach an orientable band to a disk for each pair of marks. Each switch is the orientable reconnection: the two unused edges of its facial square can both be drawn on the same side of the Jordan curve $C$, and this selects the noncrossing pairing between the two cut edge intervals that changes the seed transition. The resulting surface boundary therefore traces the physical switched circuits. The band cores closed through the disk form an integral homology basis, and the signed intersection form in this basis is $`K[X]`$, up to a common orientation choice. On a connected orientable surface with $c$ boundary components this form has $c-1$ zero directions and the remaining standard unimodular symplectic pairs in an integral surface basis. Thus every principal minor of $K$ is zero or one. The empty minor is one. This is the orientable circuit-nullity construction. [Traldi on the Cohn–Lempel circuit-nullity formula](https://arxiv.org/abs/0903.4405) · [Signed intersection proof for circle words](symmetric-rank-one-detectors.md)

Overlaps do not require guessing a disjoint subfamily. Two distinct eligible squares meeting a vertex necessarily share its matching edge. They cannot share a used edge, or both matching edges, since two distinct faces of a polyhedral embedding meet in at most one edge. At each endpoint of their common matching edge their two marked used edges are consecutive on $C$. This gives two adjacent pairs of marks, one pair per endpoint, with no other marks between the partners. The two chords do not interlace: the interiors of these two faces lie on the same side of $C$ as their common matching edge, so their chords can be drawn disjointly across their respective face interiors on that side. Every other chord interlaces both or neither. Consequently the two rows agree modulo two, even on their own columns. A principal minor containing both is singular modulo two and its integer value must be zero by the surface argument. Also, flipping both would give degree zero at the shared endpoints; the overlap cannot make a physical two-factor. Distinct legal settings yield distinct edge sets by the used-edge marks.

Let the weight of a two-factor be the product of strictly positive rational local turn weights, one per site. Write $`w_0=w(C)`$ and $`z_i=w(C\mathbin{\triangle}\partial i)/w_0`$, evaluating the latter turn weights even if the individual flip splits the cycle. Vertex-disjoint exchanges have multiplicative ratios. Expanding by principal minors gives the exact one-batch Hamiltonian weight
```math
                      L=w_0\det(I+\mathop{\mathrm{diag}}\nolimits(z)K).
```
Zeroing the activities of all candidates containing an edge gives the weight of retaining its seed bit; subtraction gives the other weight. This is valid for either a used or an unused queried edge. Exact weighted samples of this family are also available. Delete forbidden candidate indices. For an index already forced present replace its row of $`I+\mathop{\mathrm{diag}}\nolimits(z)K`$ by the corresponding row of $`\mathop{\mathrm{diag}}\nolimits(z)K`$. Multilinearity now keeps precisely the terms containing the required indices. These prefix weights give exact conditional probabilities. All determinants have polynomial bit length in the graph and the input rationals. In particular $`w=B_r^{s}`$ from the multiplicity reduction fits the formula.

## Turning local counts into a global marginal certificate

At a cubic vertex let $`\alpha_v(e)`$ be its turn weight when $e$ is the omitted edge. Place $`\alpha_u(e)\alpha_v(e)`$ on matching edge $e=uv$. The weight of a complementary perfect matching is now exactly its two-factor's weight, including disconnected two-factors. For each bit $b$ of the queried edge compute the weighted dimer partition $`D_b`$ with this bit forced. Forcing absence in the matching deletes that edge; forcing presence multiplies its weight by the partition after deleting its endpoints. These are polynomial-time planar Pfaffians. [Planar dimer partition functions](https://arxiv.org/abs/1510.05027)

Compute also the total weight $`P_b`$ of all legal one-batch two-factors with that bit, ignoring connectivity. The conflict graph on eligible squares has degree at most two, since conflicts share one of the square's two matching edges and each such edge has at most one other incident face. Its weighted independent sets count the legal batches, with activities $`z_i`$ and the common factor $`w_0`$. A two-state path recurrence (and a split on one vertex for a cycle) evaluates their partition. The same zero-and-subtract operation gives the two values $`P_b`$. Writing $`L_b`$ for the corresponding determinant weights, the **global** Hamiltonian weights satisfy
```math
                L_b\ \le\ Z_b\ \le\ U_b:=L_b+D_b-P_b.
```
This subtracts every known disconnected local two-factor without counting anything twice. If $`D_0+D_1=P_0+P_1`$, the local determinant already gives the exact global law. More generally, on the promise that the less likely edge value has probability at most $`\delta<1/2`$, the test
```math
                         (1-\delta)L_b>\delta\,U_{1-b}
```
certifies $b$ as the near-certain value: the global mass of value $b$ exceeds the maximum rare probability. The inequality is sufficient; it can be inconclusive. For the oracle's $`\delta=2^{-N^{1-\epsilon}}`$, a conservatively rounded rational upper bound on $`\delta`$ also works.

For example, take the pentagonal prism with the supplied seam-zero cycle, using rungs 0 and 1. Flipping its two disjoint squares at seams zero and two gives the cycle $T$ using rungs 2 and 3. Reward $`T`$'s omitted port at every site. The copy-triangle prism compiler gives multiplicity $B=3^r$ for each rewarded turn and one otherwise. There are ten allowed turns on ten old vertices, so the inflated graph has $N=30+100r$ sites. The supplied seed omits rung 2. [Compiler and exact multiplicities](sampling-seeded-hamiltonian-cycles.md#a-three-port-subgraph-with-one-large-multiplicity)

For rung 2, the one-batch Hamilton determinant gives $`L_1=B^{10}`$. The dimer bound after subtracting the local disconnected covers gives $`U_0=B^4+2B^2`$. Separately, among all five Hamiltonian seams, the cycles containing this rung have scores 10 and 4; those omitting it have scores 4, 2 and 2. Consequently the **certified lower odds** and the **actual inclusion odds** are respectively
```math
 \frac{L_1}{U_0}=\frac{B^8}{B^2+2},
 \qquad
 \frac{Z_1}{Z_0}=\frac{B^8+B^2}{B^2+2}.
```
The additional $B^4$ in $`Z_1`$ comes from the neighboring seam-one cycle outside the seed's one-batch family. At $r=12$ the graph has 1,230 sites. Both odds exceed $`2^{114}`$ and are below $`2^{115}`$; the certified odds are strictly smaller. For every fixed $`0<\epsilon<1`$, the certified odds grow as $`3^{6r}`$, so for large $r$ the chance of omitting rung 2 is below $`2^{-N^{1-\epsilon}}`$. This certificate uses the contracted turn weights of the ordinary inflated graph.

## Which pins the canonical seeds can change

In a connected plane graph, the dual colors of two Hamiltonian cycles differ (up to simultaneous reversal) precisely by the faces whose boundary sum is their symmetric difference. Consequently square exchanges, even in successively chosen batches, preserve the colors of all nonquadrangular faces up to one common reversal. This invariant also holds for sequences passing through intermediate two-factors, by summing the facial boundaries modulo two.

On the all-octagon hard image the old disks associated with anchors of $Q$ have length $`2\deg_Q(v)`$, each old edge has a square, and each old quadrilateral an octagon. Initially the anchors are red and octagons blue. Hold all nonquadrangular colors fixed. Only degree-two anchors can change to blue; call their set $X$. If an old edge had two blue anchors, its square would have to be red to avoid a monochromatic flag triangle with an incident blue octagon. That square would be an isolated red site. There must be other red sites in a Hamiltonian coloring: if there were only this square, the interface would have length four while the host has more than four sites. Thus $X$ is independent. Split edges force their squares red and each misses one prescribed matching edge. Each red square on an edge with two red endpoints misses two; a blue square on such an edge misses zero. The former red squares must give an ordinary spanning tree on the remaining red anchors: with all octagons blue, the other red squares are just leaves at their unique red endpoint. Consequently every Hamiltonian cycle with the frozen face colors misses exactly
```math
              2(|V(Q)|-|X|-1)+\sum_{v\in X}\deg_Q(v)
                    =2(|V(Q)|-1)
```
prescribed matching edges. This holds on YES and NO and for every Hamiltonian cycle reachable by any number of square exchanges from the canonical seed. The chart can still contain exponentially many true cycles. The old-edge squares are disjoint and all alternate at the initial tree seed; switching their membership from $`T_0`$ to any old spanning tree $T$ is one legal batch.

On the padded disjoint-pin image at $`L\ge2`$, every anchor disk has length $`2L\deg_Q(v)\ge8`$. All anchor disks stay red and all original quadrilateral disks stay blue. Each red edge or digon center joins two old anchors and costs exactly one advertised pin. Adjacent red centers would create a monochromatic flag triangle. The resulting red incidence graph must be a subdivided spanning tree on the anchors. Thus **every** Hamiltonian cycle with the frozen colors misses exactly $`|V(Q)|-1`$ advertised pins. The counts concern simultaneous satisfaction of the full advertised list. An individual queried bit may vary in this same chart. [Pin accounting and the larger old-coloring chart](prescribing-planar-hamilton-edges.md)

Finally, after the sampling compiler inflates every old vertex, no physical square can contain a distinguished old external link. A simple circuit using such links projects to a nonempty closed trail of distinct edges on the old simple graph, using at least three external links. Between successive ones it crosses at least one internal edge because the three ports of each old vertex block occupy distinct sites. Its length is at least six. Arbitrary sequences of physical square flips therefore keep the entire old edge projection fixed. This accounts for why contraction matters even for the positive prism example. The determinant and dimer bounds give a polynomial positive criterion but leave the all-input single-edge promise open.

The checker verifies all 39 Hamiltonian seeds of the triangular through octagonal prisms, all principal-minor and conflict cases there, and 705 weighted edge marginals against exact physical counts. On the four-cycle instances it verifies the constant-loss claim for every Hamiltonian with the frozen nonquadrangular colors, including eight octagon-host routes and 108 padded-host routes. Both graphs admit two all-pin routes outside those charts. The inflated control has 138 sites, 36 squares, and no square meeting an old external link. [Exact checker](../experiments/counting_seed_exchanges.py)
