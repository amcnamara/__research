# The first alternating move from the recovered pentagons

The [coupled marker](../metrics/reuse-trial.md#two-binary-flows-at-the-three-cycle-marker) passes both numbered checks. Its six-cycle correction also works on the ordinary rotor. Two pentagons with reordered contacts suffice to require a first visit of length at least ten to one specified pentagon. On other cyclically five-edge-connected examples the length of **every** possible first move from the recovered matching goes to infinity. This prices a prescribed start and a bound on alternating circuit length. The examples have explicit colorings.

## From the numbered service labels to the pair

[Replay `84878e15`](../experiments/check_both_cubic_flow_markers_by_complement_cycles.py) uses the original double split and grants the [signed guard inverse](../experiments/signed_gate_recovery_for_qhorn_prism_markers.py). Its inputs after compilation are the three service labels of every position, the marker and the inversion bit. The source graph, variable roles and assignment are withheld. Each of the expanded opposite-chord and Petersen controls has 470,988 positions at each inversion. Hashing the ordered signed 32-bit little-endian label triples gives prefixes `f82ac77f672e446c` and `3f78b4123dad2caf`. The marker moves from position 1 to 0 on inversion. The recovered clause multisets have 904 variables and 2,940 clauses and agree with the incoming guards.

Binary occurrence counts identify the paired selectors. Of the sixteen helper settings, fifteen directly violate a helper clause and one discharges every remaining helper row. Delete the binary names from the ternaries to get 96 connected interiors of nine bits. At each boundary word the checker intersects literal truth masks on all 512 private assignments. The product on the four interiors sharing a triple is 55,902 for every even word and zero otherwise. The triples containing a given selector are its two endpoints. They recover two copies of the same cubic graph identified by the positive binary pairs. Thus each edge gets a nonzero binary pair, and zero sum at a vertex means all three pairs occur.

Choose the edges of color one first. The remaining even circuits each have two alternating labelings with colors two and three. The replay obtains the following census, where exponents denote numbers of matchings.

| Input | Complement lengths and frequencies | Labeled colorings |
| --- | --- | --- |
| Opposite chords with one expanded vertex | $(12)^8,(4,8)^3,(6,6)^2$ | 36 |
| Petersen with one expanded vertex | $(5,7)^6,(3,9)^2$ | 0 |

For each coloring the checker restores one primary word and propagates the original rows. Together with the defaults all 76 returns cover each of the three service lists exactly once. The [selector comparison](../experiments/classical_selector_comparisons_on_coupled_flows.py) at `59be3e3f` independently gives 36 and zero at quadratic output rank 18. The rank-14 normal system has 54 points, above the simple cographic bound 39. Both small decisions already have a torus route. On a simple three-edge-connected cubic graph the joint normal count remains $`3|E|`$ at rank $`2(|E|-|V|+1)`$ since a zero or repeated edge form would imply a one- or two-edge cut. Every edge is the sole common edge of two cycles by taking edge-disjoint detours between its endpoints after deletion. Using these two incidence vectors in opposite layers isolates its coordinate in the polar output. Thus the unreduced quadratic output rank is $`|E|`$. A different decomposition or a width bound could still help.

Write $`A=55{,}902^{2|V|}`$ and $C$ for the coloring count. The [physical transfer](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md#physical-weights-and-the-conditional-consequence) gives the following extra factors for these controls at minimal even side. There are $`v=9\cdot470988=4238892`$ source variables, $T=2+4v=16955570$ disjoint links, 12,716,682 prism edges, three spares and $N=161077972$ free bundles. Opposite source phases give two choices per source, and the three controls and spares give three each. At fixed spins the links each remove 29 dimensions and the probe removes fourteen. The physical ground counts in order of calibrated XOR zero and one are

```math
  2^{29(N-T)-14+v} 3^6 (1,AC)
  = 2^{4183788536}3^6 (1,AC).
```

The calibrated XOR is marker membership XOR inversion. The two names are individually fair at either parity by simultaneous complementation. The thermal mass off the floor is at most $`2^{N-T}q/(2^v3^6)`$ since the disjoint links leave $N-T$ independent logical bits before the energy test. Here $`q=(524643/2^{27})^{2N+31}`$, so the error is less than $`2^{-2115208315}`$. The service tests did not materialize this physical file.

A correct decision and one fair bit therefore suffice for the pair with error at most the thermal bound plus $1/(1+AC)$ on YES and only the thermal bound on NO. On the positive control $`2^{383}\lt AC<2^{384}`$. For the parent's exact expected-time refinement, on YES trigger enumeration with probability $1/(1+A)$ and take the default conditionally with probability $(1+A)/(1+AC)$. This gives the required default probability, and $`3^{|E|}/(1+A)<1`$ absorbs the cost of exhaustive palette search. On NO the floor defaults. In [the existing correction](../experiments/reading_the_guarded_split_twice_at_the_numbered_prism_marker.py), a floor proposal of weight $`D=2^v3^{U+3}`$ for $U$ spare edges competes with a proposal of weight $`2^{N-T}q`$. A positive-gap word of gap $h$ has unnormalized acceptance weight $q^h/(1+AC)$ after thinning by the default coin and $`q^{h-1}`$. Normalization therefore gives exactly the desired thermal parity. On the registered rational schedule all coin descriptions have polynomial bit length, a trial succeeds with probability above one half and fresh trials have polynomial expected cost. This conclusion requires an exact decision on the promised family. A refusal by a coloring routine cannot be used as a NO.


## Which switches the rotor admits

Use [the rotor at `bca95556`](../experiments/simultaneous_six_cycle_corrections_for_the_coupled_prism_marker.py), with even $`s\ge8`$ and $m=s^2$. Contract the ring of $m$ hub vertices and each pentagon to get a cone over the square torus. The spoke meets contact 0 on each pentagon. The consecutive horizontal domino meets contact 1. Increasing order of the other neighbors determines contacts 2 to 4. External edges form the initial perfect matching. Any cycle leaving its own rim uses at least three external edges since the cone is simple, with an internal edge between consecutive exits. Hence exactly the intended pentagons and the remaining hub are recovered.

A hexagon projects to a triangle, necessarily through the hub. Thus its hub ends are consecutive, and its two pentagons use adjacent contacts at their spokes. In addition to the $m/2$ dominoes, every horizontal non-domino between consecutive indices in the last row works. Each end sees its non-domino neighbor after both vertical neighbors, at contact 4. Above the last row there is always a larger vertical neighbor, so the non-domino cannot use contact 4. Consecutive indices straddling rows are not neighbors in the grid. This gives $m/2+s/2-1$ possible moves. Their graph on the hub is a matching above the last row and one path on that row. A cover has to use the unique perfect matching. Among disjoint prescriptions, stopping after $k$ moves leaves $m-2k$ pentagons and a circuit of length $m+10k$. Indeed each removed hub edge is replaced by an eleven-edge path through two opened pentagons, irrespective of orientation. There is no consistency constraint between the choices of traversal direction. Exhausting the cover gives one Hamilton circuit. This verifies the star of triples used by the constructor.

Change only the lists of grid neighbors at contacts 1 through 4 on the first two pentagons to

```math
  P_0:(s,m-s,1,s-1),\qquad
  P_1:(s+1,0,2,m-s+1).
```

Neither pentagon has any eligible mate in the [stronger arbitrary pairing test](../experiments/matching_tips_across_different_coupled_cubic_ring_orders.py) at `0eda711f`. All neighbors reached at contacts 1 or 4 see the link at contact 2. Nevertheless replace the domino moves for $0,1$ and $s,s+1$ by the alternating circuit through the following ten vertices, where brackets list consecutive contact indices.

```math
  h_0,h_1,P_1[0,1], P_{s+1}[2,1], P_s[1,2], P_0[1,0], h_0 .
```

The first hub edge becomes a path of length 21 and the other hub edge stays. All other domino moves survive. Once more the complement is Hamiltonian.

Here **no sequence** of perfect matching flips of length at most eight can first visit $`P_0`$. A short even cycle through it projects either to a triangle or to a four-cycle. In a triangle the only possible second pentagon at this length with a hub route of length up to three is $`P_1`$ or a grid neighbor near the hub wrap. The other three grid neighbors $s,m-s,s-1$ have hub distance at least $s-1$. The route from contact 0 to contact 3 on $`P_0`$ uses at least two consecutive internal edges, impossible before the first visit.

For a projected four-cycle every pair of contacts must be adjacent.

* In a grid square, the only adjacent perpendicular pair at $`P_0`$ is $m-s,1$. But at $`P_1`$ the contacts to $0,m-s+1$ are 2 and 4.
* As middle pentagon between two other spokes, the only pair of neighbors consecutive on the hub is $s-1,s$, at contacts 4 and 1.
* As end pentagon on a hub square the opposite spoke is at 1 or $m-1$. The grid is bipartite so no two-step route leads to 1. Of the two routes to $m-1$, the one via $m-s$ uses contact 2 at $`P_0`$, and the one via $s-1$ uses contacts 2 and 4 there.

This exhausts the possibilities, since external edges cannot repeat and every closed trail of three or four edges in a simple graph is a cycle. The corresponding first-visit bound for $`P_0`$ is tight. Leaving an entire pentagon untouched forces an odd complement circuit.

[Independent cycle enumeration `e6e1e7e0`](../experiments/check_the_first_short_flip_at_a_cubic_marker.py) meets two equal length paths. At $s=8,10,12,16,22$ it gives 35, 54, 77, 135 and 252 original hexagons. The modified graph loses one in each case. The replay traces the entire complement after each change in shuffled order, and runs the original receiver on three independent renamings per case. The ordinary outputs agree exactly on their matching edges. The modified inputs are declined.


## Making every bounded first move impossible

For any integer $`g\ge4`$ let $n=4^g$. There is a deterministic polynomial construction, in $n$, of a simple 5-regular graph $H$ of girth at least $g$ with two edge-disjoint Hamilton cycles $A,B$ and a remaining perfect matching $J$. Set $A$ to the natural circular order and start $B$ at stride three, coprime to $n$. Initially $J$ pairs antipodes. Require throughout that $J$ crosses between the two consecutive halves of $A$ and contains the first pair $0,n/2$. These three initial sets are disjoint.

Every nontrivial cut uses at least two edges of each Hamilton cycle. Equality at four requires an interval on $A$ closed under $J$. Take the smaller shore, of size at most $n/2$. To be closed it must meet both halves and hence contain one of the two first positions. It cannot contain both antipodes, a contradiction. Thus every cut has at least five edges.

Suppose the current shortest unwanted cycles have length $`k\lt g`$. The edges of $A$ and the fixed antipodal pair alone cannot contain one. Choose on such a cycle a movable edge $uv$ in $B$ or $J$. Choose a second movable edge $xy$ of the same class with both ends at distance at least $k$ from both $u,v$. The excluded union has at most

```math
  2\left(1+5(4^{k-1}-1)/3\right)\lt n/2-1
```

vertices, each incident to one matching edge or two edges of $B$, giving room in either class. Remove both edges. For the matching, exchange their second-half endpoints. For $B$ orient $uv,xy$ in traversal order, insert $ux,vy$ and reverse the intervening path. The new edges are distinct nonloops and absent before insertion by distance.

No cycle of length at most $k$ is introduced. A cycle using only one new edge has a surviving old path of length at least $k$. With two new edges, either a surviving path spans the distant sets or the old paths reconnect $u,v$ and $x,y$ separately. Both latter paths have length at least $k-1$ by the old girth. This justifies one sweep of the initial movable edges per length, skipping deleted ones. Each length uses at most $3n/2$ switches and ordinary polynomial graph searches.

Expand each vertex of $H$ into a pentagon. Put the incoming and outgoing edges of $A$ at consecutive contacts 0 and 1. Other edges use 2 to 4 in any order. Every simple circuit leaving its pentagon projects to a nonempty closed trail in $H$, hence uses at least $g$ external edges separated by at least as many internal ones. The complete list of five-cycles therefore recovers all the rims. The initial matching $M$ consists of the edges outside these rims. There is no alternating circuit of length below $2g$. Even simultaneous changes on fewer than $2g$ edges cannot give a different perfect matching, since the symmetric difference decomposes into alternating circuits. Yet flipping the length-$`2n`$ alternating lift of $A$ opens each rim into a four-edge path and gives a Hamilton complement of length $5n$.

The cubic graph has cyclic edge connectivity five. Any cut of size at most four splits at most two rims. Round each split rim to its majority. This removes at least two cut edges and can add at most two external cuts per rim. A side lost entirely in the rounding would have had at most four vertices and hence no cycle. A cyclic cut would therefore induce a nontrivial cut of $H$ of size at most four. Cutting off one pentagon costs five, and the remaining graph contains a cycle by the edge count. For the rotor and its changed contact lists round only split pentagons. A split hub removes at least two rim edges but could change many spokes, so use the following separate check there. If the hub is split, at most one pentagon is split. Round that pentagon, leaving at most two cut edges outside the hub rim. A nontrivial torus cut costs at least four, since a partially filled row or column costs two and a cut with only rows or only columns costs at least $2s$. All pentagons thus round to one side. The other contains a proper subset of the hub and at most two vertices of one pentagon with at most one spoke, which is acyclic. If the hub is intact, round only the pentagons and use the minimum cut five of the cone. The family has unbounded genus already on the minor $H$, by the face bound $`4f\le 2|E|`$ and Euler's formula.

[Reproduction `a127d82b`](../experiments/check_a_long_first_alternating_move_on_recovered_pentagons.py) independently searches short simple paths after the construction. For $g=4,5,6$ the expanded sizes are 1,280, 5,120 and 20,480. The last host used 7,218 switches. The replay recovers all pentagons, contracts the remaining matching to the tested host and traces one Hamilton complement in each case. It also checks the arbitrary tip matcher on all five ordinary and modified rotors.

This obstruction concerns the matching fixed by the recovered pentagons. The [uniform proposal experiment](odd-complement-cycles-on-reduced-coupled-coloring-graphs.md) has different hypotheses. Here the long flip uses the construction order, and the tests on growing graphs start at a recovered graph. They do not price blind discovery of that order or full physical acquisition on a large graph. All these instances may be handled by other methods. A positive decision route for arbitrary reduced inputs remains open.
