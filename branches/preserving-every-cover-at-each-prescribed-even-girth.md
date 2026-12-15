# Preserving every cover at each prescribed even girth

December 15, 2026. Family 947. Working reduction for `preserving-every-cover-at-each-prescribed-even-girth`.

## Prior result and the transfer tested here

The exact-girth complexity classification, including the parsimonious reduction, already appears in [kolinhuang0427, November 28, sections 1–4](https://github.com/kolinhuang0427/open-math-results/blob/4b2f97a9d9ae2fe971a91fdbc8f9bf414ed4acff/targets/docker-2611.31145-cubic-3con-3dm-girth/PROOF.md), located from [claim 2110](https://isitsolved.com/claims/2110) in the parallel priority check. That working proof uses two odd cycles, constrained permutations and a bipartite graph with a deleted vertex. Take the classification as prior work. Our test asks whether one can enforce the geometry while transporting proofs and failed tests of a prescribed choice. We give the details for a different, independently sampled forcing part so the transfers and finite checks below have explicit hypotheses. The first moment will reduce to one binomial ratio.

## Claim and convention

Fix **any integer** $`r\ge4`$. There is a deterministic polynomial-time parsimonious reduction from cubic 3-connected three-dimensional matching to the same problem with incidence girth **exactly** $2r$. There are polynomial-time maps in both directions on witnesses, inverse on the solution sets. The input need not have a solution. The constants in the algorithm can depend on $r$.

This gives NP-completeness of decision and #P-completeness of counting under the source results of [Döcker, Dorn, Van Santvliet and Willger, Corollaries 8.3–8.4](https://arxiv.org/pdf/2611.31145v1#page=33). Use the linear three-connected source in Corollary 8.4 with three shores. On valid input the target is in NP and its count in #P by guessing the characteristic vector of the selected triples exactly once. Validity, including connectivity and the specified shortest cycle length, can also be tested in polynomial time. The reduction itself does not require any complexity assumption. It addresses both parts of [their Question 9.1](https://arxiv.org/pdf/2611.31145v1#page=35).

One Boolean variable represents each triple. Each element of a shore gives an exact-one clause on three distinct variables. Its colour is the shore. Each variable occurs once in each of the three colours. The incidence graph has these two kinds of vertices with edges the occurrences. Three-connected means vertex connectivity at least three. Converting back to triples uses the three incident clauses of each variable. Girth at least eight precludes repeated triples and repeated pairs.

[The earlier replacement with three boundary edges](every-supported-singleton-on-a-false-colour-choice.md#a-substitution-with-three-boundary-edges) preserved feasibility and supported probes. Its internal choices could multiply the count, and its small cycles survive. Here a separate set of equations has only one solution even before attaching its open variables to the boundary construction.

## What to put in place of one variable

Write $g=2r$. Start with a simple three-connected cubic bipartite graph $T$ with $a+1$ vertices on each side, a proper three-edge-colouring, and girth at least $`r+1`$. An elementary construction is given below. Choose a vertex $v$ on the right. Think of the other vertices on the right as variables $B$ and the left vertices as variables $A$. The three neighbours of $v$ are the ports, indexed by the colours of the three removed edges.

For each remaining edge $e$ subdivide it by a clause of its colour. The new clause has its endpoint variables and a fresh variable $`C_e`$ as its three entries. Exactly $a$ of the $3a$ new variables are thus already used in each colour. We call these $3a$ variables special. Use the following **core** on the special variables and new variables, proved to exist in the next sections.

* It has $d$ variables called $D$ and a further $`2d-2a`$ ordinary variables called $C$. Each of its clauses has one $D$ and two distinct $C$ variables, ordinary or special. Each colour has one clause on each $D$. Each ordinary $C$ occurs once per colour and each special $C$ once in each of its two still available colours.
* The only solution to the core is all $D$ true and all $C$ false, including the special ones.
* Its incidence graph has girth exactly $g$ and distinct special vertices are at distance greater than $g$. Each nontrivial edge cut with at most two crossing edges has a single special vertex on one side. Here a cut is nontrivial if both sides are nonempty.

The piece has $`3a+3d+1`$ variables and $`3a+3d`$ clauses. Each port lacks exactly its removed colour. Every other variable has all three colours. Because every $`C_e`$ is zero, adjacent $A,B$ in $`T-v`$ have opposite values. This graph is connected. Thus the ports agree, **either common value extends, and each extension is unique**. For a port value $x$ the whole extension is

```math
 A=x,\qquad B=1-x,\qquad C=0,\qquad D=1 .
 \qquad (1)
```

Replace every old variable by its own piece. In each old clause of colour $i$, substitute the corresponding port of colour $i$ for every variable. Relation (1) proves the bijection, including zero covers on a negative input. All clauses have three entries and the colour rule holds everywhere.

### Connectivity and girth after attachment

Temporarily restore $v$ as one auxiliary **graph vertex** joined directly to its three ports. This vertex serves only to check connectivity and distances. We never impose a constraint there.

In a simple cubic graph with at least four vertices, absence of edge cuts of size at most two implies three-vertex-connectivity. One removed vertex cannot separate two components each needing at least three edges out. For two removed vertices a separation requires exactly two components each with three edges out, and the removed vertices are nonadjacent. One removed vertex sends at least two edges to one component. Adding it to that component produces a cut of at most two edges. We also use that a three-vertex-connected cubic graph has no edge cut of size one or two. Either side of such a cut would have more than two vertices by simplicity and degree, so deleting its boundary vertices on one side would disconnect the graph.

The capped piece is cubic. Delete at most two edges. In the subdivided $T$ the original vertices stay connected because at most two original edges have been affected. Only a subdivision vertex losing both incident path edges can fall away. In the core the only possible separation isolates a special vertex and also spends both deletions. In either exceptional case the isolated vertex is still attached by its link to the opposite part. At least one other link is intact since there are $3a$ links. Thus the capped piece is three-vertex-connected.

Replacing the old variable amounts to deleting one vertex from each of two three-connected cubic graphs and matching their neighbours in pairs. This preserves three-vertex-connectivity. If one further vertex on each side is lost, both sides remain connected and at least one of the three joins survives. If both losses occur on one side, every surviving component there contains a surviving neighbour of its splice vertex. To see this restore that vertex and use connectivity after the two losses. Every such component therefore joins the intact side. The same reasoning works for fewer losses. Do this one old variable at a time.

A cycle of the subdivided $T$ that visits $v$ has length at least $`2(r+1)-2=g`$. Other cycles there have length at least $`2(r+1)`$. A cycle using a link between the two parts must traverse the core between distinct special vertices. The core itself has a cycle of length $g$. Thus the cap has girth exactly $g$, with a shortest cycle surviving its removal. Every internal path between distinct ports after removing $v$ has length at least $`g-2`$. A cycle traversing the boundary of a piece must use two distinct joins, so it too has length at least $g$. This proves exact girth on the completed instance.

### Obtaining the scaffold

For completeness, take all words of length at most $`r+1`$ in three letters with no consecutive repetitions, including the empty word. Each letter acts by prefixing it and cancelling an adjacent equal pair. Where this would exit the finite set, instead fix that word. Each resulting permutation is an involution. Pair each permutation with the nonzero element of $`\mathbb Z/2`$ and take the finite group they generate in the direct product. Its Cayley graph for these three involutions is cubic, connected and bipartite by the second coordinate. Generator labels give the colours. No nonempty reduced word of length at most $`r+1`$ acts trivially, by evaluation at the empty word. In particular the generators are distinct and the girth suffices.

Here is the edge-connectivity argument in this case. If the minimum cut size were at most two, take a smallest nonempty side $U$ attaining it. Then $U$ has at most half the vertices. Two distinct translates cannot intersect. Otherwise their union would be proper and submodularity of the edge boundary would give a smaller nonempty minimizer by intersection. Transitivity now implies that the setwise stabilizer of $U$ is transitive on it. The number of edges leaving per vertex is constant and positive, so $`|U|\le2`$. Such a set in a simple cubic graph has at least three edges out. This contradiction and the cubic cut argument give the required scaffold.


## The part with one solution

Keep $a,r$ fixed. For each $`d\ge a`$ start with $d$ disjoint stars, one for each $D$. Its three leaves are the three clauses on that variable, one in each colour, with two labelled open sockets each. Use $`2d-2a`$ ordinary variables $C$ and $3a$ special ones in three sets of size $a$, indexed by their missing colour. Independently in each colour choose a uniform bijection of the available $2d$ variables $C$ to the $2d$ sockets of that colour. This always gives a simple incidence graph.

### Competing assignments

Dropping $k$ of the planted $D$ variables requires exactly $k$ selected $C$ variables available in each colour. If these include special variables, the three groups must all contribute the same number $j$, leaving $`k-2j`$ ordinary ones. For $k=0$ we recover the planted solution. For fixed choices with $`k\gt0`$ each colour must hit one of the two sockets in each vacated clause. The chance across all colours is $`(2^k/\binom{2d}{k})^3`$. Put $`C_a=\sum_{j=0}^a\binom aj^3`$. Since any choice of $`k-2j`$ ordinary ones can be padded by a fixed set of $2j$ out of $2a$ extra names, the number of choices of selected $C$ variables is at most $`C_a\binom{2d}{k}`$. Thus the expected number of other solutions is at most

```math
 C_a\sum_{k=1}^d E_k,\qquad
 E_k=\frac{\binom dk 8^k}{\binom{2d}{k}^2},\qquad
 E_1=\frac2d,\qquad
 \frac{E_{k+1}}{E_k}=\frac{8(d-k)(k+1)}{(2d-k)^2}
 \quad (1\le k\lt d).
 \qquad (2)
```

The ratio is at most $1/2$ up to $`k=\lfloor d/10\rfloor`$ by $`k+1\le2k`$. Everywhere it is at most $`(k+1)/k`$ by $`(2d-k)^2-8(d-k)k=(2d-3k)^2`$. The geometric part sums to at most $4/d$. For large $d$ the rest is at most $`d^2 E_{\lfloor d/10\rfloor}`$ by telescoping. The expectation tends to zero. [Four Lean lemmas](../lean/PlantedMatchingFirstMoment.lean) check the first term, recurrence and both inequalities.

### A cycle of exactly the specified length

Contract each fixed star, retaining the socket labels. For a fixed pattern on $v$ distinct vertices including $s$ specials with $`e=\sum_i e_i`$ distinct required socket edges, the number of placements is $`O(d^{v-s})`$. A compatible placement has probability $`\prod_i 1/(2d)_{e_i}`$ by independent permutations, using falling factorials. An incompatible placement has probability zero. For any fixed size bound this rules out with probability tending to one all of the following connected patterns.

* Two or more independent cycles, since $`e\ge v+1`$.
* A cycle and a special vertex, since $`e\ge v`$ and $`s\ge1`$.
* Two distinct special vertices, since $`e\ge v-1`$ and $`s\ge2`$.

This applies to bounded connected subgraphs of the original graph. Complete the stars they touch, then contract those trees. The cycle rank cannot decrease. In particular for a large enough fixed size bound the required distances between specials hold.

Count cycles of length at most $g$ formed from simple cycles of the contracted multigraph on ordinary variables and stars, allowing two parallel edges. Inside each star the socket endpoints use the unique tree path, of length zero if both sockets belong to one clause. Count each cycle once, up to its symmetries. Except on the events just excluded, these are all the short cycles. Indeed a simple cycle visiting a star in two separate segments gains a second independent cycle on completing the star.

For either cutoff $g-1$ or $g$ let $Z$ count these lifted cycles. There are finitely many types including socket choices. Every type with $u$ stars and $w$ ordinary variables has a placement count proportional to $`(d)_u(2d-2a)_w`$, divided by its fixed symmetry factor, and $`u+w`$ required edges. Hence its expectation has a finite limit, positive for any compatible type. Let the sum of limits be $`\lambda`$. For each fixed $j$ the factorial moment $`\mathbb E (Z)_j`$ tends to $`\lambda^j`$. In fact placements of ordered lists using disjoint contracted vertices give the product in the limit by the same falling factorials. Any overlap puts two distinct cycles in one connected component, contributing $`O(1/d)`$ across such placements. A common contracted cycle with identical sockets has a unique lift. Other components each have a cycle and contribute at most a constant.

Truncating inclusion-exclusion at consecutive even and odd orders now bounds the limiting probability of $Z=0$ by the corresponding partial sums of $`\exp(-\lambda)`$. Let the orders tend to infinity. The cutoff $g$ has strictly larger mean than the cutoff $g-1$. Use $r$ distinct ordinary vertices and $r$ distinct stars around a cycle, using one clause and both its sockets at each star. Colour these clauses cyclically so adjacent colours differ, possible with three colours even for odd $r$. This is a compatible type of length $2r$. Subtracting the two no-cycle probabilities gives a strictly positive limiting probability of girth exactly $g$.

### Excluding nontrivial small cuts

Choose the side of a putative cut of size at most two with $`k\le d/2`$ centres $D$. Its set of clauses differs from the leaves of those $k$ stars at at most two positions by the centre edges. There are $`O(d^2)`$ choices given the centres. Write $r_i$ for the number of clauses of colour $i$ on that side and $b_i$ for the number of variables $C$ there available in that colour. Their socket image differs from the $`2r_i`$ sockets on that side at at most two positions. Thus $`|b_i-2k|\le6`$.

Put $`M=\binom{2d}{2k}`$. At most $a$ of the $C$ variables are unavailable in a given colour. The total size selected from $`2d+a`$ is within $a+6$ of $2k$. Split off $a$ extra vertices, leaving a size within $a+6$ of $2k$ on the first $2d$ since the total is at least $`2k-6`$. This gives $`O_a(d^{a+6} M)`$ choices, by a factor at most $2d$ per adjacent binomial step. For fixed sets the probability of the required socket agreement in colour $i$ is at most $`O(d^2)/\binom{2d}{b_i}\le O(d^8)/M`$. The three choices are independent. The union bound at this $k$ is at most

```math
 O_a(d^{a+32})\binom dk M^{-2}
 \ \le\ O_a(d^{a+32})\binom dk^{-3},
 \qquad M\ge\binom dk^2.
```

Choose a constant $K$ with $`3K\gt a+34`$. Summing from $K$ through $`\lfloor d/2\rfloor`$ gives $o(1)$ by monotonicity. For $`k\lt K`$ this side has at most $`6K+a+8`$ vertices. Apply the bounded pattern exclusions above at this size as well. Each component has at most one cycle and at most one special vertex. On $s$ vertices its boundary has size at least $`s+1`$ for a tree and at least $`s-1`$ for a unicyclic graph, by summing degrees. A cycle has at least four vertices. Thus only a single special vertex can be separated at cost at most two.

The three properties now coexist since the exact girth event has probability bounded away from zero and all other failures have probability tending to zero. For fixed $r$ enumerate increasing $d$ and the finite socket orders, checking distances, girth, all deletions of at most two edges and all Boolean assignments of the core. The search terminates by the proof and is independent of input size. Once found the piece gives a linear-size replacement. There is no efficiency claim as a function of $r$.


## What a choice of port costs

Allow any fixed pins on old variables, represented by pins on a chosen port of each. The three controls below concern the positive exact-one equations. Auxiliary variables of a signed encoding require their own argument.

**Projection from a piece.** Write $V$ for all its variables and $u_i$ for its port missing colour $i$. Summing the internal row equalities of colour $i$ gives

```math
 \sum_{z\in V} z-u_i=a+d .
 \qquad (3)
```

Subtract colours. All three ports are equal even linearly over any field and over the integers. This argument does not use uniqueness inside the core. Substitution (1) in the other direction is by constants or signed literals. It leaves every old row unchanged. Internal rows become $`(1,0,0)`$ or $`(x,1-x,0)`$ up to permutation.

**Supported singletons.** A closed set $S$ here means a nonempty set of choices surviving the [individual rational and supported integer probes](every-supported-singleton-on-a-false-colour-choice.md#a-closed-set-for-the-stronger-test). For each member $j$ there are row solutions $p,z$ with $p$ nonnegative rational, $z$ signed integral, both one on $j$, respecting the pins. Both vanish outside $S$, and $z$ agrees with $p$ wherever $p$ is zero or one.

Lift one witness pair per member by (1). Each lifted pair still has the agreement property since entries of $p$ lie in $[0,1]$. Take as new set the union of the positive supports. Every new member has a probe attaining one. For a copy of $x$ take its old probe, and for a constant one any probe works. For a copy of $1-x$ with positive weight some alternative in a row containing $x$ has positive weight. Use that alternative's old probe, which forces $x$ to zero. Conversely, given a closed set after expansion, retain an old member whenever its representative port belongs to the set. By (3) a probe of any representative projects to a probe on the retained set. Some representative must survive by the old row sums. This proves equivalence of existence of a closed set, even at an impossible prescribed choice.

**One symmetric pair table.** Require $`P_{xy}=P_{yx}\ge0`$, $`P_{xx}=p_x`$, row sums one for $p$, and $`\sum_{y\in R}P_{xy}=p_x`$ in every row $R$ for every $x$. Use the same pin equations on all columns. Equation (3) holds also in each column with the right side scaled by its diagonal mass. Restricting to representatives therefore projects a feasible table. To lift, extend the table bilinearly to the affine literals in (1), with $`P_{1x}=p_x`$ and $`P_{11}=1`$ for the constant. All entries stay nonnegative. For example $`P_{x,1-y}`$ sums the two other entries in a row of $y$, and $`P_{1-x,1-y}`$ is a double sum over the two sets of alternatives. Boolean diagonals and all conditional equalities follow by linearity and the displayed internal rows. Hence feasibility is equivalent again.

**Ordinary polynomial calculus.** Take the row sums minus one, pair exclusions within rows, Boolean equations and pins as axioms. For any degree cap at least two, derivability of any old polynomial in the representative ports is unchanged, including refutation. To project a derivation substitute (1) on each line. Internal linear rows vanish, exclusions become zero or a signed Boolean axiom, and Boolean axioms project to Boolean axioms or zero. Multiplication by a complement is a subtraction after multiplying by a variable. No line exceeds the original cap. To lift a proof, first derive the three port equalities by (3). Every old axiom on representatives follows at degree at most two. In particular replacing the endpoints of a pair exclusion takes two equalities multiplied by variables, one endpoint at a time. Then replay the old proof. This is a degree statement. Expanding products of complements can increase the monomial count.

### Finite controls and limits

[The socket replay](../experiments/testing_unique_matching_extensions_at_girth_eight_and_ten.py) uses the Heawood graph with cyclic offsets 0, 1 and 3 on seven points and $d$ equal to 10 and 31. These small examples are tested directly on the completed pieces. They need not satisfy the stronger auxiliary distance condition used for existence. The replay counts the core solutions, then checks all eight boundary assignments including the six impossible ones. It tests every pair of vertex deletions in the capped graph and checks the actual girth both before and after attaching to the [42-element-per-shore control](../experiments/forcing_every_surviving_triple_in_the_twisted_colouring.py).

| Girth | Variables in one piece | Deleted pairs tested | Triples after substitution |
| --- | ---: | ---: | ---: |
| 8 | 49 | 4,753 | 6,174 |
| 10 | 112 | 24,976 | 14,112 |

The original 252-vertex incidence graph passes all 31,626 pair deletions, checked separately with the same routine. Every new row passes the literal substitution check. Therefore the three cover counts remain 13, 0 and 22. The middle pin still has a closed set lifting the 119 old probes, yet [the nonnegative pair test](checking-a-triple-pin-with-one-symmetric-table-of-pair-weights.md) still rejects it. Any degree-three decision on these old equations can be carried through unchanged.

The bijection is on covers. A later encoding with extra choices can have many physical words per cover. In addition, the three edges leaving each piece form a detectable cut. This test leaves open the task of choosing one witness on inputs with no such separation. It gives no general complexity class implication.
