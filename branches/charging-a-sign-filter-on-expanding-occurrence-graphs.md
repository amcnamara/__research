# Charging a sign filter on expanding occurrence graphs

December 17, 2026. BIAS, family 947, r1882. Can a small list of distributed parity constraints remove enough noise from the exact signed mean? The [block construction](how-many-rotations-can-cancel-the-unwanted-determinants.md) allows general complex rotations and mixing. Here take just sign changes and the original [incidence rows](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#the-observable-and-the-hidden-word). We can then handle **every** expanding occurrence graph, with no block promise. A second certificate for the number of surviving coefficients uses nullity modulo two.

Fix a proper uniquely satisfiable ternary formula, all names used. Each literal site is an occurrence. There are $N$ of them. For each name choose a cycle on **all** its occurrences, possibly a singleton. On the occurrences put the triangles of the clauses and one undirected edge per consecutive step on a name cycle. Count edges with multiplicity and call this graph $H$. Suppose
```math
     |\partial_H U|\ge \alpha |U|,\qquad
     |U|\le N/2,\qquad 0\lt\alpha\le1.                            \qquad (1)
```

With the uniform challenge row and its uniform sign split $s$, use $k$ shifted copies of the same occurrence determinant $D$. The shifts $`u_a`$ and complex weights $`\beta_a`$ are chosen before the challenge. The shifts preserve every name product and the weights sum to one. Then
```math
 F(s)=\sum_{a=1}^k\beta_a D((-1)^{u_a}s),\qquad
 \mathbb E|F|^2\ge\frac{2^p}{k},
 \qquad p=\Omega\left(\frac{\alpha^2N}{\log(2N)}\right).          \qquad (2)
```
In particular, projecting onto the common kernel of $r$ parity tests on the occurrence selection bits uses $`k=2^r`$ sign shifts by averaging over the combinations of the tests. For this application each test is required to vanish on the repeated words. Thus checks spread over the entire sign split still face the price in (2). This concerns the mean square of an unbiased estimate of a measured character. The [signed comparison](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) needs a bounded prediction and does not require use of this estimate.

## Principal minors on cycles

Use the true word only for the lower bound. Repeat it over occurrences to give $x$. Assemble the rows chosen at $x$ into $A$ and the alternative rows into $B$. The determinant of $A$ has modulus one. If the choices in $S$ are switched, the coefficient of the sign expansion becomes
```math
               \det(A)\det K[S,S],\qquad K=BA^{-1}.                \qquad (3)
```
Right multiplication by $`A^{-1}`$ leaves identity rows off $S$, proving this claim.

Put an arc from $i$ to $j$ in $G$ whenever $`K_{ij}\ne0`$. A shortest directed cycle in any induced subgraph has just its cycle arcs on its vertex set. Loops count as length one. Suppose there are $p$ disjoint such cycles with no arcs between them in either direction. Then any union in (3) has determinant of modulus one. Indeed the nonzero entries are path coefficients of magnitude one, as verified below.

These unions give a translated binary cube of $`2^p`$ coefficients through $x$. The filter multiplier on this cube is
```math
                    g(b)=\sum_a\beta_a(-1)^{u_a\cdot b}.
```
It is one at $x$ and has at most $k$ Fourier terms on the cube. By Cauchy–Schwarz its squared norm summed over this cube is at least $`2^p/k`$. By orthogonality of the independent signs before conditioning on the challenge, this proves (2) given the cycle packing.

## A balanced directed subgraph

Relabel the row pairs by the site of their true row. At each name the site of the alternative row is then given by a permutation $`\pi`$ that traverses the name cycle either forward or backward. At a site $i$ the alternative is the opposite literal row at site $`\pi(i)`$. In each clause the six candidate rows represent the reduced oriented incidence vectors of the complete graph on four vertices. The three true edges give a spanning tree because the clause passes. The coefficients expressing an alternative edge in that basis are the signs along its tree path and zero off the path. This proves the magnitude claim and bounds indegree and outdegree by three each in $G$.

In the three-by-three array of path incidences for a clause each row and each column has at least two entries. A nontree edge has path length at least two. Removing a tree edge cuts the graph across at least three edges, at least two of them outside the tree. Thus the missing entries form a partial matching. Complete that matching and use its complement, a six-cycle. Doing this at every clause gives a spanning subgraph $J$ of $G$ with two arcs entering and two leaving each vertex.

Every pair of sites of the same clause has a common predecessor in $J$. In the underlying undirected graph we can route a clause edge in at most two steps. We can route $i$ to $`\pi(i)`$ in at most three, by first going to one of its clause mates or the site itself along an arc out of $i$. Each edge of $J$ is used by at most 1000 such paths. Indeed the starting points are within distance three of one endpoint, there are at most $`1+4+16+64`$ points in such a ball and at most four paths per starting point. The underlying graph of $J$ has edge expansion at least $`\phi=\alpha/1000`$.

## Finding separated cycles

Temporarily delete any $`D_0`$ of size at most $`\phi N/100`$. In the undeleted vertices, while some nonempty set $U$ of at most half the remaining size has fewer than $`\phi |U|/32`$ arcs to its remaining complement, or fewer in the reverse direction, delete $U$ as well. The total boundary of the deleted set in the original $J$ increases at each such step by at most $`\phi |U|/16`$. In fact it equals twice the number of outgoing arcs, also twice the number of incoming arcs, since $J$ is balanced. Use the smaller of the two new contributions and discard any decrease.

The deleted size cannot first reach $`N/4`$. At such a step it would still be at most $`3N/4`$, yet its boundary would be at most
```math
                     4|D_0|+\phi N/16\lt\phi N/4.
```
This violates expansion. In the final remainder, forward and reverse balls grow by a factor at least $`1+\phi/64`$ until they exceed half its size, using the degree bound two in each direction. Any two vertices are joined in the indicated direction within $`O(\log(2N)/\phi)`$ steps by intersection of these balls. Following one arc and returning therefore gives a short directed cycle.

Now choose a shortest directed cycle of the full $G$ induced on this remainder. It is at most as long as the one just found. Enlarge $`D_0`$ permanently by its vertices and all their neighbors in either direction in $G$, costing at most seven times the length. Forget all other temporary deletions and repeat until $`|D_0|\gt\phi N/100`$. This proves the claimed packing.

## Proper sources with this property

One can encode arbitrary nonempty proper unique instances with all names used into examples with constant expansion, even if every name order is chosen after seeing the clauses. This is an existence check on the scope of (2). In particular redundant clauses in this encoding could be discarded by a reader that preprocesses the input.

Allocate $q$ clusters, one for each old occurrence and optionally more. In cluster $i$ use $`x_i`$ for the occurrence, and force $`z_i,u_i,v_i`$ to zero with all seven clauses passing there. Reproduce the original clauses on the copies. Around each ring of at least two copies of an old name impose $`\neg x_i\lor x_j\lor z_i`$ for successive copies $`i,j`$. Force any unused copy to zero by $`\neg x_i\lor z_i\lor u_i`$. Up to three further names can be pinned in the first cluster in the same way. This permits any sufficiently large prescribed old arity by taking $q$ equal to its integer quotient by four. The encoding has a unique lift.

Take 16 independent uniform permutations of the clusters. With positive probability every set of size $`s\le q/2`$ has at least $s$ outgoing arcs counting repetitions. For a fixed set, failure leaves at least $`15s`$ specified internal arcs for some choice of positions among the $`16s`$. The probability of all their heads being internal is at most $`(s/q)^{15s}`$ by sampling without replacement within each permutation. Summing the union bounds for nonempty sets gives at most
```math
             \sum_{s=1}^{\lfloor q/2\rfloor}
                   \left(16 e^2(s/q)^{14}\right)^s\lt 1 .
```
Fix such permutations and for each distinct nonloop arc $`i\to j`$ add the redundant clause $`x_i\lor x_j\lor\neg z_i`$. There remain at least $`s/16`$ outgoing arcs for every indicated set.

Partition the occurrence graph by cluster of the name used. Each part has bounded size, and is connected in every ordering by the name cycles, the pin clauses and an outgoing redundant clause. Each directed cluster arc supplies a clause edge between parts. For a vertex cut having boundary size $b$, at most $b$ parts are split. The smaller collection by count of parts entirely on one side has at most $`16(b+32b)`$ parts. Indeed its outgoing cluster arcs either cross the cut or hit split parts of cluster degree at most 32. Bounded part size now controls the smaller vertex side by a constant times $b$, proving (1) at constant expansion.

## An independent support certificate

This test does not require expansion or a chosen cycle packing. Take integral weights in the sign filter before normalizing. Write $`L=g(x)\ne0`$ and let $`v_2(L)`$ count factors of two. Write $`A_{i0},A_{i1}`$ for the two available integer rows at site $i$. In any finite field of characteristic two, choose scalars $`c_{i0},c_{i1}`$ with $`c_{i,x_i}\ne0`$. Let $`N-\nu`$ be the rank over that field of the list
```math
                         c_{i0}A_{i0}+c_{i1}A_{i1}.
```
Then at least $`2^{\nu-v_2(L)}`$ different coefficients of the filtered determinant are nonzero. For an equal-weight average over the shifts generated by $r$ tests this gives mean square at least $`2^{\nu-r}`$ after normalization, since each surviving coefficient then has modulus one.

To prove this, lift the field to $`\mathbb Z[t]/(f)`$ where $f$ is a monic lift of a defining irreducible polynomial. The ring is free over the integers in the usual power basis. Use arbitrary lifts of the scalars, and on the Boolean cube form
```math
  h(b)=g(b)\det\left[(1-b_i)c_{i0}A_{i0}+b_i c_{i1}A_{i1}\right]_{i=1}^N.
```
In the multilinear expansion of the determinant a degree $r$ coefficient uses $r$ difference rows. Modulo two they belong to the above list of rank $`N-\nu`$. Hence this coefficient is divisible by $`2^{\max(0,r-N+\nu)}`$, by subtracting lifted linear combinations of independent difference rows from the others. In $g$ the degree $j$ coefficients are divisible by $`2^j`$ by expanding products of $`1-2b_i`$. The same determinant divisibility estimate thus holds for each degree $r$ coefficient of $h$ after multilinear reduction.

The greatest common power of two dividing the values of $h$ is $`2^a`$ with $`a\le v_2(L)`$, by evaluation at $x$ and the true determinant of modulus one. Inclusion-exclusion gives divisibility by this power for all multilinear coefficients. Divide it out and reduce modulo two. The resulting function is nonzero and has degree at most $`N-\nu+a`$. A nonzero multilinear polynomial of degree $t$ on this cube has support at least $`2^{N-t}`$. For every setting outside a top monomial its coefficient still survives, forcing a nonzero value within. A nonzero value after reduction implies the unscaled filtered coefficient was nonzero, since the lifted scalars only multiply selected rows. This proves the support claim.

Each packing of $p$ cycles certifies $`\nu\ge p`$. Use the true row everywhere, adding the alternate exactly on the union. After multiplying by $`A^{-1}`$ the only remaining nullity is that of identity plus the cycle permutations modulo two. Each contributes one.

## Verification

The [integer test](../experiments/filtering_the_occurrence_determinant_by_many_signed_shifts.py) uses the old clauses from the [original signed tests](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#direct-numerical-and-signed-checks). At 21 and 27 occurrences it checks all unions of its three and two cycles respectively. The two ledgers contain 916 and 5638 nonzero minors. Among 150 sampled lists of at most six tests on each, the smallest surviving counts were 10 and 63. Additional integer-weight combinations were checked whenever the normalizing sum was nonzero. The sampled auxiliary rank tests did not improve the two packing bounds. These are coefficient checks. The proof of (2) and the support certificate are on paper. Neither gives an unconditional class separation.
