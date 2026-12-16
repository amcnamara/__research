# Paying for an orientation by relations on the recovered tables

December 16, 2026. QBIAS, family 947. Continue the [erased-work test](reading-the-mask-after-erasing-checks-on-a-nonbipartite-switch-graph.md) on the [public ring construction](when-four-site-switches-carry-the-entire-forced-sign-problem.md). This time use separate consistency equations for every possible next table, with no limit on the size of the desired set. The question is whether a polynomial normalizer suffices. All circuits must work within their clock even away from the success promise.

* The tables and the old affine checks are recoverable on arbitrary permutations of the sites of this construction, with no chart, decoding key or size parameter. Empty tables with no entries are invisible. A singleton instance has none.
* A short **Euclidean norm** certificate for a specified vector difference suffices for the forced reader. The circuit does not need the coefficients or the endpoint. The sufficient hypothesis can hold even when every order-based count estimate of the indicated form costs exponentially much.
* Neither the recovery nor the existence of a formal certificate controls that norm on all singleton inputs. The [next test](when-the-quantum-filter-finds-a-local-law-instead-of-the-unique-answer.md) gives an obstruction for the natural choice of local tests. It also examines the response with all work retained.

All claims about these tables refer to the constructed images. Other FOUR instances need not have this form. A positive result for **all** singleton images would suffice for the old transfer, which uses only the guarantee on those images.

## The graph can be read in both directions

The old primary bits, auxiliary bits and ordering are not supplied. Recover the graph from the signed clauses by the [hub and port test](moving-the-public-word-while-checking-one-clause-at-a-time.md#matching-upper-from-the-public-clauses). Changing the site names and clause order preserves the test. The absolute names of whole rings may be arbitrary. This gives one graph vertex for each record, together with an algorithm making the true switch equalities for any independent set. There is no need to enumerate independent sets.

Grant the consistency construction in [Feige et al., Section 3](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/fglss.pdf#page=10), including the description by opposite answers in [ECCC TR96-016, page 9](https://eccc.weizmann.ac.il/report/1996/016/download/#page=9). For the **inverse** use the precise tables of the [old public graph](when-four-site-switches-carry-the-entire-forced-sign-problem.md#the-old-rows-determine-a-public-graph). All assignments within any one table are distinct. Consequently edges are exactly disagreements on common bits. The following argument needs the binary unaries and the deterministic gate chains.

1. Keep just edges in **no** triangle. Any edge incident to a seven-entry clause or a four-entry XOR gate belongs to a triangle. For an external edge pick a second record in that table with the same conflicting value. The other possible records are primary unaries, one-value pins and empty-scope records. A chain of length at least one gate has a private final bit with just one pin. Thus the retained edges are exactly the complete bipartite graphs of unary values on the primary bits, including all direct pins. Indeed no single record can disagree with two opposite unary values on the same bit. Each primary has both values. The nonisolated components reveal all primary bits up to reordering and independent bit complements.
2. Take one representative of each side as a binary unary table. Each extra vertex on a side is a pin at that value. These vertices are interchangeable within sides. For every other record, the sides it conflicts with now tell its full partial assignment on the primaries.
3. Records on three primaries come from clauses. Group them by unordered triple. If the group has $`7a`$ members and an assignment occurs $b$ times, precisely $`a-b`$ clauses prohibit it. Form those clause tables by distributing repeated records with identical assignments arbitrarily. Such a change cannot affect any edges. All records have their correct predicates in the inferred coordinates.
4. On the remaining records remove all edges caused by primary disagreements. Every residual edge is private to one chain. A passing constant gives an isolated vertex with no primary bit. Each nontrivial chain has a final pin with no primary bit, and its first gate carries two primaries. Every later gate carries one new primary, distinct from all the earlier ones of this chain.
5. If there is just one gate, two rejecting records are attached to the pin, while the other two are isolated. The two rejecting tuples on that pair determine the parity required. Take the complementary passing tuples from the isolated pairs, with repetitions assigned arbitrarily. These isolated records had no other edges besides the deleted primary disagreements.
6. A chain with at least two gates stays connected. Across consecutive gates the opposite output and input classes are completely joined. In the second gate, keeping its new primary fixed leaves an edge between the two possible incoming carries. This connects the two previously distinct classes, and every subsequent record is attached. The component thus identifies its first gate by the two-primary records. Group the single-primary records by their primary and traverse the gate path from the first gate to the pin. At the first gate name the output by the XOR of the recovered values of its two bits. At each next gate the neighbors in the preceding gate specify the opposite incoming carry. Infer that carry, then name the new output by its XOR with the new primary. The last pin names the opposite of the adjacent outputs. Complementing a primary may complement some carry names but leaves this rule valid.

The result includes each recovered record's predicate as at most three binary affine tests in primary coordinates. It includes the list of old clauses and the equations of the active rows, with the caveat about empty tables. It does not identify the order of the old history or any unused rows. For an accepted primary assignment, evaluating the predicates picks exactly one record per recovered table. Conversely every full independent transversal fixes all primaries and each carry, and hence is obtained this way. In particular the recovery does not require a satisfying primary assignment.

A direct positive case follows. If the recovered equations have nullity at most $`c\log_2 M`$ for a fixed $c$, with $M$ the number of graph vertices, enumerate their affine solution space and check the clauses. This yields the unique orientation on the corresponding singleton images. Use a fair bit on recognition or search failure. Solve the new affine rows on the resulting chart, check the printed constraints, use the real mask and polarity on verification, and use a fair bit otherwise. By the [width charge](reading-the-mask-after-erasing-checks-on-a-nonbipartite-switch-graph.md#actual-signed-use-and-costs), the conditional signed mean is at least $`1/144-o(1)`$. The cap and inverse are polynomial on **both** cases. An instance with very few old active rows need not enjoy this nullity bound.

## A useful vector difference

Write $K$ for the number of recovered tables. Index a basis by a subset $S$ of the tables and a legal partial choice $a$ on it. One choice per table and pairwise agreement suffice to define legality. More generally, allow any polynomial test closed under restriction that keeps the true full choice. Take only inputs with one full choice $t$ for the success analysis. Let $e$ be the empty vector of choices, meaning the **unit** ket indexed by the empty choice. Also use $t$ for its unit ket where appropriate. The table alphabet has size at most $`d=7`$. Set $`C_k=\binom Kk`$ and $`k=|S|`$.

For each legal parent and each missing table $j$, use one row
```math
 (Bx)_{S,j,a}=x_{S,a}-
 \sqrt{\frac{K-k}{k+1}}\sum_{b\supset a} x_{S\cup\{j\},b}. \qquad (1)
```
The sum runs over its legal children on this one larger set. An empty sum is allowed. The kernel is one-dimensional. Indeed values at the top determine every earlier value by restriction. The vector with coefficient $`1/\sqrt{C_k}`$ on exactly the restrictions of $t$ is in the kernel, has squared norm $`K+1`$, and includes both $e$ and $t$ with coefficient one.

Here is the sufficient hypothesis at a specified polynomial $`D\ge1`$.
```math
 \exists y,\qquad B^*y=e-t,\qquad \|y\|\le D. \qquad (2)
```
A circuit with no access to $`y,t`$ obtains the full correct choice with probability at least $`1/(4(K+1)^2)`$ before gate errors. Size is polynomial in the input length and $D$. This statement does not require a spectral gap.

For comparison, [Ding, Gheorghiu, Gilyén, Hallgren and Li, v2, Corollary 5.6](https://arxiv.org/pdf/2111.00405v2#page=14) lower-bound the truncated condition parameter on their Boolean Macaulay system. In particular the ordinary vector of all nonempty monomial evaluations of a unique solution with weight $K$ already has squared norm $`2^K-1`$. This prompted the choice of normalization in (1). The norm of the exact kernel vector alone no longer blocks us. For [Lin and Tong, v4, Theorem 3](https://arxiv.org/pdf/1910.14596v4#page=8), the gap needed to filter the desired eigenspace may be missing. The certificate here asks only for a transition. Grant phase detection and coherent projection. The following details fix the approximation, the moving work registers and the response to rejection.

### Which filter is paid for

Put $`H=B^*B`$, $`\Lambda=K(1+dK)`$. Within one $j$ the rows of (1) have disjoint supports since the parent of each child is determined by deletion. Prepare an equal superposition of $j$'s and, conditional on $j$, map each block's normalized row to a marked coordinate. Rotate a success bit on that coordinate by success amplitude equal to the row norm divided by $`\sqrt{1+dK}`$. Undo the block and index setup or include it in the inverse. The success effect on data is $`H/\Lambda`$. A block consists of a parent and at most $d$ children. Deletion, enumeration and reversible computation of its rotation all cost polynomial time. This operates in the original labels. Unused basis states can be given a separate failure action.

Reflect in clean input work, and in the preimage of the zero-success-bit subspace. The product on the plane of an eigenvector of $H$ with eigenvalue $`\lambda`$ rotates through $`2\theta`$, where $`\sin^2\theta=\lambda/\Lambda`$. Indeed the projection of a clean unit eigenvector has squared norm $`1-\lambda/\Lambda`$, with clean component equal to that scalar times the vector. This gives orthogonal planes and the limiting one-dimensional cases. Run the uniform time test on times zero through $`P-1`$ for a power of two $P$, undoing the time superposition. The null-phase outcome has probability
```math
 a(\lambda)=\left(\frac{\sin P\theta}{P\sin\theta}\right)^2,\qquad a(0)=1.
```
The amplitude is the geometric sum on each eigenphase. Use $J$ new time registers on the same plane, copy the all-null event into a bit, and invert **every** detection step. Writing $`F(\lambda)=a(\lambda)^J`$, the clean component with bit one is $`F(H)e`$, and with bit zero it is $`(\mathrm{Id}-F(H))e`$. This follows on both phases since the two probabilities agree. The other work has squared weight $`2F(\lambda)(1-F(\lambda))`$ on an eigenvector. In particular the clean amplitude is the probability before uncomputation. Treating it as its square root would change the charge.

Choose
```math
 \sqrt{\delta}\le\frac1{4D(K+1)},\qquad P^2\ge4\Lambda/\delta,\qquad
 4^{-J}\sqrt{\Lambda}\le\frac1{4D(K+1)}.
```
Use equality for the first test and the smallest adequate values for the others. Then $`F(\lambda)\le 4^{-J}`$ above $`\delta`$, so $`\|B F(H)e\|\le\sqrt{\delta}+\sqrt{\Lambda}\,4^{-J}`$. By (2),
```math
 \langle t,F(H)e\rangle
 \ge \langle e,F(H)e\rangle-D\|BF(H)e\|
 \ge\frac1{2(K+1)}.
```
The last step uses the exact kernel contribution and nonnegativity of $F$. All entries being paired are real. Checking the top and all original predicates now gives the stated probability. The exact certificate may be much more costly to find than to use in this analysis.

On the clean passing result compute the sign by solving the actual printed rows on its chart. Use independent fair signs on all failures, including dirty work. On the singleton images every full verified choice is $t$. The same width argument gives a conditional mean at least $`1/(576(K+1)^2)-o((K+1)^{-2})`$. Use the [full activation](one-witness-from-the-average-over-forced-histories.md#construction-cost), including inactive records, both trial layouts, actual mask and polarity. Bound the loops for recognition, block enumeration and the time test even on malformed inputs. For a uniform clock one can pad to bounds from the printed length. Reversible verification and copying the response bit followed by the inverse in a clean matrix element pay for the entire preparation, failed branches and their reversals. Use bounded-error synthesis with total norm error smaller than a fixed fraction of the guaranteed mean, including in the controlled operations. Each probe and its inverse have polynomial cost, as does printing the activation. Neither recognition of the singleton event nor an initial biased answer is required.

## What a certificate can save

Suppose every first erroneous insertion into a true restriction can be refuted by opening at most $c$ further tables on any branch, with $c$ an absolute constant. This hypothesis concerns a tree of (1) ending in rows with no children. No tree is supplied.

Use coefficient $`1/((K-k)\sqrt{C_k})`$ on every row at a true restriction. Ignoring the erroneous children these rows telescope to $`e-t`$. Each interior restriction receives total negative coefficient $`1/\sqrt{C_k}`$ from its $k$ parents. For each erroneous child, cancel its coefficient by that child's first refutation row, then continue down its tree. This needs at most $`1+d+\cdots+d^c`$ corrections per child. Each correction multiplies the incoming coefficient by at most $`\sqrt K`$ in passing to children. At a fixed table set $S$, the original parent set must be within $`c+1`$ deletions of $S$. There are only polynomially many such parents with their true choices, table decisions and error trees. Fix one tree per error. Thus at level $k$, per table set, there are polynomially many contributions with each magnitude at most a polynomial divided by $`\sqrt{C_k}`$, using also $`C_{i+1}/C_i\le K`$. Their squared sum after combining is bounded by a polynomial divided by $`C_k`$. Summing over all table sets proves (2) with polynomial $D$.

This covers the $r$ copies of the [six-table control](reading-the-mask-after-erasing-checks-on-a-nonbipartite-switch-graph.md#the-graph-the-seed-and-the-mask-coordinates), with pairwise consistency tests only. Just finish the erring copy. At six tables per copy a concrete conservative choice is $`D=(10K)^{40}`$. There are at most $`(K+1)^7`$ original sets within six deletions, at most $`7K`$ children per original set and at most $`7^7`$ correction entries per child. Each term at this set has magnitude at most $`K^6/\sqrt{C_k}`$. These controls also admit classical bounded search.

By contrast suppose a certificate is required to have the **same** coefficient $`u_{S,j}`$ on all records of each $`S,j`$. This includes mixtures of orders independent of the values, and even allows signed coefficients. Test (2) against the exact unnormalized kernel vector cut off after level $`k\lt K`$. Then
```math
 \sum_{|S|=k}\sum_{j\notin S}u_{S,j}/\sqrt{C_k}=1,\qquad
 \|y\|^2\ge \frac{1}{(K-k)\,\mathbb E_{|S|=k}(1/\ell_S)},
```
where $`\ell_S`$ is the number of legal choices on $S$. The second assertion is Cauchy with multiplicity $`\ell_S`$. On the copies, under independent fair table selection, the mean reciprocal is $`(5519/10752)^r`$ by direct counting of all $`64`$ subsets in a copy and multiplication. Conditioning on $`k=3r`$ can increase it by at most $`K+1`$. The large cost of these particular certificates does **not** block the circuit just proved. The correction rows were needed to avoid using the same value for different records.

## Checks

* [Public reconstruction](../experiments/recovering_the_public_checks_inside_a_scrambled_switch_graph.py) at `cd34e24e1` checked $`240`$ permuted graphs, $`1320`$ old affine tests and $`20160`$ primary assignments, with $`732`$ completions and $`15`$ dead systems. Stress inputs include repeated pins, repeated checks, and constants. No inference is made from missing empty tables. A separate shuffled print on $`78720`$ sites gave $`24`$ chosen tables and a switch dimension of $`25500`$. Solving the recovered equations, lifting and evaluating the result passed every one of its $`203736`$ clauses. This last test constructs a word without drawing a new affine history.
* [Matrix check](../experiments/filtering_every_recovered_table_on_the_public_four_site_product.py) at `833010afb` compared the two row constructions against $`e-t`$ in all $`187`$ coordinates for one copy. The matrix has $`578`$ rows. The numerical nonzero gap of $H$ was about $`0.34276843`$, the top projected amplitude $`1/7`$. For one copy the local correction costs **more**, about $`6.96218`$ against $`2.41523`$ in Euclidean norm. The separation concerns growing powers. Both scripts replayed on a clean archive of `833010afb`. The positive bound uses the algebraic calculation, not the observed gap.

The closest searches were for inverse consistency graphs and biclique covers, Boolean Macaulay normalization, quantum span programs and eigenstate filtering. They did not supply a norm bound for (2) on all inputs. No priority claim. Even an efficient solver for the recovered affine part can leave a general proper SAT formula. The unrestricted sign remains open.
