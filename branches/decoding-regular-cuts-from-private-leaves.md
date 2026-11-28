# Recovering a source word from the private leaves around logical triangles

In the [regular high-girth reduction](gluing-high-girth-expanders-on-cut-edges.md), one need never see a data occupation to recover an original low-loss word. It suffices to observe a constant number of degree-one private leaves per logical triangle batch from one common uniform perfect word on YES. Even an arbitrary independent reversal of all inspected signs in each batch is harmless. The decoder receives just one of three pair choices per original clause and constructs an orientation using semidefinite rounding. The necessary task is to produce mutually compatible choices from the instance. A related scalar decision test uses at most four private leaves and is invariant under every batch reversal.

## Recovering signed cloud means with phases retained

Use the notation of the [physical cut decoder](thermal-cuts-on-regular-graphs-of-growing-girth.md). Each base literal site $i$ has $K$ data clones. The batch for a logical edge $ij$ is a $T$-regular bipartite graph on the two clouds, with rectangle discrepancy at most $\delta$. Write $b_i$ for the mean of the clone signs in a single data word. Conditional on all data signs $x$, the private leaves are independent. A leaf on endpoints $x_u,x_v$ has mean $-(x_u+x_v)/2$. Thus for a uniformly chosen edge of the batch the conditional leaf mean is
$$
                    \mu_{ij}=-(b_i+b_j)/2 .
$$
It is the same on *every* perfect matching of that batch. A regular bipartite graph decomposes into $T$ perfect matchings, which can be found by repeated bipartite matching. The construction's occurrence clouds and signed source can also be [recovered from the bare graph](recovering-literal-fibers-from-the-regular-graph.md) for the stated choice of consistency weight $W$.

Each base site belongs to a unique triangle of occurrences. Its three batch means invert directly:
$$
                    b_i=-\mu_{ij}-\mu_{ik}+\mu_{jk}.
$$
Pick one uniform edge from each of $\ell$ different matchings of every triangle batch. Conditional on the data these $\ell$ signs are independent and each has mean $\mu_{ij}$. Thus their empirical mean has error exceeding $a$ with probability at most $2\exp(-\ell a^2/2)$. To estimate all cloud means simultaneously one may instead draw without replacement within a full batch, using the conditional finite-population bound, if $\ell>T$; the constant-budget construction below uses only distinct matchings. Estimated signed cloud means to small constant error can be clipped, rounded by independent conditional expectations on the base graph, and synchronized by the existing decoder. The cut guarantee below also works with all batch phases erased.

A single randomized observable uses just **two distinct private leaves** if relative phases between the batches are retained. Pick a uniform base edge $ij$ including multiplicity. Independently select a uniform term from each endpoint's three-term inversion above and use its coefficient $a_i,a_j\in\{-1,1\}$. Read one uniform matching edge's leaf for each term, always using matching number one for the first and number two for the second. Conditional independence holds even if both terms selected the same batch. Consequently $9a_ia_j Z_1Z_2$ has conditional mean $b_i b_j$. The mean of $(1-9a_i a_j Z_1Z_2)/2$ is the base independent-cloud cut fraction. It differs from the physical cut fraction by at most $2\delta$ in conditional expectation given the data. This sampling uses only triangle leaves even when $ij$ is a consistency edge. A fair one-leaf marginal by itself is identical on every graph by global reversal.

## What a high physical cut says about its individual occurrences

There are $m$ original signed NAE triples, $2m$ base triangles, $3Wm$ base consistency edges, and $E_0=3(W+2)m$ logical edges. The largest base cut on YES is $AE_0=(3W+4)m$. Write $d=AE_0-\mathbb E_b k_0$, where $\mathbb E_b k_0$ is the expected base cut of independent signs with the individual means $b_i$. Always $d\ge0$. It is the sum of the nonnegative consistency deficit from $3Wm$ and triangle deficit from $4m$.

For a variable of occurrence degree $d_v$, let $P_v$ be the average of its positive-site means, and let $Q_v$ be minus the average of its negative-site means. Choose $s_v=\operatorname{sign}(P_v+Q_v)$ (either value at a tie) and write $t_i$ for the resulting synchronized literal sign at occurrence site $i$. The consistency deficit for the variable is $Wd_v(1-P_vQ_v)/2$. The expected number of independent site bits changed by synchronizing to this particular $s$ is $d_v(1-|P_v+Q_v|/2)$. Since $|P+Q|/2\ge PQ$ on the unit square of signed means, the total number of expected changes satisfies
$$
         H=\tfrac12\sum_i|b_i-t_i|\le 2d/W .
$$
Triangle edges lost in expectation are at most $2H$, since each site lies on two such edges. The consistency edges gained are at least $WH/2$, so $W\ge4$ gives $4V(s)\le d$. Here $s$ is only a comparison word; the decoder below never reads its orientations.

On YES the true thermal data satisfy
$$
                   \mathbb E_\pi d/E_0\le 2/D+2\delta,\qquad D=(W+2)T .
$$
This uses the entropy bound from a synchronized optimum lifted constantly to the clouds, and the two-rectangle comparison between a fixed physical cut and its independent base means. With bounded occurrence and fixed $g,W$, both errors can be made as small as a prescribed positive constant by choosing fixed compiler parameters. The following results use this freedom explicitly.

## A source word from one phase-independent choice per clause

For each original clause use one of its two complementary triangles. In each of the three edge batches estimate $\mu_{ij}$ with the $\ell$ samples above. Report only the pair minimizing the **absolute value** of its empirical mean. The report is invariant even if each entire batch is reversed after seeing the sample. All reports must have the joint guarantee below; separate marginal pair preferences need not share a consistent word.

If $s$ passes the clause and each of its three site means differs from $t_i$ by less than $1/4$, the two opposite pairs have $|\mu_{ij}|\le1/4$, whereas the equal pair has $|\mu_{ij}|\ge3/4$. Errors at most $1/8$ in the three estimates therefore force the reported pair to be opposite under $s$. There are at most $8H$ sites violating the deviation requirement, and each affects at most one selected clause. The expected fraction of reports inconsistent with $s$ is at most
$$
       (1/4+16/W)\,\mathbb E_\pi d/m+6\exp(-\ell/128).
$$
Choose $\delta$, $T$ and $\ell\le T$ to make this at most $g^2/128$. These are fixed constants. With probability at least $7/8$ the word $s$ violates at most $g^2m/16$ reported pair equations, by Markov's inequality. This statement allows a further small fixed fraction of adversarially replaced reports with the corresponding slack.

The decoder uses the printed literal signs to turn each reported pair into a signed two-variable equation. If some word violates a fraction $\epsilon$ of these equations, the unit-vector SDP minimizing their average vector loss has value at most $\epsilon$. For desired pair product $p$, its vector loss is $(1-p\langle u_i,u_j\rangle)/2$. Random hyperplane rounding violates that equation with probability at most the square root of its vector loss, by $\arcsin t\le(\pi/2)t$. Concavity gives a word with expected pair violation at most $\sqrt\epsilon$. The [deterministic hyperplane procedure](signed-source-proposal.md#deterministic-words-from-an-arbitrary-rank-gaussian-gram) attains this up to arbitrarily small fixed tolerance in polynomial time. Satisfying the reported pair guarantees passing its NAE clause. The returned word therefore beats $gm$ and can be checked against the original formula. Any uniform polynomial quantum generator giving this compatible-report guarantee on every YES would place SAT in BQP, and would give $P=NP$ under the external premise $P=BQP$. The simple decoder does not provide that generator.

## A four-leaf scalar test with independent batch reversals

For each batch put $u_{ij}=\mu_{ij}^2$. In a triangle with three batch values $u_e$, define
$$
   F=\left(\sum_e u_e-1\right)^2+\sum_e u_e(1-u_e)
     =1-\sum_e u_e+2\sum_{e<f}u_eu_f .
$$
Let $B$ be the sum of $F$ over all $2m$ triangles and $S$ the sum of $u_e$ over the $3Wm$ consistency edge occurrences. For **every** box vector $b$, an upper bound on the minimum raw failure fraction is
$$
                   J(b)=\frac{4S+64(3W+2)B}{4m}.
$$
Indeed $F<1/64$ implies $\min(u_e,1-u_e)<1/32$ for each edge and $|\sum u_e-1|<1/8$. Exactly one pair has $u_e>31/32$. Its endpoints have the same rounded sign and magnitudes at least $2\sqrt{31/32}-1$. The two small sums then force the third magnitude above $1/2$ and its sign opposite. There are at most $64B$ other triangles. After rounding all cloud means by sign, every unfavorably equal consistency edge between good triangle sites costs at least $1/4$ in $S$. At most $3W$ consistency edges touch each bad triangle, and the triangle itself costs at most two missing cuts. Thus the rounded logical deficit is at most $4S+64(3W+2)B$. Synchronizing this actual word can only improve it. On NO, $J(b)\ge g$ pointwise.

On a synchronized comparison sign word $t$ as above, $B(t)=8V(s)\le2d$. Each pair value changes by at most the sum of its two site deviations when replacing $t$ by $b$. The partial derivative of the final expression for $F$ in any $u_e$ has magnitude at most three, so $B(b)\le2d+12H$. Also $u_{ij}\le(1+b_ib_j)/2$, which gives $S\le d$ by the consistency deficit. Hence
$$
     J(b)\le\big[4+64(3W+2)(2+24/W)\big]\,d/(4m).
$$
The preceding YES entropy estimate permits parameters making $\mathbb E_\pi J\le g/4$. It supplies a constant gap to NO without conditioning on a good draw.

For each $u_e$ use the product of two private leaf signs from distinct perfect matchings in its batch. Conditional on all data this has exactly the indicated mean. For $u_eu_f$ use the two pairs in their distinct batches of a single triangle. Conditional independence again gives the exact product. The coefficients and test types in $J$ allow a bounded estimator by sampling one summand proportional to its absolute coefficient and retaining its sign; the bound depends only on fixed $W$. At most four degree-one leaves are read, and each accessed batch occurs an even number of times. Their absolute orientations can therefore be erased independently. A uniform efficient estimator of this single expectation to fixed error smaller than half its gap gives the same conditional decision implication. The proof uses a common data law for the summands. [Leaf reconstruction and finite controls](../experiments/decoding_regular_cuts_from_private_leaves.py)
