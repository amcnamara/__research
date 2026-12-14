# Recovering a source word from the private leaves around logical triangles

In the [regular high-girth reduction](gluing-high-girth-expanders-on-cut-edges.md), one need never see a data occupation to recover an original low-loss word. It suffices to observe a constant number of degree-one private leaves per logical triangle batch from one common uniform perfect word on YES. Even an arbitrary independent reversal of all inspected signs in each batch is harmless. The decoder receives just one of three pair choices per original clause and constructs an orientation using semidefinite rounding. The necessary task is to produce mutually compatible choices from the instance. A related scalar decision test uses at most four private leaves and is invariant under every batch reversal.

## Recovering signed cloud means with phases retained

Use the notation of the [physical cut decoder](thermal-cuts-on-regular-graphs-of-growing-girth.md). Each base literal site $i$ has $K$ data clones. The batch for a logical edge $ij$ is a $T$-regular bipartite graph on the two clouds, with rectangle discrepancy at most $`\delta`$. Write $`b_i`$ for the mean of the clone signs in a single data word. Conditional on all data signs $x$, the private leaves are independent. A leaf on endpoints $`x_u,x_v`$ has mean $`-(x_u+x_v)/2`$. Thus for a uniformly chosen edge of the batch the conditional leaf mean is
```math
                    \mu_{ij}=-(b_i+b_j)/2 .
```
It is the same on *every* perfect matching of that batch. A regular bipartite graph decomposes into $T$ perfect matchings, which can be found by repeated bipartite matching. The construction's occurrence clouds and signed source can also be [recovered from the bare graph](recovering-literal-fibers-from-the-regular-graph.md) for the stated choice of consistency weight $W$.

Each base site belongs to a unique triangle of occurrences. Its three batch means invert directly:
```math
                    b_i=-\mu_{ij}-\mu_{ik}+\mu_{jk}.
```
Pick one uniform edge from each of $`\ell`$ different matchings of every triangle batch. Conditional on the data these $`\ell`$ signs are independent and each has mean $`\mu_{ij}`$. Thus their empirical mean has error exceeding $a$ with probability at most $`2\exp(-\ell a^2/2)`$. To estimate all cloud means simultaneously one may instead draw without replacement within a full batch, using the conditional finite-population bound, if $`\ell>T`$; the constant-budget construction below uses only distinct matchings. Estimated signed cloud means to small constant error can be clipped, rounded by independent conditional expectations on the base graph, and synchronized by the existing decoder. The cut guarantee below also works with all batch phases erased.

A single randomized observable uses just **two distinct private leaves** if relative phases between the batches are retained. Pick a uniform base edge $ij$ including multiplicity. Independently select a uniform term from each endpoint's three-term inversion above and use its coefficient $`a_i,a_j\in\{-1,1\}`$. Read one uniform matching edge's leaf for each term, always using matching number one for the first and number two for the second. Conditional independence holds even if both terms selected the same batch. Consequently $`9a_ia_j Z_1Z_2`$ has conditional mean $`b_i b_j`$. The mean of $`(1-9a_i a_j Z_1Z_2)/2`$ is the base independent-cloud cut fraction. It differs from the physical cut fraction by at most $`2\delta`$ in conditional expectation given the data. This sampling uses only triangle leaves even when $ij$ is a consistency edge. A fair one-leaf marginal by itself is identical on every graph by global reversal.

## What a high physical cut says about its individual occurrences

There are $m$ original signed NAE triples, $2m$ base triangles, $3Wm$ base consistency edges, and $`E_0=3(W+2)m`$ logical edges. The largest base cut on YES is $`AE_0=(3W+4)m`$. Write $`d=AE_0-\mathbb E_b k_0`$, where $`\mathbb E_b k_0`$ is the expected base cut of independent signs with the individual means $`b_i`$. Always $`d\ge0`$. It is the sum of the nonnegative consistency deficit from $3Wm$ and triangle deficit from $4m$.

For a variable of occurrence degree $`d_v`$, let $`P_v`$ be the average of its positive-site means, and let $`Q_v`$ be minus the average of its negative-site means. Choose $`s_v=\mathop{\mathrm{sign}}\nolimits(P_v+Q_v)`$ (either value at a tie) and write $`t_i`$ for the resulting synchronized literal sign at occurrence site $i$. The consistency deficit for the variable is $`Wd_v(1-P_vQ_v)/2`$. The expected number of independent site bits changed by synchronizing to this particular $s$ is $`d_v(1-|P_v+Q_v|/2)`$. Since $`|P+Q|/2\ge PQ`$ on the unit square of signed means, the total number of expected changes satisfies
```math
         H=\tfrac12\sum_i|b_i-t_i|\le 2d/W .
```
Triangle edges lost in expectation are at most $2H$, since each site lies on two such edges. The consistency edges gained are at least $WH/2$, so $`W\ge4`$ gives $`4V(s)\le d`$. Here $s$ is only a comparison word; the decoder below never reads its orientations.

On YES the true thermal data satisfy
```math
                   \mathbb E_\pi d/E_0\le 2/D+2\delta,\qquad D=(W+2)T .
```
This uses the entropy bound from a synchronized optimum lifted constantly to the clouds, and the two-rectangle comparison between a fixed physical cut and its independent base means. With bounded occurrence and fixed $g,W$, both errors can be made as small as a prescribed positive constant by choosing fixed compiler parameters. The following results use this freedom explicitly.

## A source word from one phase-independent choice per clause

For each original clause use one of its two complementary triangles. In each of the three edge batches estimate $`\mu_{ij}`$ with the $`\ell`$ samples above. Report only the pair minimizing the **absolute value** of its empirical mean. The report is invariant even if each entire batch is reversed after seeing the sample. All reports must have the joint guarantee below; separate marginal pair preferences need not share a consistent word.

If $s$ passes the clause and each of its three site means differs from $`t_i`$ by less than $1/4$, the two opposite pairs have $`|\mu_{ij}|\le1/4`$, whereas the equal pair has $`|\mu_{ij}|\ge3/4`$. Errors at most $1/8$ in the three estimates therefore force the reported pair to be opposite under $s$. There are at most $8H$ sites violating the deviation requirement, and each affects at most one selected clause. The expected fraction of reports inconsistent with $s$ is at most
```math
       (1/4+16/W)\,\mathbb E_\pi d/m+6\exp(-\ell/128).
```
Choose $`\delta`$, $T$ and $`\ell\le T`$ to make this at most $g^2/128$. These are fixed constants. With probability at least $7/8$ the word $s$ violates at most $g^2m/16$ reported pair equations, by Markov's inequality. This statement allows a further small fixed fraction of adversarially replaced reports with the corresponding slack.

The decoder uses the printed literal signs to turn each reported pair into a signed two-variable equation. If some word violates a fraction $`\epsilon`$ of these equations, the unit-vector SDP minimizing their average vector loss has value at most $`\epsilon`$. For desired pair product $p$, its vector loss is $`(1-p\langle u_i,u_j\rangle)/2`$. Random hyperplane rounding violates that equation with probability at most the square root of its vector loss, by $`\arcsin t\le(\pi/2)t`$. Concavity gives a word with expected pair violation at most $`\sqrt\epsilon`$. The [deterministic hyperplane procedure](signed-source-proposal.md#deterministic-words-from-an-arbitrary-rank-gaussian-gram) attains this up to arbitrarily small fixed tolerance in polynomial time. Satisfying the reported pair guarantees passing its NAE clause. The returned word therefore beats $gm$ and can be checked against the original formula. Any uniform polynomial quantum generator giving this compatible-report guarantee on every YES would place SAT in BQP, and would give $P=NP$ under the external premise $P=BQP$. The simple decoder does not provide that generator.

## A four-leaf scalar test with independent batch reversals

For each batch put $`u_{ij}=\mu_{ij}^2`$. In a triangle with three batch values $`u_e`$, define
```math
   F=\left(\sum_e u_e-1\right)^2+\sum_e u_e(1-u_e)
     =1-\sum_e u_e+2\sum_{e\lt f}u_eu_f .
```
Let $B$ be the sum of $F$ over all $2m$ triangles and $S$ the sum of $`u_e`$ over the $3Wm$ consistency edge occurrences. For **every** box vector $b$, an upper bound on the minimum raw failure fraction is
```math
                   J(b)=\frac{4S+64(3W+2)B}{4m}.
```
Indeed $`F<1/64`$ implies $`\min(u_e,1-u_e)<1/32`$ for each edge and $`|\sum u_e-1|<1/8`$. Exactly one pair has $`u_e>31/32`$. Its endpoints have the same rounded sign and magnitudes at least $`2\sqrt{31/32}-1`$. The two small sums then force the third magnitude above $1/2$ and its sign opposite. There are at most $64B$ other triangles. After rounding all cloud means by sign, every unfavorably equal consistency edge between good triangle sites costs at least $1/4$ in $S$. At most $3W$ consistency edges touch each bad triangle, and the triangle itself costs at most two missing cuts. Thus the rounded logical deficit is at most $4S+64(3W+2)B$. Synchronizing this actual word can only improve it. On NO, $`J(b)\ge g`$ pointwise.

On a synchronized comparison sign word $t$ as above, $`B(t)=8V(s)\le2d`$. Each pair value changes by at most the sum of its two site deviations when replacing $t$ by $b$. The partial derivative of the final expression for $F$ in any $`u_e`$ has magnitude at most three, so $`B(b)\le2d+12H`$. Also $`u_{ij}\le(1+b_ib_j)/2`$, which gives $`S\le d`$ by the consistency deficit. Hence
```math
     J(b)\le\big[4+64(3W+2)(2+24/W)\big]\,d/(4m).
```
The preceding YES entropy estimate permits parameters making $`\mathbb E_\pi J\le g/4`$. It supplies a constant gap to NO without conditioning on a good draw.

For each $`u_e`$ use the product of two private leaf signs from distinct perfect matchings in its batch. Conditional on all data this has exactly the indicated mean. For $`u_eu_f`$ use the two pairs in their distinct batches of a single triangle. Conditional independence again gives the exact product. The coefficients and test types in $J$ allow a bounded estimator by sampling one summand proportional to its absolute coefficient and retaining its sign; the bound depends only on fixed $W$. At most four degree-one leaves are read, and each accessed batch occurs an even number of times. Their absolute orientations can therefore be erased independently. A uniform efficient estimator of this single expectation to fixed error smaller than half its gap gives the same conditional decision implication. The proof uses a common data law for the summands. [Leaf reconstruction and finite controls](../experiments/decoding_regular_cuts_from_private_leaves.py)

## Two leaves around a uniformly chosen vertex distinguish the gap

Use the [whole-expander lift](gluing-high-girth-expanders-on-cut-edges.md) and its normalized second singular value bound $`\delta`$. Sample a uniform data vertex and two of its distinct incident edges uniformly. Read the signs of the two corresponding private leaves in a single uniform perfect word. Their **probability of agreement has a fixed gap** between all YES and all NO outputs. This rule requires only incidence and the two observed signs. The signs must retain their relative orientation across the two edges.

To prove this, write $N=6mK$ for the number of data sites, $M=3(W+2)mTK$ for the number of physical edges, $D=(W+2)T$ for the degree and $k(x)$ for the cut size. The data marginal of a uniform perfect word is proportional to $`2^{k(x)}`$. Gauge the negative rail of each variable so that in the gauged coordinates each cut consistency edge joins equal signs. The $`2d_iK`$ sites of variable $i$ form a $WT$-regular consistency graph. Its normalized adjacency on vectors constant on individual clouds is that of a complete regular bipartite quotient, with eigenvalues $1,-1$ and possibly $0$. The orthogonal subspace has operator norm at most $`\delta`$. Indeed each batch maps a centered cloud vector to one of norm at most $`\delta`$ times its norm, and the squared norm of each convex average of outputs is at most the average of their squared norms. Regularity gives the same averaging weights on summing over the output clouds. The second largest eigenvalue is therefore at most $`\delta`$. Applying its Rayleigh bound to the centered indicator of a set of $j$ sites of at most half the fiber size shows that its boundary has at least $`WT(1-\delta)j/2`$ edges.

Let $`\sigma`$ take the majority of the gauged sites in each fiber, with a fixed tie rule. Let $h$ count minority sites across all fibers and write $`V(\sigma)`$ for the resulting number of original failed clauses. Synchronization gains every edge on the minority boundary in each fiber. Each changed site can lose at most $2T$ triangle edges. A synchronized word has cut size $`AM-4TK V(\sigma)`$. Consequently, with $`\mathcal B=T[W(1-\delta)/2-2]`$,
```math
              AM-k(x)\ \ge\ 4TK V(\sigma)+\mathcal B h.
```
Choose fixed $`W>4`$ as above and $T$ sufficiently large for a positive $`\mathcal B`$. This proves that the lifted optimum equals the synchronized optimum for every signing. On YES the entropy bound for $`2^{k(x)}`$ gives $`\mathbb E[AM-k]\le N`$: the base-two log partition function is at least $AM$, while the entropy of the data is at most $N$. Hence $`\mathbb E V(\sigma)/m\le 3/(2T)`$.

Every named data site, on **any signing**, is a minority site with probability at most
```math
       \eta=\frac{2^{-\mathcal B}}{1-(WT)^2 2^{-\mathcal B}}.
```
Here and below choose $T$ large enough that the denominator is positive. If the site is in the minority, take its connected component $C$ among the minority sites of its consistency graph. It has size $j$ at most half the fiber size. Changing the sign on $C$ gains its entire consistency boundary, at a cost of at most $2Tj$ external edges. For a fixed $C$ this flip is injective and multiplies the data weight by at least $`2^{\mathcal Bj}`$. A depth-first walk of a spanning tree gives at most $`(WT)^{2(j-1)}`$ possible connected sets of size $j$ containing the site. Sum the bounds over $j$. The comparison works with any exterior data pins held fixed, and also within any prescribed vector of majority signs, since correcting minority sites preserves its sector. The tie convention is compatible with this correction.

Given the data, the two observed leaves are independent. Each is fair if its edge is cut, and equals the negative of the central data sign otherwise. The conditional mean of their product is thus the indicator that **both edges are uncut**, for a specified wedge. For a word $x$ the mean over wedges is $`\sum_v u_v(u_v-1)/(ND(D-1))`$, where $`u_v`$ is the number of its uncut incident edges. Synchronizing changes this mean by at most $3h/N$: all three vertices of the sampled wedge have uniform one-site marginals. For a synchronized word set
```math
       \beta_0=\frac{2T(T-1)}{3D(D-1)},\qquad
       \beta_1=\frac{2T(2T-1)}{D(D-1)},\qquad b=\beta_1-\beta_0.
```
In a passed original clause two of every three sites in each triangle have $T$ uncut neighbors, the third none. In a failed clause every site has $2T$ uncut neighbors. All consistency edges are cut. The synchronized wedge mean is exactly $`\beta_0+b V(\sigma)/m`$. Thus the true product means obey
```math
     \text{YES}\ \le\ \beta_0+\frac{3b}{2T}+3\eta,\qquad
     \text{NO}\ \ge\ \beta_0+bg-3\eta .
```
At fixed $W$ the number $b$ tends to $`10/[3(W+2)^2]\gt 0`$ as $T$ increases, and $`\eta`$ tends to zero. Choose one admissible fixed $T$ large enough for a strict constant separation. The agreement probability is one half plus one half the product mean. Both single signs are fair on every input by global reversal. A uniformly polynomial-time bounded-error quantum estimate of this one joint probability within less than half its separation on all outputs would decide SAT in BQP. The step from the graph to such an estimate remains open.

### Two prescribed leaves with their batch orientation erased

There is also a two-leaf rule robust to independent reversals of all the signs in each logical batch. Choose a uniform triangle-edge batch and any two *distinct* specified physical edges in it, fixed before the word is drawn. If all their endpoints match their majority signs, the conditional expectation of the leaf product equals the indicator that the synchronized logical endpoints agree. This follows from independence of the private signs at cut edges and from their common value on two uncut synchronized edges. A union bound over the four endpoints costs at most $`8\eta`$ in the bounded product expectation. Among the three edges of a synchronized triangle the fraction equal is $1/3$ on a pass and $1$ on a failure. The raw product mean is consequently at most $`1/3+1/T+8\eta`$ on YES and at least $`1/3+2g/3-8\eta`$ on NO. Fixed $T$ resolves this gap as well. Taking one uniform edge independently in each of two distinct matchings gives the sharper conditional product $`\mu_{ij}^2`$.

For word recovery one can now preselect any $s$ distinct leaves per batch, with $s$ fixed. In one triangle of each clause report a batch exhibiting both signs if one exists, breaking ties arbitrarily. A passed synchronized clause has two opposite pairs. If all inspected endpoints match their majority values, an equal pair never exhibits both signs, and on a fixed opposite pair the probability of missing the two signs is $`2^{1-s}`$. Conditional on the data the private draws used here are genuinely independent. The expected fraction of wrong pair reports on YES is at most $`3/(2T)+6s\eta+2^{1-s}`$. Choose $s$ and then $T$ to fit the $g^2/128$ budget of the deterministic SDP decoder above. Even the locations of the selected leaves within each batch can be prescribed without knowing any variable orientations. [Exact energy and wedge checks](../experiments/decoding_regular_cuts_from_private_leaves.py)
