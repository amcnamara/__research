# Randomized query lower bounds for bounded witness relations

Fix $`\delta>0`$. For every sufficiently large verifier width $v$ and every multiplicity $`s\ge1`$, there is a total verified search relation and a distribution on tables with **exactly one valid name** such that any randomized classical-query solver with average success at least $2/3$ spends at least $`c s v^{2-\delta}`$ true queries **in expectation on that distribution**. The constant $`c>0`$ is absolute. The relation has intrinsic maximum verifier width exactly $v$ and maximum number of simultaneous names exactly $s$, attained together. The solver may return any valid name and may choose when to stop. For the growing cubic construction the lower holds even for returning just a failed vertex. [Relation, named verifier and deterministic predecessor](optimal-query-lower-bounds-for-bounded-witness-relations.md)

## An exact cost transfer on the single-defect distribution

Let a connected cubic graph have $`n\ge16`$ vertices, $N=3n/2$ edges and edge expansion at least $`h>0`$. Take odd total prescribed charge. Choose a uniform hidden vertex $r$, then choose a uniform edge word $b$ with only $r$ violated. We also allow conditioning on $`r\ne u`$ for one specified vertex $u$. Independently for each edge $e$ given the **whole** $b$, draw $`x_e`$ from a public law $`\mu_{b_e}`$. The two laws are supported on the respective fibers of a total Boolean function $f$. For an integer $`t\ge0`$, suppose every deterministic tree of depth at most $t$ on one block has terminal transcript laws under $`\mu_0,\mu_1`$ at total variation distance at most $`\varepsilon`$.

If a randomized algorithm takes $T$ true reads on average under this lifted law, there is an outer simulator having the same visible transcript law and querying at most
```math
                       \varepsilon N+T/(t+1)
```
outer edges in expectation. Here $T$ can count distinct addresses because repeated reads are cached. The outer distribution may correlate all its edge bits. The proof first conditions on them.

At a local transcript $z$ let $`p_i(z)`$ denote its mass under $`\mu_i`$, and $`m(z)=\min_i p_i(z)`$. A fresh query gives children $za$ for $a=0,1$. The online simulator of Ben-David, Blais, Göös and Maystre continues without reading the outer bit by assigning unconditional masses $m(za)$ to those children. From its unrevealed state at $z$ the respective probabilities are $m(za)/m(z)$. The remaining mass $`m(z)-\sum_a m(za)`$ reveals the outer bit. All paths with a revealed bit $b$, including those first revealed now, move to child $za$ with relative weight $`p_b(za)-m(za)`$. A path of zero mass needs no transition. This is Algorithm 1 and Theorem 11 of their paper. [Primary simulation theorem](https://cs.uwaterloo.ca/~eblais/assets/pdf/randomised_composition.pdf)

For a deterministic schedule and a fixed $b$, the unconditional mass of a visible history with local records $`z_e`$ and *exactly* the revealed edge set $A$ is
```math
        \prod_{e\in A}\big(p_{b_e}(z_e)-m(z_e)\big)
                 \prod_{e\notin A}m(z_e).
```
Prove this by induction, initially with every bit unrevealed. At an updated edge, the two sources of revealed mass together have weight $`p_b(z)-\sum_a m(za)`$. The residual transition apportions this into the child differences. Every other factor is unchanged. This remains true when the smaller likelihood changes at the child. Repeated queries copy their answer. Summing over $A$ gives the actual product marginal on any visible stopped transcript. The finder sees the simulated bit answers. Its schedule and stopping rule depend only on its own randomness and those answers. Fixing its randomness proves the same assertion for randomized finders.

To price edge $e$ through its $t$-th distinct query, sum out the reveal flags of all other edges. The product identity permits replacing their simulated values by independent entire blocks drawn from the correct laws. Fix these blocks and the finder's random seed. Up to stopping or that $t$-th query, the local observations at $e$ then form a deterministic decision tree of depth at most $t$. On its leaves the total unrevealed mass is $`\sum_z \min(p_0(z),p_1(z))`$, so the probability of an early reveal is their transcript total variation, at most $`\varepsilon`$, for either $`b_e`$. Integrate over the fixed data and sum over edges. Every other reveal requires at least $t+1$ actual queries at its own edge. This proves the transfer without a union bound on erroneous simulations or a loss growing with the number of interleavings.

The single-defect theorem gives success at most $1/n+j/(hn)$ after at most $`j\lt hn/2`$ outer queries. Conditional on $`r\ne u`$, this upper bound costs at most a factor $n/(n-1)$. Take $`j=\lfloor hn/4\rfloor`$. Either bound is at most $1/3$ for $`n\ge16`$. A simulator of success at least $2/3$ must exceed this cap with probability at least $1/3$, since truncating and giving any default can reduce success by at most that probability. Its expected outer cost is at least $`(j+1)/3\ge hn/12`$. For $`\varepsilon=h/48`$ the early reveals cost at most $hn/32$, giving
```math
                         T\ \ge\ (5hn/96)(t+1).
```
The same proof applies to any successful name which maps to a failed vertex. [Expansion and finite single-defect success curve](locating-a-unique-failed-row-on-a-signed-cubic-expander.md)

## Choosing the inner laws and the names

Write $`r_f=R_{1/3}(f)`$, with a hard query cap and worst-input correctness. Set $`\eta=h/192`$ and take an odd integer $M$ with $`\exp(-2M\eta^2)\le1/3`$. Use $`t=\lfloor(r_f-1)/M\rfloor`$. If a randomized depth-$`t`$ tree achieved success $`1/2+\eta`$ everywhere, majority of $M$ independent repetitions would compute $f$ with at most $`Mt\lt r_f`$ queries and error at most $1/3$. Finite minimax therefore supplies a distribution $`\lambda`$ such that every depth-$`t`$ deterministic tree, with any answer assigned to its leaves, has average success at most $`1/2+\eta`$.

Let $`a=\Pr_\lambda(f=0)`$. Constant classifiers give $`|a-1/2|\le\eta`$, so both conditional laws exist. Set $`\mu_i=\lambda(\,\cdot\mid f=i)`$. For each such tree with transcript laws $`P_i`$, the optimal leaf decisions imply $`\|aP_0-(1-a)P_1\|_1\le2\eta`$. Subtracting the two marginals and applying the triangle inequality gives
```math
            {\rm TV}(P_0,P_1)
                \le \|aP_0-(1-a)P_1\|_1+|1-2a|
                \le4\eta=h/48 .
```
Thus $`t+1\ge r_f/M`$ and the lifted single-defect law costs $`\Omega_h(nr_f)`$ expected true queries. This is a direct distributional calculation for the specified outer search relation. Full randomized complexity of a Boolean outer function also implies multiplicative composition by the noisy-query results of Chakraborty and coauthors. [Primary theorem on full outer complexity](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2023.63)

Now use two-sided unambiguous cell partitions of width $w$ and the total functions of Ambainis, Kokainis and Kothari with $`R_{1/3}(f)\ge w^{2-o(1)}`$. As in the deterministic construction, a name specifies a failed vertex and the three unique cell IDs on its incident blocks. It accepts exactly when the three named cells hold and their indicated bits violate the charge. Some single table attains $s=n-1$ names each requiring $3w$ independent fixed coordinates. Independent blocks on the single-defect distribution give a unique full name at **every** sampled table. [Primary randomized separation, theorems 1.3 and 5.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol050-ccc2016/LIPIcs.CCC.2016.4/LIPIcs.CCC.2016.4.pdf)

For prescribed large $v$, the parameterized theorem gives $`3w\le v`$ and $`r_f\ge v^{2-\delta}`$ by the fixed-exponent choice in the deterministic note. Require every name to report the true values of $v-3w$ extra shared bits. These bits can be set to zero in the hard law. For even $s$ at large graph order, grant one vertex $u$ two alternative tags, choose another vertex as the only nonfailure on the maximal table, and restrict the hard distribution to $`r\ne u`$ as above. Odd $s$ needs no second tag. Cubic expanders exist at all sufficiently large even orders with a uniform positive $h$. This gives the stated constant uniformly in the two parameters.

For the finitely many smaller $s$, use two vertices with opposite charges joined by three parallel edge blocks. Give one vertex $s$ alternative tags and the other one. Set the first two blocks to the same unknown word $x$ and the third block to a fixed word, choosing its output so the vertex with one tag is the unique failure. The hard input then has a unique name which explicitly reports the cell of $x$ and hence $f(x)$. Simulate a finder on this restriction from one unknown $x$, reusing all duplicated coordinates. Under $`\lambda`$, depth $t$ succeeds with probability at most $`1/2+\eta`$, so any finder with average success $2/3$ and expected cost $T$ must have $`T\ge(t+1)(1/6-\eta)`$ by truncation. The relation itself still admits a table attaining the prescribed multiplicity and width. This last small-$`s`$ distribution uses correlated duplicate blocks and applies to outputting the full name.

## Finite controls with changing likelihood order

For four-majority, give the zero law weight two on the word with only the distinguished bit set and weight one on each of the three words with exactly two nondistinguished bits set. The one law is its bitwise complement. Each coordinate is one with probability $2/5$ or $3/5$ respectively. This gives optimal one-probe total variation $1/5$ among all such pairs of laws: the weighted score (the distinguished bit twice and each other bit once) has expectations differing by at least one across opposite outputs and has total coefficient five.

The rational checker computes the joint distribution over every visible prefix and the entire set of previously revealed labels, then independently sums the raw atom laws. It verified 50,582 flagged prefix probabilities, 278 strict switches of the smaller likelihood, 2,408 reachable zero-overlap prefixes, 457 repeat queries and 84 stopped-tree expected-cost bounds. A control which resamples from the ordinary full conditional after revelation gives first-coordinate probability $12/25$ where the correct value is $2/5$. The residual mass is essential. [Executable simulator](../experiments/simulating_classical_queries_inside_witness_blocks.py) · [Exact interleaving and cost checks](../experiments/check_simulating_classical_queries_inside_witness_blocks.py)

On the $`K_4`$ unique-defect distribution a query to the first coordinate of every block has optimal posterior vertex success $159/625$ with mean $6/5$ revealed edges. For the actual chart-bearing name, the optimal success is $104/3125$. Use the visible responses to choose one incident block of a most likely defect and revisit it twice at adaptive addresses. The seventh read raises full-name success to $711/15625$ with **zero additional mean reveals**. The eighth raises it to $181/3125$ and costs a further $1003/2500$ reveals on average. These are optimal final decisions for these specified schedules. The checker enumerated 131,072 weighted block tuples with one valid name each.

## Success probability at widths one and two

For two-read verifiers, let the required success on every input be $`p\in(0,1]`$. The worst optimal **expected** cost over relations of multiplicity $s$ is $`p\log_2 s+O(1)`$, with an absolute additive constant. With probability $p$ run the logarithmic deterministic solver and otherwise output any name. Conversely, on the path with $2s$ equiprobable single-descent words, the output must identify the descent to succeed. The full transcript has at most one bit of conditional information per paid read. This holds at random stopping since, for each independent random seed, the terminal answer strings form a prefix code. Fano's inequality gives $`I\ge p\log_2(2s)-1`$, proving the expected-cost lower.

With a hard cap, the corresponding worst optimum is $`\max(0,\log_2(ps))+O(1)`$. A depth-$`j`$ tree can be correct on at most $2^j$ of the $2s$ uniquely answered words, also on average after randomization. For the upper take the deterministic tree of depth at most $`\log_2 s+O(1)`$. After at most $`\max(0,D-\lfloor\log_2(1/p)\rfloor)`$ paid answers, guess all remaining replies with fair independent bits, caching repetitions. The chance that every guessed answer agrees with the actual path is at least $p$. At width one, a complementary pair of unary certificates always suffices unless there is a free constant name. [Deterministic implication solver and sharp chain](finding-a-witness-with-one-or-two-table-reads-per-verifier.md)

The coherent follow-up gives matching square-root order on the cubic vertex problem and separates the cost of finding the defect from extracting its three cell identifiers. [Uniform odd-layer bound](coherent-queries-to-a-uniquely-violated-cubic-charge.md) · [Exact named cost](pricing-a-quantum-cell-name-after-a-cubic-defect-search.md)

## What the query access permits

Unrestricted private computation between classical reads, including quantum operations with input-independent initial state, gives a randomized decision process after conditioning on the classical observation history. The cost transfer applies to those reads. Coherent addressing gives a distinct positive control on these cubic graphs. Each constituent bit can be evaluated by a reversible deterministic unique-cell finder in $O(w^2)$ queries. Searching for a marked vertex with an unknown positive number of marks then costs $`O(\sqrt n\,w^2)`$ expected coherent queries, including the three cell lookups at the returned vertex. For the unaugmented cubic family this yields a genuine quantum finder. The factor depends on the expanded number of vertices. An ordinary BQP finder for succinct instances or an ordinary time separation sufficient for the conditional project objective remains open. [Quantum search with an unknown number of solutions](https://arxiv.org/abs/quant-ph/9605034)

    python3 -B experiments/check_simulating_classical_queries_inside_witness_blocks.py
    python3 -B experiments/check_named_witnesses_on_composed_cubic_defects.py
    python3 -B experiments/check_unique_defect_search_on_signed_cubic_graphs.py
