# How exact literals change the cost of sampling SAT rows

**Conditional on the same circuit hardness.** One common sample of genuine SAT rows can require a logarithmic factor more private negative rows for exact witnesses than for weak ones. Both signs of the common sample have minimum order. This gives a reason why passing from weak to exact witnesses on *given* rows can fail at the small budget. It leaves open the best joint cost when we may design the encoding and supports anew.

## Statement

Use the [fixed active gate rule](charging-only-true-gates-on-sat-permissions.md#a-fixed-distribution). A witness at a positive input $x$ uses a private list of genuine negatives from a common pool. Its family accepts upward on the traces on this list and rejects the empty trace. A weak witness must accept each input literal true at $x$. An exact one must also reject the opposite literals. A law succeeds if every designated AND of every circuit of at most $s$ binary gates has probability strictly below $`1/s`$ of being true at $x$ with both input traces accepted and output trace rejected. Both input signs, constants, free reuse and arbitrary depth are allowed. The circuits can depend on the entire law.

Start at an ordinary SAT permission length $`n=8\binom v3`$, with zero requiring that proper signed clause. Use the padded length

```math
V=v+6n+2,\qquad N=8\binom V3.
```

Let $`C N\le s\le n^a`$ with fixed $a$ and a sufficiently large absolute $C$. Suppose circuit complexity at the **old** length exceeds $`C'ns^2`$ for a sufficiently large absolute $`C'`$. Write $`L=s^2\ln s`$. For all sufficiently large such lengths there are two lists of length $`O(L)`$ each, one positive and one negative at length $N$, with the following properties.

* On these lists a weak law succeeds with $`O(s)`$ private rows for each witness. An exact law succeeds with $`O(s\ln s)`$. The two laws can have the same positive marginal.
* Under **any** successful law on these lists, at least $`1/4096`$ of the mass requires $`\Omega(s)`$ private rows in the weak case and $`\Omega(s\ln n)`$ in the exact case. This counts distinct rows. Here $`\ln n=\Theta_a(\ln s)`$. Even allowing arbitrary weights and multiple witnesses per positive does not remove the gap.
* The [general bounds](how-many-rows-support-an-active-gate-count.md) give $`\Omega(L)`$ distinct rows of each sign for each law since the common pool has size $`O(L)`$. A single private list need not contain every negative.

The assumption is substantial. Proving the existence of even the weak laws independently at all polynomial budgets and arbitrarily large corresponding lengths would settle [SIZE](../OBLIGATIONS.md). Propagate acceptance at true gates in a correct circuit, then union bound over its ANDs. Conversely SIZE gives the stated old-length assumption for every polynomial budget in the padded length along arbitrarily large lengths. Since $N$ is polynomial in $n$, the polynomial quantifiers agree. This argument does not generate hard distributions.

## Genuine labels with three random shares

For each permission $`z_i`$ choose independent fair bits $`a_i,b_i`$ and set $`c_i=z_i\oplus a_i\oplus b_i`$. Conditional on any old word, each of the three blocks is a uniform binary vector. Every two distinct share positions are independent. A signed share means either the share itself or its complement.

For each old signed clause $`u\lor v'\lor t`$, use private names $`p,q,r,w,k,d`$. Require each of $`p,q,r`$ to equal its share bit. Each such unit uses four proper clauses, adjoining two common fresh fillers with every choice of signs. Impose $`w=p\oplus q`$ and $`k=w\oplus r`$ by forbidding their four violating corners apiece. Require

```math
(k\lor u\lor d)\land(\neg d\lor v'\lor t).
```

Release every unused clause. The private triples used by different indices cannot collide. There are exactly $`22n`$ compulsory clauses. Eliminating $d$ gives the old clause guarded by $k$, which equals its permission. Thus satisfiability is unchanged in both directions. Every physical permission is a constant or a signed share. All shares can be read back by fixed literals. With the first two blocks fixed, each physical permission is a constant or an old signed literal.

## Sampling a common pool

Take $`\delta=1/(1000s)`$. The [minimax and threshold argument](how-many-rows-support-an-active-gate-count.md#a-sufficient-hardness-assumption) applied to all old positives and negatives gives probability measures on the two signs with positive acceptance at most $`\delta`$ plus twice negative acceptance, for every test of size $`2s`$. Indeed failure would give a mixture with minimum positive hit rate $`p\gt\delta`$ and negative hit rate below $`p/2`$. Thresholding $`O(n/p)`$ samples with a linear cost adder and union bounding over the whole cube contradicts the hypothesis. Here every positive participates directly.

Let $`\mu,\nu`$ be the respective laws after random sharing and encoding. Fixing the first two blocks and then averaging shows

```math
\mu(h)\le\delta+2\nu(h)
```

for every physical test of size $`2s`$. Take $`Q=\lceil K L\rceil`$ independent negatives from $`\nu`$. With probability tending to one their empirical law $`\widehat\nu`$ satisfies simultaneously

```math
\nu(h)\le\delta+2\widehat\nu(h)
```

for the same tests. For each exception candidate with $`\nu(h)\gt\delta`$, the lower tail costs at most $`\exp(-Q\delta/8)`$. There are $`\exp(O(s\ln s))`$ tests since $`N\le s`$. Choose $K$ large. Also every two distinct share positions realize each joint setting on at least one eighth of the list by a union bound on the binomial tails. This last property includes all one-position matches.

Draw $`P=\lceil K L\rceil`$ positives independently from $`\mu`$. For each one, draw two private lists independently with replacement from the same empirical negative pool. Use lengths $`b=\lceil K' s\rceil`$ for the weak law and $`b=\lceil K' s\ln s\rceil`$ for the exact law. Each complete positive and private lists are independent of the other draws given the pool. With high probability all private lists contain all share pair settings, since there are polynomially many draws and settings and each failure costs at most $`(7/8)^b`$. Hence every positive has matches at any two physical positions within its own list, including constants and repeated shares. Use the nonempty-trace family for the weak law. For exactness use the [greatest exact family](charging-only-true-gates-on-sat-permissions.md#reconstruction-by-the-greatest-exact-family), accepting a trace precisely when each physical position has a matching row in that trace.

## Bounding active failures

Fix an AND output function $g$ from a circuit of size at most $s$, and put $`q=\nu(g)`$. We bound the chance of a true output rejected by the family. This event includes all active losses. The bounds use the acceptance predicates directly even on the exceptional lists that fail literal consistency, which will be discarded at the end.

For the weak list the chance is at most
```math
(\delta+2q)\exp(-b\max(q-\delta,0)/2)
\le 3\delta+4/(e b).
```

For a private exact list let $T$ consist of every signed share with no $g$-hit satisfying that sign on the list. For any set $U$ of signed shares put

```math
h_U=g\land\bigvee_{\ell\in U}\ell.
```

These tests fit $`2s`$, even when $U$ depends on the samples. With $T$ fixed, a true rejected output implies $`h_T(x)=1`$. A missed constant position requires an empty trace, in which case both signs of every share belong to $T$. The positive draw is independent of its private list conditional on the common pool. Thus the probability is at most $`\delta+2\mathbb E\nu(h_T)`$. If $`q\le16\delta`$, simply use $`\mu(g)\le33\delta`$. Otherwise split the signs as follows.

1. A sign is abundant if $`\nu(g\land\ell)\ge q/4`$. Its empirical probability together with $g$ is at least $`q/16`$. The contribution of all abundant signs to $`\mathbb E\nu(h_T)`$ is at most
```math
q\min(1,6n\exp(-bq/16))
\le 16(\ln(6n)+1)/b.
```
2. There are at most $`d=96\ln(3/q)`$ remaining signs. In a single block there are never two such signs on one position. If there are $j$ of them, their sum has the fair binomial law before conditioning and mean at most $`j/4`$ given $g$. Given $g$, with probability at least $`1/3`$ the sum is at most $`3j/8`$. Before conditioning that event has probability at most $`\exp(-j/32)`$ by the binary lower tail. Thus $`q/3\le\exp(-j/32)`$. Sum the bound over three blocks.
3. Let $R$ be the set of those remaining signs. Every $`U\subseteq T\cap R`$ has $`h_U`$ absent on the private list. For $`u\ge0`$, the empirical inequality and a union bound over at most $`2^d`$ subsets of **fixed** $R$ give
```math
\Pr\left[\nu(h_{T\cap R})\gt\delta+2(d\ln 2+u)/b\right]\le e^{-u}.
```
Integrating gives at most $`\delta+2(d\ln 2+1)/b`$ for this contribution in expectation. This charges the additive error once for the entire union.

Since $`q\gt16\delta`$ gives $`d=O(\ln s)`$, a sufficiently large $`K'`$ puts the failure probability below $`1/(20s)`$ in both experiments. Take the uniform law on the $P$ positive draws and their respective lists. An upper tail at $`1/s`$ for one designated gate costs at most $`(e/20)^{P/s}`$. Increasing $K$ pays for all circuits and gates simultaneously. Together with the consistency checks this proves existence with high probability.

## Why exact witnesses need more rows on this very pool

Set $`k=\lfloor(\log_2 n)/2\rfloor`$. With high probability no choice of at most $k$ pool rows matches all the first-block positions of any of the $P$ positives, allowing different matches in different positions. Indeed for any fixed positive and $j$ distinct row indices the probability of covering the block is

```math
(1-2^{-j})^n\le \exp(-\sqrt n)
\quad (j\le k)
```

by independent first shares. Union bound over at most $`P(Q+1)^k`$ choices, using $`s\le n^a`$. This count is unconditional on the empirical test event. Intersect the high probability events. Exactness now rejects any trace with at most $k$ distinct rows. All those rows satisfy an opposite literal at a missed position, so acceptance would contradict upward closure. In the weak case use $`k=0`$ below.

Take **any** successful law on these supports. By the [common conflict step](charging-only-true-gates-on-sat-permissions.md#extracting-one-positive-law-from-arbitrary-witnesses), for $`s\ge C N`$ one fixed signal $T$ has both signs accepted on an event of mass at least $`1/2048`$. The conflict uses the private traces and is fixed before any further test is chosen. On this event the designated meet

```math
(g\lor T)\land(g\lor\neg T)
```

loses actively whenever $`g(x)=1`$ and at most $k$ private rows satisfy $g$. Each such event therefore has conditional probability below $`2048/s`$, provided $g$ costs at most $`s/2`$.

Use as $g$ equality to zero of a random affine binary hash of the $`3n`$ share bits to $`\lfloor\log_2(s/8192)\rfloor`$ bits. The cost is $`O(n\log s)`$ with both rails, well within the budget. Different sample words give different share strings and hence pairwise independent events of probability $`8192/s\le p\lt16384/s`$. To see independence, a random row of the linear part takes a fair value on the nonzero difference and its independent offset makes the first evaluation uniform. Repeat independently per output bit.

Fix a witness in the conflict event with $r$ distinct private rows. The chance over the hash of the designated loss is at least

```math
p-\frac{rp^2}{k+1}.
```

Indeed a positive hit escaping the loss has at least $`k+1`$ joint hits, whose expected number is $`rp^2`$. When $`r\le (k+1)s/32768`$ the displayed bound is at least $`p/2\ge4096/s`$. Average over both the conditioned law and the independent hash. The uniform upper bound $`2048/s`$ forces at least half the conditioned mass above the stated row budget. This gives the claimed original mass. The argument does not apply to every possible sample. In particular the [two-copy construction](how-many-rows-support-an-active-gate-count.md#exact-local-lists-by-changing-one-of-two-inputs) coordinates the replacements to supply all matches with just two negative hits.

## Verification

[ActiveLossOnFewNegativeMatches.lean](../lean/ActiveLossOnFewNegativeMatches.lean) proves `exposed_miss` for the meet and `coverage_cost` for the weighted joint-hit inequality. The latter multiplies the bound through by the required number of matches. Lean 4.19.0 at trust zero with warnings fatal and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` reports only `propext`, `Classical.choice` and `Quot.sound`. The minimax, coding, gate costs, sampling and simultaneous quantifiers remain written.

Run `python3 -B experiments/matching_random_shares_on_genuine_sat_permissions.py` with Z3. [The check](../experiments/matching_random_shares_on_genuine_sat_permissions.py) decoded all 256 source words with three names in each of two random masks per word and four controls with four names per seed, including the full 10,193,568-bit arrays. It checked both signs of every share against disjoint changes of eight physical positions. At six names, sparse decoding uses 3,520 required clauses among 1,205,640,128 physical positions. For 16 positives and 32 negatives at each seed the minimum number of rows covering each positive ranged from four to five on the first block and from five to six on all shares. These finite controls test encoding and matches only. They carry no hardness evidence.
