# Normalizing two prism shores without pilot tosses

Control on the reversed unary activity ticket, December 13 UTC. The [numbered mixed-pair reader](recovering-mixed-gate-weights-on-the-numbered-prism.md) needs a choice between two positive shore masses. A uniform choice there already incurs error above $0.316$ on an actual query. The [previous quadratic contest](quadratic-toss-cost-for-exact-product-comparisons.md) solves selection for arbitrary bounded-below factors with no supplied lower bound. Here the branching sampler exposes **scaled** occupancy coins. With this extra access we get a direct implementation with no pilot estimates, quadratic expected calls and an exponential tail on that scale.

## Access and cost

Write each shore mass $`g_s=D_s/\prod_i p_{si}`$. The rational $`D_s>0`$ is the all-vacant weight including scalar factors. The factor $`p_{si}`$ is the probability that site $i$ is vacant given that all preceding sites were pinned vacant on that shore. The formula follows by multiplying conditional probabilities. Exclude a shore only with an actual emptiness certificate. The one-survivor case is deterministic.

Suppose we can call fresh independent bits with means $`r_{si}=\tfrac32(1-p_{si})\in[0,1]`$. For example, if the activity is $`\mu\le2`$ and the sampler gives occupancy divided by $`\mu/(1+\mu)`$, thin its output by $`3\mu/(2(1+\mu))`$, returning zero immediately at zero activity. This part assumes the sampler itself is proved and the pins are feasible. A bare unscaled occupancy toss does not supply the stipulated coin by thinning.

The target odds are $`D_0\prod_i p_{1i}:D_1\prod_i p_{0i}`$. The two lists **cross**. Let $K$ be the least power of two at least the larger list length and at least one. Normalize the two constants by their maximum. Take a $K$-th root of each side, run a fair two-coin race, and square the resulting odds $`\log_2 K`$ times. Reviewer 3033 and the run coordinator independently proposed this root race. A direct root coin at every site would cost up to linear work per side. The following implementation samples the entire product root with bounded expected calls.

## An exact product root

For a list of length $`m\le K`$, select a uniform index among $K$ slots and return zero on padding. Otherwise choose $`J\ge1`$ geometric with stop probability $1/3$. Return one if a $1/J$ test succeeds and all $J$ fresh scaled bits at that index are one. The resulting mean is
```math
 z=\frac1K\sum_{i=1}^m\sum_{j\ge1}
     \frac{(2/3)^{j-1}}{3j}r_i^j
   =-\frac1{2K}\log\prod_{i=1}^m p_i
   \le\frac{\log 3}{2}.
```
A call costs at most $m/K$ scaled tosses in expectation since the $1/J$ test precedes the $J$ requests. This uses the normalized occupancy directly and has no unknown real parameters in its code.

At trial $`t=1,2,\ldots`$ continue with probability $z/t$, using a uniform integer test and the preceding coin. Return one if the run of consecutive successes has even length. Its probability is $`\sum_{\ell\ge0}(-z)^\ell/\ell!=e^{-z}`$, by the tail probabilities $`z^\ell/\ell!`$. This is the exponential coin of [Canonne, Kamath and Steinke, Algorithm 1](https://arxiv.org/pdf/2004.00010#page=30) with the rational test replaced by a stochastic one. Two independent successes give $`(\prod_i p_i)^{1/K}`$. The expected number of scaled calls is at most $`2e^z m/K\le2\sqrt3`$. Empty lists return one. [Product root implementation](../experiments/prism_shore_product_coins.py)

## Choice and tail

For each race attempt choose a fair side. Test its normalized constant root against an independent uniform binary fraction, comparing $K$-th powers of successive dyadic endpoints to the known rational. Equality with the random limit has probability zero. The unresolved probability after $b$ bits is at most $`2^{-b}`$, and integer comparison costs polynomial work in $K,b$ and the input bits. If that test passes, require an independent product-root success. Repeat on rejection. One side has normalized constant one and product root at least $1/3$, so the return probability is at least $1/6$. The two possible winners have odds equal to the $K$-th root of the desired odds.

At each subsequent level draw two independent previous-level winners and repeat until they agree. If one wins with probability $u$, then acceptance has probability $`u^2+(1-u)^2\ge1/2`$ and the odds square. Thus the final odds are exact, with at most $K^2$ expected base winners and at most $`12\sqrt3 K^2`$ expected scaled calls. The expected cost estimate allows correlation between the winner and work of a trial, since each trial is entered independently of its own coins.

For the tail, the squared-odds procedure consumes precisely the sequence of base winners needed for a walk with steps $+1,-1$ to hit $`\pm K`$ starting from zero. At distance scale $a$, two successive exits of radius $a$ from their respective starts either return to the initial point or first hit distance $2a$. This proves the identification by induction. From any interior position, the remaining exit time is bounded by the time to move distance $2K$ from there, of mean at most $4K^2$ by the same argument. By Markov's inequality and independence of fresh increments, the probability of using more than $8hK^2$ base winners is at most $`2^{-h}`$ for every positive integer $h$.

Each base winner costs a number of scaled calls with a uniformly bounded exponential moment. A log test uses at most a geometric length. Each exponential test uses at most one plus a geometric number of such lengths, by the independent $1/t$ gates for $`t\ge2`$. A single race attempt therefore has cost $C$ with $`\mathbb E e^{\theta C}\le1+O(\theta)`$ uniformly for small positive $`\theta`$. For a rejected attempt the unnormalized moment is at most $`5/6+O(\theta)<1`$. Summing the geometric series over rejected attempts proves the base-winner claim. Pre-generate $8hK^2$ independent base winners and their costs, including any unused suffix. An exponential Markov bound on that fixed sum gives probability at most $`2^{-h}`$ of exceeding $`C_0 h K^2`$ calls for a sufficiently large absolute $`C_0`$. Combining the two bounds gives a tail at most $`2^{1-h}`$ without assuming cost and direction independent. This bound counts calls to the scaled sampler. A cutoff on actual work can bias the returned answer. The exact procedure has no cutoff.

At the abstract coin interface quadratic dependence is necessary even at a tie. Give both lists length $K$, identical constants, and scaled probabilities $`1/2\pm t`$ on opposite sides. The derivative at zero of the output probability has magnitude $K/2$, since the vacancy factors are $`(2/3)(1\mp t)`$. The transcript divergence from zero to $t$ is $`\mathbb E_0 T`$ times $`-\tfrac12\log(1-4t^2)`$ for $T$ scaled tosses. This follows by summing the stopped log likelihood increments, which are bounded for fixed small $t$. Infinite mean already suffices. Data processing to the output bit and passage to zero give $`\mathbb E_0 T\ge K^2/4`$. The bound concerns unknown independent coin parameters. The numbered clauses and an explicit kernel can contain more information.

## Checks and scope

[Exact tapes and rational enclosure checks](../experiments/check_prism_shore_product_coins.py) cover padding, empty products, both exponential stopping mechanisms, 32 geometric levels and both outcomes at each occupied site. The five products $1,1/3,1/27,5/21,10/27$ use respective powers $1,1,3,4,8$. The tail of the log test beyond length 32 is bounded by $`(2/3)^{32}/33`$. Odd and even exponential Taylor truncations enclose each answer within $`10^{-6}`$, checked by raising the rational endpoints to the required power. A separate seeded run used 81,920 draws as a frequency check. The proof gives exactness. The remaining physical obligations are recovery of both kernels, scaled conditional access and restoration of the original named thermal law.
