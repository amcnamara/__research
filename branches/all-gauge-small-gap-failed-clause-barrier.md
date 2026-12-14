# A fixed-fraction repair barrier for every admissible zero gauge

There is a connected proper SAT family of maximum occurrence seven such that uniform failed-clause repair from an exact passive center draw hits loss below $`\eta m`$ by polynomial time with probability $`\exp[-\Omega(n)]`$, for **every** choice of the compiler zero word failing at least $m/8$ old rows. Here $`\eta=2^{-32}/36`$ is a fixed positive constant and $m=9n$. A different degree-eight family reaches the full $m/32$ tolerance using the compiler's actual deterministic gauge. [Full-threshold proof](failed-clause-repair-on-a-paired-bipartite-expander.md)

Use five parts of $k=n/5$ cores. Independently for each ordered pair of distinct parts take a random permutation between them. Each core $i$ has four destinations $`j_1,\ldots,j_4`$ in distinct other parts. Pair them in a fixed order and print two rows $`(\neg x_i\lor x_{j_1}\lor x_{j_2}),(\neg x_i\lor x_{j_3}\lor x_{j_4})`$. Its seven private rows are $`(\neg x_i\lor u_i\lor v_i)`$ and, for each nonzero word of its guard pair, the two guard literals false there paired with both signs of its private dummy. The unique zero core and guard words with arbitrary dummies satisfy the formula. One private row fails whenever the core is one or either guard is nonzero. Each core and guard has degree seven, each dummy degree six.

Write $`\epsilon=2^{-32}`$. With probability tending to one every core set $E$ of size $`w\le\epsilon n`$ contains at most $4w/3$ internal directed arcs. For fixed selected arc domains the probability their images all land in the set is at most $(5w/n)^j$, even within each permutation by sampling without replacement. Union bound over the vertex set and subsets of its $4w$ outgoing arcs. The probability for size $w$ is at most
```math
       \left[16e\,5^{4/3}(w/n)^{1/3}\right]^w.
```
The bracket is less than $1/4$ throughout the range and tends uniformly to zero for $`w\le\sqrt n`$. Summation gives the claim. A disconnected component must have the same number $r$ of vertices in each of the five parts by bijectivity. The expected count of such closed sets with $`1\le r\le k/2`$ is $`\sum_r{k\choose r}^{5-20}=o(1)`$. Choose a connected realization satisfying both properties.

Let $w$ count wrong cores $`x_i=1`$, and $F$ count failures of the two-per-head rows. For $`w\le\epsilon n`$, $`F\ge2w-4w/3=2w/3`$ because a protected row at a wrong head uses at least one internal arc. Give a wrong core charge $`1+h(u_i,v_i)`$, with $h=(0,3/8,3/8,1/2)$ in binary order. Correct cores have zero charge. The sum $V$ lies between $w$ and $3w/2$. At a wrong core the three flips of its failed private row have total charge increment $-1/4$ at each guard state. At a correct core all private increments vanish. At each failed head row the three increments sum to at least $2-3/2=1/2$. Conditional on choosing either one of the $w$ wrong-core pin rows or one of the $F$ failed head rows, the mean increment is at least
```math
                \frac{F/6-w/12}{F+w}\ge 1/60
```
when $`0\lt w\le\epsilon n`$. Every omitted row holds $V$ fixed. Jumps are bounded by $3/2$. Consequently $`e^{-V/128}`$ is a supermartingale in this region by Taylor's inequality, since $`(9/8)e^{3/256}/128<1/60`$.

At any admissible compiler zero, native loss is at least $9n/8$. Its private part is at most $n$ and its head part at most $2w$, whence $`w\ge n/16`$. The passive center tail for $n/32$ changed coordinates is $`2^{1+N/32-\kappa n/64}=\exp[-\Omega(n)]`$ using $`N\le28m,\ \kappa\ge21504`$. Thus $`w\ge n/32>\epsilon n`$ at the actual start except with exponentially small probability. At a success $`w\le f<\eta m=\epsilon n/4`$, hence $`V<3\epsilon n/8`$. Each entrance below $`V=\epsilon n`$ starts at charge at least $`\epsilon n-3/2`$. Stopping the exponential supermartingale as in the full-threshold proof gives a chance at most $`\exp[-(5\epsilon n/8-3/2)/128]`$ per entrance. A polynomial cap and polynomially many trials preserve exponential decay. The tolerance is on all the printed rows and remains fixed as sizes grow. For a frontend calibrated at old gap at most $`\eta`$, it includes the actual registered pass event.

The checker verifies 106 local pin-flip and head-weight cases, enumerates 1,987 core subsets on two small lifted graphs, and runs the ordinary compiler gauge and literal walk on 900 old rows. The concentrated-error expansion is used only in the small-fraction theorem. [Constructor and checker](../experiments/critical_core_failed_clause_walk.py)

    python3 -B experiments/critical_core_failed_clause_walk.py
