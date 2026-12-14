# Optimal allocation of sign queries on a path at two thermal rates

Consider a connected signed equality path with $`n_i`$ edges of each of two public types, $`n=n_1+n_2`$ and $`n_i\ge a n`$ for a fixed $`a>0`$. Every edge has its own hidden sign. Its active thermal error probability is $`p_i=t_i/(1+t_i)`$ for fixed odds $`0\lt t_1\lt t_2<1`$. Given the signs, the target has a fair root and independent edge errors. A sampler can inspect at most $n-k$ signs on every draw, choosing edges adaptively. Write $`C^*`$ for the smallest worst-signing relative second moment $`\sum_x P(x)^2/Q(x)`$ on the complete active source. A single and a doubled edge penalty on a path realize two such rates. [One-rate model and estimates](thermal-query-threshold-on-a-signed-equality-path.md)

Put $`m=n_1p_1+n_2p_2`$, $`S=n_1p_1^2+n_2p_2^2`$, and $`\delta=(k-2m)_+`$. Bounded cost is possible exactly when $`\delta=O(\sqrt n)`$, and polynomial cost exactly when $`\delta=O(\sqrt{n\log n})`$. More precisely, for $`\delta=o(n)`$,

```math
 \log C^*=\frac{\delta^2}{4S}+O\!\left(1+\frac{\delta^3}{n^2}\right).
```

For positive excess a deterministic within-class allocation with $`k_i=2n_ip_i+\delta n_ip_i^2/S+O(1)`$ unread signs attains this estimate. A uniform unread subset of the whole path has its thresholds centered at $`2np_1`$, losing $`2n_2(p_2-p_1)`$ signs at leading order. Random allocation can improve the optimal finite cost strictly, even on two edges. All constants may depend on $`p_1,p_2,a`$.

## Feasible laws including the extreme counts

Use the coordinates consisting of the root spin and the successive spin differences. Their map to the spin word is bijective. Apply independent fair masks to the signs and a random permutation of the edges within each type before simulating a proposed algorithm. Undo these actions on the output differences and choose a fresh fair root. This simulates each requested sign with one observation. The target transforms equivariantly. Projecting to differences can only lower the moment by Cauchy–Schwarz, and averaging the transformed proposals can only lower the worst moment by convexity in $Q$. For the averaged sampler each signing has the same error law, uniform within each joint count layer.

On uniform hidden signs fix the sampler's coins and pad its transcript to exactly $n-k$ distinct queries by ignoring extra replies. Each transcript leaves $`K_i`$ unobserved signs in class $i$, with $`K_1+K_2=k`$. The observed-error counts $`H_i`$ are determined by the transcript and coins, and $`0\le H_i\le n_i-K_i`$. On the unread sites the output is now fixed and the hidden signs are independent fair bits. With $`b_d(s)=2^{-d}\binom ds`$ extended by zero outside $`0\le s\le d`$, the joint count law must therefore be

```math
 q(j_1,j_2)=\mathbb E\!\left[b_{K_1}(j_1-H_1)b_{K_2}(j_2-H_2)\right].
```

Conversely, draw any feasible tuple $`(K_1,K_2,H_1,H_2)`$, choose unread sites uniformly within each class, reverse $`H_i`$ uniformly chosen read signs in class $i$, and fill the unread differences with independent fair bits. This realizes the formula with uniform positions on each joint layer for every signing. If $`P_i(j)=\Pr(\mathop{\mathrm{Bin}}\nolimits(n_i,p_i)=j)`$, the exact minimax value is

```math
 C^*=\min_q\sum_{j_1=0}^{n_1}\sum_{j_2=0}^{n_2}
           \frac{P_1(j_1)^2 P_2(j_2)^2}{q(j_1,j_2)} .
```

A missing joint layer gives infinite cost. The minimum ranges over the compact convex hull of the finite list of tuple laws. Adaptive sign-dependent allocation offers no additional laws after symmetrization. The query cap is for producing the word. Evaluating its layer from an oracle-only signing can require reading all signs.

## Thresholds and the sharp critical exponent

Let $`J=j_1+j_2`$. Whatever the tuple, $J$ is its observed-error total plus a $`\mathop{\mathrm{Bin}}\nolimits(k,1/2)`$ variable independent of the tuple. The target event $`J\le m+\sqrt n`$ has probability at least $3/4$ since $`\mathop{\mathrm{Var}}\nolimits_P J\le n/4`$. The fair-binomial lower-tail bound and event Cauchy–Schwarz give, for $`k>0`$,

```math
 C^*\ge\frac9{16}\exp\!\left(\frac{(k-2m-2\sqrt n)_+^2}{2k}\right).
```

To bound the cost from above for all $k$, split $k$ into feasible integers $`k_i`$ with $`(k_i-2n_i p_i)_+\le\delta+2`$. For $`k\le 2m`$ one can distribute the unread signs up to the rounded class means. Above $2m$ distribute the excess within the available capacities. Use independent one-rate proposals on the two classes, then integrate the differences from a single fair root. The costs multiply. The one-rate global bound $`\exp(O(1+(k_i-2n_i p_i)_+^2/n_i))`$ proves both claimed thresholds. When the construction uses fewer reads than allocated, query extra signs and ignore them. [Full one-rate upper bound including endpoint layers](thermal-query-threshold-on-a-signed-equality-path.md#lower-and-upper-bounds-on-the-whole-cube)

For a sharper lower bound use the test $`e^{-sJ}`$, $`s\ge0`$. Cauchy–Schwarz gives $`C\ge(\mathbb E_P e^{-sJ})^2/\mathbb E_Q e^{-2sJ}`$. The nonnegative observed-error count and the independent unread total bound the denominator by $`((1+e^{-2s})/2)^k`$. Hence

```math
 \log C^*\ge 2\sum_i n_i\log(1-p_i+p_i e^{-s})
               -k\log\!\left(\frac{1+e^{-2s}}2\right).
```

For $`k=2m+\delta`$ the right side is $`\delta s-(S+\delta/2)s^2+O(ns^3)`$ near zero. Setting $`s=\delta/(2S)`$ gives $`\delta^2/(4S)-O(\delta^3/n^2)`$ when $`\delta=o(n)`$. For $`k\le2m`$ use $`C^*\ge1`$.

For the matching upper bound consider a class of $N$ edges, probability $p$, and $`K=2Np+\Delta`$ unread for $`\Delta\ge0`$, $`\Delta=o(N)`$. The one-rate construction chooses the observed-error count zero with probability $1/2$ and uniform on $`\{0,\ldots,N-K\}`$ otherwise. In a fixed central neighborhood of $x=p$ its moment summands are at most $`A N^{-1/2}\exp(-N f(x,c))`$, where $x=j/N$, $c=K/N$, and

```math
 f(x,c)=2D(x\Vert p)-cD(x/c\Vert1/2).
```

Here $D$ is binary relative entropy in natural logs. At $(p,2p)$ both first derivatives and the value vanish. Direct differentiation gives $`f_{xx}=2/(1-p)`$, $`f_{xc}=1/p`$, $`f_{cc}=-1/(2p)`$. The implicit function theorem gives a smooth local minimizer $x(c)$ with $x(2p)=p$. The minimized function has second derivative $`f_{cc}-f_{xc}^2/f_{xx}=-1/(2p^2)`$ there. Thus

```math
 f(x(c),c)=-\frac{(c-2p)^2}{4p^2}+O_p(|c-2p|^3).
```

Shrink the fixed central neighborhood so $`f_{xx}`$ has a positive lower bound. Summing the resulting Gaussian upper bound about $Nx(c)$ cancels $`N^{-1/2}`$. The three complementary ranges in the one-rate proof contribute only $`\mathop{\mathrm{poly}}\nolimits(N)e^{-b_pN}`$ uniformly for $c$ near $2p$. These ranges include zero errors, all errors and the transition to the reflected upper tail. Consequently the log class cost is at most $`\Delta^2/(4Np^2)+O_p(1+\Delta^3/N^2)`$. A bounded negative rounding error is covered by the one-rate bounded-cost construction.

For $`\delta>0`$ choose feasible integers of sum $k$ with $`k_i=2n_ip_i+\delta n_i p_i^2/S+O(1)`$. Both class sizes and both spare capacities are linear, so this is possible throughout $`\delta=o(n)`$. Summing gives $`\sum_i(k_i-2n_ip_i)^2/(4n_ip_i^2)=\delta^2/(4S)+O(1)`$. The cubic remainders sum to $`O(\delta^3/n^2+1)`$. For $`\delta=0`$ the global upper and lower bounds already give $`\log C^*=O(1)`$. Thus randomized allocations have the same leading exponent as the displayed deterministic split whenever $`\sqrt n\ll\delta\ll n`$.

## Uniform queries and finite randomization

Suppose the unread set is required to be a uniform $k$-subset, chosen independently of the signs. Let $`\alpha=n_1/n`$, so $`K_1`$ has the hypergeometric law of mean $`\alpha k`$. Use the exponential test on the cold count $`j_1`$ alone. For $`v=(1+e^{-2s})/2`$, its squared test expectation under $Q$ is at most $`\mathbb E v^{K_1}\le(1-\alpha+\alpha v)^k`$. Indeed the expectation is the average product of a $k$-subset from $`n_1`$ entries $v$ and $`n_2`$ entries one. Replacing two entries by their common average leaves linear terms fixed and increases their product in the elementary symmetric sum. Repeated averaging proves the bound. The log moment is consequently bounded below by $`2n_1\log(1-p_1+p_1e^{-s})-k\log(1-\alpha+\alpha v)`$. Its derivative at zero is $`\alpha(k-2np_1)`$ and its second derivative has magnitude $O(n)$ for $`0\le s\le1`$. Choosing a small fixed multiple of $`(k-2np_1)_+/n`$ gives $`\log C\ge c(k-2np_1)_+^2/n`$.

For sufficiency condition on $`|K_1-\alpha k|\le2\sqrt n`$, an event of mass at least $3/4$ by its variance bound. Each class on that event has positive excess at most $`(k-2np_1)_++2\sqrt n`$. Given the split, the masks within classes are uniform. Apply the two class constructions, augmenting a uniform unread set within its class if a construction ignores extra reads. The proposal dominates the conditional mixture times its event probability. Convexity then bounds its cost by $4/3$ times the maximum product cost on these splits. This proves bounded and polynomial thresholds about $`2np_1`$.

Finite randomization can strictly improve the best deterministic split. For two edges, one read and $`(p_1,p_2)=(1/5,1/3)`$, an unread edge of type $i$ contributes $`1+(1-2p_i)^2`$ and the read edge can sample its true bias. The optimum fixed split reads the cold edge and has cost $10/9$. Read the cold edge with probability $9/10$ and the warm edge otherwise, always using the true bias on the read edge. If $`P_i`$ now denotes the single-edge error law, summing $`(P_1(i)P_2(j))^2`$ over the proposal denominator $`9P_1(i)/20+P_2(j)/20`$ gives $`2166365/1973432<10/9`$.

The reproducible controls enumerate 1,344 adaptive transcripts and 1,344 word atoms, check the exact tilted bounds and the strict finite gain, and verify twelve local expansions at 55-digit precision. On 240 edges with 120 of each type and 128 unread, the product construction costs $3.0845767$ at the targeted split and $399.9764813$ at equal class counts. These two finite comparisons use the stated proposal and do not solve the finite convex optimization. [Exact and high-precision checks](../experiments/unequal_signed_path_queries.py)

    python3 -B experiments/unequal_signed_path_queries.py
