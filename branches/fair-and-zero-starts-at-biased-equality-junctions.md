# Fair and zero starts at biased equality junctions

On the same connected satisfiable five-row junction inputs, random single-site heat bath reaches source loss below \(3s/32\) in linear time from independent fair source bits with probability \(1-e^{-\Omega(n)}\). From the coherent zero core its probability of passing by step \(T\) is at most \((T+1)2^{-35n}\). Here \(s\) is the number of proper source clauses and \(n\) counts the core spins. Reporting the first passing word from fair initialization also has exponential reverse second moment for the full printed Gibbs law. Both the bare and the NAE-decorated paths use the original activity \(t=2^{-256}\). [Five-row encoding and literal contraction](sat-loss-at-five-row-private-junctions.md)

## The exact one-site law

Let \(G\) be a simple \(d\)-regular graph on \(n\) vertices. For each edge \(xy\), print both implications between its endpoints. Expand each implication with its own complementary pad, as \((\neg x,y,p),(\neg x,y,\neg p)\) for the forward direction. At each vertex print \(c\) positive units, each expanded into the four rows \((x,\pm a,\pm b)\) with its own two pads. Thus \(s=4(|E|+cn)=2(d+2c)n\) and there are \(N=n+s/2\) source junctions. All clauses have three distinct sites. All ones satisfy the source. If \(z\) vertices have bit zero and \(D\) graph edges disagree, the source loss is exactly \(F=D+cz\) for every pad assignment. The attached private paths give \(19s\) or \(25s\) printed rows, connected through their common anchor. A verified source word can be lifted to a printed word of the same loss by the clause-wise minimum construction.

Let \(H_i\) be the summed path weight for \(i\) true literals. In the two rows of a padded implication whose endpoint literals have \(i\) truths, the factors multiply to \(H_i H_{i+1}\) in either order. At a unit the four factors give \(H_x H_{x+1}^2 H_{x+2}\). Divide by the all-one value. The exact marginal of the core is proportional to
\[
 W(x)=a^D b^{cz},\qquad
 a=\frac{H_0H_3}{H_1H_2},\qquad b=\frac{H_0H_1}{H_2H_3}.
\]
Every source pad is an independent fair bit, even conditional on the whole core and the other pads. The exact conditional odds of setting a core vertex to one, given \(r\) neighboring ones, are \(a^{d-2r}b^{-c}\). Closing pads and the common orientation contribute constants in the path sum.

For both path choices,
\[
 t<a<16t,\qquad t/8<b<t,\qquad a/b>32.                 \tag{1}
\]
These are rational inequalities at the specified \(t\). To reproduce them insert \(H_i=\sum_{v\in\{0,1\}^3}t^{[|v|\text{ even}]}\prod_j d_{x_j}(v_j)\) for any \(x\) of weight \(i\), where \(d_1(v)=2(1+t^v)\) and \(d_0(v)=t^v(2+(1+t)t^v)\). In the decorated variant multiply by \(1+t\) at \(v=0\) and 2 at \(v=1\), for each factor. In particular \(a/b=(H_3/H_1)^2\). Write \(J=-\log_2 a, H=-\log_2 b\). Then \(252<J<256<H<259\), and \(H-J>5\). [Exact coefficients and update](../experiments/heat_bath_at_biased_equality_junctions.py)

## Passage from fair in linear time

For every fixed simple regular graph degree \(d\ge2\) and every integer \(c\ge d/2\), the first pass occurs by \(704n\) uniform random core updates with probability \(1-e^{-\Omega_d(n)}\). The argument applies also when \(c\) depends on \(n\). Expanding the pads into actual source variables costs only their clock frequency. The first \(1408N\) independent uniform source updates contain \(704n\) core updates except with probability \(e^{-\Omega(n)}\), by a binomial lower-tail bound. Their subsequence is the uniform core scan. Every intervening pad update leaves the core and its score fixed.

First, compare the core chain with the same ferromagnetic heat bath with the field removed. Use the same fair start, chosen sites and uniform marks. The probability of setting a spin to one increases with neighbor count and field, so the positive-field chain dominates the zero-field chain coordinatewise. Spin reversal preserves the law of the latter. Hence \(\mathbb E z_j\le n/2\) at each step \(j\).

For each fixed \(L\), uniformly through \(Ln\) steps, \(z_j\le(1/2+1/2048)n\) except with probability \(e^{-\Omega_{d,L}(n)}\). To see the concentration bound, couple two copies that differ at \(k\) sites using the same next update. A fresh discrepancy requires selecting a neighbor of a discrepancy, an event of probability at most \(dk/n\). Thus expected Hamming distance at step \(j\le Ln\) grows by a factor at most \(e^{dL}\). Expose the \(n\) independent initial bits followed by \(j\) independent site/mark pairs in the Doob martingale of the final zero count. Changing an initial input creates one discrepancy. Changing one update creates at most two at its end. Synchronous coupling bounds the conditional-expectation ranges by \(e^{dL}\) and \(2e^{dL}\). Azuma at deviation \(n/2048\) and a union bound over \(j\) give the assertion. These constants are asymptotic in \(n\) for a fixed degree.

Use the energy in bits \(E=JD+Hcz\) and put \(M=d+c\). At a zero vertex the gain on changing it to one is \(g_v=J(2r_v-d)+Hc\). Summing over all zero vertices counts each disagreement once in \(\sum r_v\), giving
\[
 \sum_{v:x_v=0} g_v=2JF-[Jd+(2J-H)c]z.
\]
The bracket is positive and at most \(JM\) by the coefficient bounds. On a failing word \(F\ge 3s/32\) in the zero-count band, the signed gain per vertex is therefore at least
\[
 J(c/4-d/8)+(H-J)c/2-JM/2048
 > (5/2)c-M/8\ \ge\ 17M/24 .
\]
For a proposed flip of signed gain \(g\), heat bath realizes expected gain \(g/(1+2^{-g})\ge \max(g,0)-1\), since \(u/(1+2^u)\le1\) for \(u\ge0\). Apply this to every chosen vertex including the ones. The positive parts dominate the displayed sum. Since \(M\ge3\), the conditional mean energy decrease exceeds \(3M/8\) per update.

Stop on a pass or a violation of the zero-count band. The initial energy is below \(259Mn\). Each centered stopped energy increment has magnitude at most \(518M\). If the stop has not occurred by \(704n\), nonnegative final energy requires an upward martingale deviation of at least \((704\cdot3/8-259)Mn=5Mn\). Azuma bounds this by \(e^{-\Omega(n)}\). The probability of exiting via the zero-count band obeys the preceding fixed-horizon estimate.

## The same input from zero

Choose \(d=32,c=16\) and \(n\) a multiple of 16, with the second largest adjacency eigenvalue at most 12. Such connected simple graphs exist at arbitrarily large sizes by the fixed-degree eigenvalue theorem, since \(2\sqrt{31}<12\). The bound uses the upper end of the nonconstant spectrum, so it also applies to bipartite graphs. It can be checked on the input by testing \(12I-A+(20/n)\boldsymbol1\boldsymbol1^\top\succeq0\). [Friedman's second-eigenvalue theorem](https://arxiv.org/abs/cs/0405020)

Until the core has \(h=n/16\) ones its loss is at least \(16(n-h)=15n>12n=3s/32\). For a word on that shell the centered set indicator gives \(D\ge(32-12)(1-h/n)h=75h/4\). Thus
\[
 \log_2[W(x)/W(0)]\le -252D+259\cdot16 h\le-581h.
\]
Stationarity bounds the probability to be at \(x\) at any given core-update time from zero by \(W(x)/W(0)\), since the stationary mixture of starts contains the zero term. There are at most \(2^n\) shell words. A single spin must traverse the shell before a pass. Through \(T\) steps the hitting probability is at most \((T+1)2^{-35n}\), also for the scan with source pads and arbitrary initial pad settings. The all-one word and every source minimum remain elementary on this family.

## What the reported word can sample

For the full printed target the probability of \(F\ge s/16\) is at most \(2^n 2^{-252s/16}<2^{-15s}\). Indeed \(W(x)\le2^{-252F}\), the all-one weight equals one, and \(d\ge2,c\ge d/2\) gives \(n\le s/8\). A procedure that retains any visited core from \(R\) zero starts through \(T\) single-site heat-bath steps and completes it arbitrarily therefore has reverse second moment at least \((1-2^{-15s})^2 2^{35n}/[R(T+1)]\) on the specified expanders. Here the full target is the Gibbs law on the named bits of the printed five-row encoding.

From a fair core the mean source loss is \(s/8\). Changing one initial core bit changes loss by at most \(M\), so bounded differences gives \(\Pr(F_0<s/16)\le\exp[-2(s/16)^2/(nM^2)]\le e^{-n/32}\). If \(n\ge16\), then \(s/32\ge M\). A path from a failing word to its first pass lands at loss at least \(3s/32-M\ge s/16\). Thus among all words up to and including the first pass, encountering \(F<s/16\) requires starting there. This holds for arbitrary choices of one-site updates. Any procedure retaining such a word from at most \(R\) fair runs, with arbitrary pad and microscopic completion, satisfies
\[
            C_{\rm printed}\ge (1-2^{-15s})^2 e^{n/32}/R .
\]
The inequality follows by Cauchy–Schwarz on the event \(F<s/16\). It also applies to a finite deadline that returns a visited word when passage fails. Sampling after continued motion inside the passing region is a separate question. Passage on general signed sources and the conditional complexity objective remain open.

## Finite controls

The checker expands both directions and every unit into the named signed rows. It scores all pad assignments of a three-core triangle, tests full source bit odds, and compares all finite-horizon first-passage probabilities on \(K_{2,2}\) with a recursion on the two shore counts. The \(K_{32,32}\) control has 64 core vertices, 8,192 proper source clauses and 155,648 bare or 204,800 decorated printed rows. Its second largest adjacency eigenvalue is zero. The two-count recurrence gives fair passage probability \(0.999993347222\) to twelve decimal places by 256 core updates for each decoration. The dyadic interval width is below \(2\cdot10^{-26}\). The checker compares 33,792 source words, 608 core odds, 3,712 free-pad odds, 224 word-by-word hitting intervals and 748 drift tests. It rescores 16 sampled first hits on the 8,192 source clauses. [Reproducible checks](../experiments/check_heat_bath_at_biased_equality_junctions.py)
