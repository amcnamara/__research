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

## Two sweeps at the field where zero first fails

In the homogeneous family the all-zero core fails the strict verifier exactly when \(c\ge3d/10\), since \(F(0)=cn\) and \(3s/32=3(d/2+c)n/8\). At every \(d\ge8192,\ c\ge3d/10\), a fair start has \(F<s/16\) at exactly \(2n\) core updates, and also at exactly \(2N\) uniform source-junction updates, with probability \(1-e^{-\Omega(n)}\). The exponent is uniform in \(d,c\) and in the simple regular graph. A fixed-time return already enters the lower-loss region missed by the first-pass rule.

The same estimate permits the following signed changes. Choose a preferred bit at each core vertex and gauge it to one. An ordinary edge ordinarily enforces equality in this gauge and a unit prefers the gauged one. Reverse some edge relations or unit literals, or append any proper signed ternary clauses on core vertices. At every site, bound the sum of incident reversed edges, reversed units and appended clause occurrences by \(d/128\). Write \(s_0=2(d+2c)n,\ s=s_0+\#\{\text{appended clauses}\}\). The source still has \(N=n+s_0/2\) junctions. In particular a growing satisfiable subfamily allows arbitrary globally consistent gauges and appended clauses with at least one preferred true literal. Other allowed changes can give imperfect sources.

To verify the conditional comparison, reversing an edge changes the log odds of a core refresh by at most \(2J<512\) bits. Reversing a unit costs at most \(2H<518\). Each appended row contributes a ratio of adjacent \(H_i\), of magnitude less than 257 bits, since \(\max_i H_i<2^{257}\min_i H_i\) for both native tables. Thus the entire change costs at most \(518d/128\) bits. Whenever at least \(3d/8\) neighbors currently have their preferred bit, the conditional log odds of the preferred value exceed
\[
             256c-256d/4-518d/128>8d .
\]
All of these odds are for the original path sums, including any appended clauses. The source pad updates remain fair and independent.

**The fair neighborhoods.** Call a vertex exceptional when initially fewer than \(7d/16\) of its neighbors have their preferred bit. The probability at each site is at most \(p_0=e^{-d/128}\) by Hoeffding. Set \(p=2^{-64}\). With probability at least \(1-e^{-pn/512}\) there are at most \(pn\) exceptional vertices. For completeness, the independent initial bits each occur in \(d\) of the neighborhood indicators \(I_v\). Successive integrations with Hölder exponent \(d\) for each incident factor give
\[
   \mathbb E\prod_v f_v\ \le\ \prod_v(\mathbb E f_v^d)^{1/d}
\]
for nonnegative neighborhood functions. A missing factor in an integration can be set to one. Apply this with \(f_v=\exp(\theta I_v)\) and optimize. The upper tail at \(pn\) is at most \(\exp[-(n/d)D_{\mathrm{KL}}(p\Vert p_0)]\). In nats the divergence is at least \(p(d/128-64\log 2-1)\ge pd/512\) for \(d\ge8192\).

**Counting zero refreshes.** Condition on a fair initial core with at most \(pn\) exceptions. Let \(S_j\) count all updates that write a gauged zero among the first \(j\) core selections, including writes of the existing zero. At most \(S_j\) originally preferred sites have since lost that value. At most \(16 S_j\) neighborhoods have lost at least \(d/16\) of those original ones, by summing incident edges. Every other nonexceptional neighborhood still contains at least \(3d/8\) ones. A uniform next site therefore has
\[
       \mathbb E[\Delta S_j\mid\mathcal F_j]\le 2p+16S_j/n,
\]
where \(2^{-8d}<p\). Put \(L_+=\lceil9n/4\rceil,\ L_-=\lfloor7n/4\rfloor\). With \(\xi_{j+1}=\Delta S_j-\mathbb E[\Delta S_j\mid\mathcal F_j]\) and \(w=1+16/n\), iteration gives
\[
 S_{L_+}\le (pn/8)(w^{L_+}-1)+\sum_{i=1}^{L_+}w^{L_+-i}\xi_i .
\]
For large \(n\), \(w^{L_+}<e^{37}<2^{54}\), so the deterministic term is below \(n/8192\). The remaining bounded martingale differences give \(\Pr(S_{L_+}>n/64)\le e^{-\Omega(n)}\) by Azuma, with absolute constants.

Let \(U_j\) count originally zero sites never updated through \(j\). Its mean at \(L_-\) is \((n/2)(1-1/n)^{L_-}<0.09n\) for large \(n\). Changing an initial bit changes \(U\) by at most one and replacing one selected address changes it by at most two. Bounded differences gives \(U_{L_-}\le n/10\) except with probability \(e^{-\Omega(n)}\). Throughout \([L_-,L_+]\) there are at most \(U_{L_-}+S_{L_+}<n/8\) zero sites, with the same probability guarantee. The ordinary source contributes at most \((d+c)z\) losses. All changes together add at most \(dn/128\) further losses, since each reversed constraint or appended row costs at most one at the source and is charged at an incident site. Consequently
\[
       F<(d+c)n/8+dn/128<(d+2c)n/8=s_0/16\le s/16 .
\]
Exactly \(2n\) core updates lie in the interval. In \(2N\) full source updates, the binomial core count lies in it except with probability \(e^{-\Omega(n)}\), and its subsequence has the independent uniform core schedule.

For the unperturbed expanders the zero-start obstruction persists throughout \(3d/10\le c\le d/2\). Take \(16\mid n\) and \(\lambda_2\le d/4\). For \(h\le n/16\) ones the cut has size at least \(45dh/64\), so \(F\ge cn\ge3s/32\), including equality at zero. On \(h=n/16\) the weight relative to zero is at most \(2^{-47dh}\), since \(252\cdot45/64-259/2>47\). The same stationary comparison bounds passage by \((T+1)2^{n-47dn/16}\) through \(T\) updates.

## The full law after two sweeps

Even selecting the most favorable visited word through \(2n\) core or \(2N\) source updates, followed by \(n/128\) informed core edits and arbitrary completion, has exponential full printed moment on the high-degree family above. This also holds on the unperturbed degree-32 family. Call \(A=\{z<n/32\}\). On the high-degree signed family, change the \(z\) coordinates of a proposed word one by one starting at all preferred bits. Each change in the log weight *relative to the unperturbed law* is at most \(518d/128\). Hence
\[
       W_{\rm signed}(x)/W_{\rm signed}(\mathbf1)
       \le a^D b^{cz}2^{518dz/128}\le2^{-72dz} .
\]
Here \(D\) uses the unperturbed graph in the preferred gauge. Summation over at most \(2^n\) words gives \(\pi(A)\ge1-2^{-n}\). In the unperturbed case with any \(c\ge1\), just \(b^{cz}\) gives \(\pi(A)\ge1-2^{-7n}\).

For large \(n\), \(\mathbb E U_{L_+}\ge n/20\). With the same bounded-differences constants, \(n+4L_+\le11n\) and \(1/20-5/128=7/640\) give
\[
       \Pr(U_{L_+}<5n/128)\le e^{-n/50000}.
\]
For the full source clock the probability of exceeding \(L_+\) core updates is also at most \(e^{-n/50000}\) for all sufficiently large \(n\). Every earlier visited core has at least the surviving zeros. Even after \(n/128\) chosen edits it retains at least \(n/32\). For any selection among \(R\) such fair runs, the reverse second moment of the full native proposal is therefore at least
\[
              (1-2^{-n})^2 e^{n/50000}/(2R).
\]
The deterministic two-sweep passage, the first-pass obstruction and this finite-horizon sampling bound concern distinct return rules. The moment of much later fair heat-bath draws on a fixed-degree graph remains open.

The signed checker compares 2,048 local odds with the literal source rows, tests 45 exact exponential moments for overlapping neighborhoods and scores three versions of \(K_{8320,8320}\). Its uniform multiplicity \(c=2496=3d/10\) puts the coherent zero exactly at the strict cutoff on 443,023,360 source rows. The compact edge count uses the two shore counts and the actual identities on the reversed matchings. After 33,280 specified core updates with an independent fair-bit seed, the residual 1,100 zero sites give losses 11,293,568 on the pure source, 11,293,595 with 5,546 extra signed rows, and 11,509,387 after also reversing 16 perfect matchings and eight units per vertex. The first 32 random digits certify every actual update on this finite record. [Signed and high-degree controls](../experiments/check_high_degree_equality_junctions.py)
