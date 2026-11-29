# Sampling at any temperature from ordered binary loss

For every fixed incidence girth there are connected proper linear satisfiable sources on which a sampler using **any nonincreasing weight function of the ordered binary loss** returns a word passing the original verifier with probability at most \(e^{-n/64}\), even after \(n/512\) informed source edits. This includes every nonnegative inverse temperature, uniform sampling, and uniform sampling below any nonempty score cutoff. A sampler may learn the entire signed formula, choose its order and weights, and change the deletion in up to \(s/4096\) rows. The obstruction holds even if it can sample its chosen law exactly.

One can also print a connected family deterministically in linear time after a fixed-girth precomputation. Its bound is \(e^{-n/16384}\), with up to \(s/2^{24}\) exceptional rows. A separate explicit repeated-scope example gives a smaller occurrence bound for the Gibbs case. On that same example a simple local choice of a finite score cutoff yields raw verifier passage with probability tending to one. [Exact optimizer obstruction and finite simple-scope examples](near-optimal-binary-projections-that-fail-the-source-verifier.md)

## Two sets separated simultaneously in score and cardinality

Use the \(s=Ln\) permutation-layer host at \(L=2^{25}\) and the independent odd signs with probabilities \(5/18,5/18,5/18,1/6\) from the preceding proof. Write \(p\) for the fraction of ones in a specified word \(x\). Before conditioning on girth, its expected original loss is \(s f(p)\), with
\[
 f(p)=\tfrac16p^3+\tfrac56p(1-p)^2,\qquad
 f(p)-\tfrac{27}{250}=(p-\tfrac15)[(p-\tfrac{11}{15})^2+\tfrac1{450}].
\]
Indeed the two random permutation ports of a fixed head are independent uniform names, and averaging the heads gives the third factor. This computation even allows coincidences in the unrestricted lift.

Expose the two permutations in each layer one image at a time and then expose the row signs. Two choices of one successive image are coupled by transposing them in the completion. This changes at most two row losses, including when later signs are coupled identically. A sign changes at most one loss. The Doob martingale thus has conditional ranges at most two in \(2s\) exposures and one in \(s\) exposures. The bounded-range exponential moment inequality gives
\[
 \Pr[V(x)<s f(p)-s/256]\le \exp[-2s/(9\cdot256^2)] .
\]
This probability times \(2^n\) tends to zero. Consequently every word with \(p\ge1/5\) has \(V(x)\ge(27/250-1/256)s>13s/128\) simultaneously. Another \(n/512\) bit edits can repair at most \(3s/512\) rows, leaving such a word above the strict \(3s/32\) threshold.

Fix the unsigned host and let \(D\) be the common all-ones score. For each order and word, \(h\) counts retained pairs touching a zero. The independent signed contributions to \(B_\pi(x)-D\) have mean \(h/9\) in total and range at most two each. Hence
\[
 \Pr[\,|B_\pi(x)-D-h/9|>s/512\,]\le2\exp[-s/(2\cdot512^2)]=2e^{-64n}.
\]
The bound of \([2(1+6L)]^n<2^{29n}\) on the relevant order/word pairs makes this simultaneous. As in the preceding proof, connectivity and the requested girth have positive limiting joint probability, so one can impose all these properties along with the earlier near-optimizer bounds.

Put \(A=\{x:p<1/5\}\) and let \(H\) consist of words with at most \(7n/32\) zeros. A retained pair disjoint from the zeros of a word in \(A\) uses two one-incidences. There are fewer than \(3s/5\) one-incidences, so \(h>7s/10\). On \(H\) at most \(21s/32\) pairs can touch a zero, by the degree bound. Every \(x\in A\) therefore costs more than every \(y\in H\), even when evaluated under different global orders. The score difference exceeds
\[
    \left[\frac{7/10-21/32}{9}-\frac{2}{512}\right]s
       =\frac{11s}{11520}.
\]
The same strict comparison survives an additional \(s/4096\) row exceptions for each word since the loss difference changes by at most \(2s/4096\).

For a common nonincreasing nonnegative profile \(\phi\), normalize weights \(\phi(B(x))\) with positive total mass. Each member of \(H\) receives at least as much weight as each member of \(A\). Thus \(Q(A)\le |A|/|H|\), including profiles having zero weights. For binary entropy \(H_2^\mathrm{nat}(u)=-u\log u-(1-u)\log(1-u)\) in nats, the log ratio divided by \(n\) tends to \(H_2^\mathrm{nat}(1/5)-H_2^\mathrm{nat}(7/32)<-3/160\). The derivative on that interval is at least \(\log(25/7)>1\). This proves the claimed \(e^{-n/64}\) bound for sufficiently large \(n\). Here a word-dependent selection or convex average of global order scores also obeys the pointwise comparison.

For \(T\) calls whose conditional laws each meet this bound, an informed selector can raise the probability of producing a pass by at most a factor of \(T\). The same union bound needs only the individual candidate bounds when the calls are dependent. The two physical targets on these YES instances have passage probability above \(1-2^{-18s}\). For either target \(P\), the full reverse second moment \(\sum_z P(z)^2/Q(z)\) is thus at least \((1-2^{-18s})^2e^{n/64}/T\), allowing arbitrary conditional sampling of all private variables. The signed parity equations still yield a perfect source word in polynomial time. [Physical target readout](sat-loss-at-five-row-private-junctions.md#what-an-estimator-or-sampler-must-retain)

## Deterministic growth with conditional block estimates

Choose a fixed block satisfying the preceding conditions, large enough for its entropy ratio, \(n_0\ge 2^{16}\), and \(s_0\ge2^{28}\). Exhaustive search over finite data terminates for fixed girth. Stitch \(m\) copies by the single-port cyclic exchange from the earlier proof. Let \(s=ms_0\) and \(n=mn_0\). Fix a global order and a fixed set of at most \(a\le s/2^{24}\) deletion exceptions, all chosen from the full input. Condition on the variables outside one block. Up to an additive constant the global binary loss as a function of the remaining word differs from that block's unstitched score by at most \(2+a_j\), where \(a_j\) counts exceptions whose rows meet the block. Only the two incident port exchanges can vary, and \(\sum_j a_j\le2a\). Constant contributions from rows wholly outside can be absorbed in the offset.

Call a block light if \(a_j\le s_0/4096\). On a light block the difference between an \(A\)-score and an \(H\)-score still exceeds \((11/11520)s_0-4-2s_0/4096>0\) for every exterior. Thus the conditional probability of \(A\) on this block is at most \(e^{-n_0/64}\), even though the global law may have the form \(\phi(\text{total score})\) with an arbitrary cutoff. The estimate survives coarser conditioning by averaging. Fewer than \(m/128\) blocks can be heavy.

If at most \(m/64\) blocks are in \(A\), after stitching and \(n/512\) further bit edits the original loss exceeds
\[
       (63/64)(13/128)s-m-3s/512>3s/32 .
\]
Passage therefore requires at least \(m/128\) light blocks in \(A\). For a specified set of such blocks the conditional bounds multiply by iterated expectation. Summing over their locations yields at most \(2^m e^{-n/8192}\le e^{-n/16384}\). The full-moment and polynomial-menu conclusions follow with this exponent. The conditional block comparison uses an input-chosen global order and exceptions fixed for that scoring law.

## A finite Gibbs certificate and a local cutoff that does pass

Use the seven Fano triples with offsets \((0,1,3)\), and the 126 signed clauses formed by five copies of each one-negative type and three copies of the all-negative type on each triple. For any order the binary score is \(21+2j\), where \(j\) counts retained pairs touching a zero. Enumerating the 5,040 rankings gives 357 distinct retained-pair multisets. For a given multiset let \(c_j\) be the number of words with that \(j\), and \(v_j\) their total original loss. At every \(\beta\ge0\) the mean original loss of the exact Gibbs sampler is **greater than 13**. Its two minimum-score words themselves have losses 12 and 21.

Here is a finite certificate for the continuous temperature interval. Put \(u=e^{-2\beta}\). The desired inequality is \(\sum_{j=0}^7(v_j-13c_j)u^j>0\) on \([0,1]\). For power coefficients \(a_j\), compute degree-seven Bernstein coefficients \(b_i=\sum_{j\le i}a_j\binom ij/\binom7j\). Positive coefficients imply positivity by the Bernstein basis. If needed subdivide at the midpoint by successive pairwise averaging. All 357 polynomials have positive coefficients after at most three subdivisions along any branch, with a total of 756 terminal intervals. Every arithmetic operation in the checker is rational.

A single finite score cutoff behaves differently on this block. Every decreasing profile is a nonnegative combination of sublevel indicators, by successive differences of its values. Testing all 2,835 nonempty distinct score prefixes gives minimum possible mean \(45/4\) and maximum possible strict pass probability \(9/16\), with each extremum taken over orders and profiles. At order \((1,2,4,3,5,6,7)\) the eight words of binary score at most 23 have total raw loss 90.

To obtain an explicit growing connected source, repeat the block's signed clauses \(k=1024\) times, then stitch \(m\) such blocks by transferring a single port in one signed row per block. The source has \(7m\) sites, \(126km\) clauses, and degree \(54k\). Its repeated scopes give incidence four-cycles. The zero source remains perfect. Fix any global ranking and Gibbs inverse temperature \(\beta\). Given all other bits, the local energy equals its unstitched value \(kB_\pi\) plus a constant and an error of magnitude at most two. For \(\beta\le1/128\) the conditional expected unscaled Fano loss is at least \(13e^{-4\beta}\ge13(1-1/32)>191/16\). For \(\beta\ge1/128\), compare all 126 nonminimizers to the two minimizers. Their conditional mass is at most \(63e^{-\beta(2k-4)}<1/1024\). Thus this case has mean at least \(12(1-1/1024)>191/16\) as well.

The local losses lie in \([0,35]\). Applying the bounded-range exponential moment inequality conditional on the exterior, then iterating, gives \(\Pr[\sum V_j\le(190/16)m]\le e^{-m/156800}\). On the stitched formula, repairing \(m/1024\) site bits can remove at most \(54km/1024\) losses. Original passage after these edits requires \(\sum V_j<(189/16+1/k+54/1024)m<(190/16)m\). This proves an all-temperature Gibbs full-moment bound of \((1-2^{-18s})^2 e^{m/156800}/T\) on an explicit bounded-degree repeated-scope family.

On the same input with the displayed block presentation, draw independently and uniformly from the eight-word sublevel set in each block. Their unstitched mean is \(45/4\) and stitching adds at most \(m\) losses. Hoeffding's inequality and \(45/4+1/2+1/k<189/16\) give actual verifier passage with probability at least \(1-e^{-m/2450}\). This is a source-witness generator on that family. Full relative-moment control would require additional information about the private and source laws.

The checks include 11,976 permutation/sign expectations, six exact finite entropy comparisons, every score sublevel of the finite Fano block, and all 128 source assignments in both native printers. The stitched control prints the actual 258,048 signed clauses on two blocks. [High-girth constants and literal simple-scope tests](../experiments/check_near_optimal_binary_words_on_signed_sources.py) · [Exact temperature certificates, sublevel extrema and stitched source](../experiments/check_ordered_binary_temperature_profiles.py)

    python3 -B experiments/check_near_optimal_binary_words_on_signed_sources.py
    python3 -B experiments/check_ordered_binary_temperature_profiles.py
