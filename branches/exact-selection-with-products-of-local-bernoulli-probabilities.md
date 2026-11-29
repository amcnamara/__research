# Exact selection with products of local Bernoulli probabilities

Suppose there are \(q\) alternatives and \(L\) factors. For every pair \(a,i\) one can make fresh independent tosses of a coin of unknown probability \(p_{ai}\). Assume \(c\le p_{ai}\le1\) for a common constant \(c>0\). There is an exact sampler for the law proportional to \(W_a=\prod_i p_{ai}\) with expected polynomial bit and toss complexity in \(q,L\). The algorithm needs no value of \(c\). The estimate below is uniform for fixed \(c\). One may first use a separate deterministic support test to remove alternatives with zero weight. The cost need not contain the reciprocal of the product of \(L\) positive factors.

The two-coin race chooses a fair side, tosses that side's coin, and repeats on failure. Its winner has odds \(p/q\) and its expected number of input tosses is \(2/(p+q)\). Bernoulli races for exact resampling with implicit weights and perfect sampling from pairwise comparisons both precede this application. Fotakis, Kalavasis and Tzamos treat a general distribution of offered pairs. Here any pair can be requested. The additional operation we need is an efficient exact contest between two products. [Schmon, Doucet and Deligiannidis, AISTATS 2019](https://proceedings.mlr.press/v89/schmon19a.html) · [Fotakis, Kalavasis and Tzamos, NeurIPS 2022](https://papers.nips.cc/paper_files/paper/2022/file/a4628e9fbd3002a554923642f74d5d6b-Paper-Conference.pdf)

## A periodic interval contest

For two alternatives write \(r_i=p_i/q_i\), \(P=\prod_i p_i,\ Q=\prod_i q_i\). Fix any permutation of the factors and repeat it periodically in both directions. Starting at 0, walk on the integers to either \(-L\) or \(L\). At site \(j\) move right on a win from the two-coin race for \(p_i,q_i\), where \(i\) is the entry at \(j\bmod L\). Put \(h(j)=\Pr_j(\text{exit at }L)\). If \(D_j=h(j)-h(j-1)\), the harmonic equation gives \(D_{j+1}=D_j/r_i\). Thus \(D_{j+L}=(Q/P)D_j\) across the two length-\(L\) intervals. Sum their increments, using \(h(-L)=0,h(L)=1\), to obtain \(h(0)=P/(P+Q)\). The empty product comparison is a fair bit. Every order gives exactly this law.

## Choosing the order and pricing every pilot outcome

For \(L>6\), take \(m=L^4\) fresh pilot tosses of every coin involved. Use smoothed estimates \((1+\#\text{heads})/(m+2)\). Let \(\hat a_i=\log(\hat p_i/\hat q_i)\) and let \(\hat\mu\) be their average. Choose the next deviation \(\hat a_i-\hat\mu\) of opposite sign to the current centered sum, appending zero deviations anywhere. The sum of all deviations is zero, so the required sign is available until the sum returns to zero. Every centered prefix stays within the largest absolute deviation. The implementation compares rational products raised to integer powers to perform all these comparisons exactly. Each integer has polynomially many bits. For \(L\le6\) every order costs at most a constant depending on \(c\).

Except on probability \(O(L)\exp(-\Omega(c^2 L^2))\), all pilot estimates differ from the true probabilities by at most \(c/(16L)\), by Hoeffding and the smoothing error. Here and below finitely many small lengths may enter the constant. On this event each log ratio differs from its estimate by at most \(1/(4L)\). Put \(\mu=\log(P/Q)/L\). Every true prefix deviates from its length times \(\mu\) by at most \(H=2\log(2/c)+1\). Extend the prefix deviation periodically. On every contiguous interval the difference between its total log odds and its length times \(\mu\) is at most \(2H\).

For \(\mu\ge0\), reflect the walk at \(-L\) by holding every attempted left step there, and stop at \(L\). This bounds the original stopping time under the same walk up to its first exit. With right probability \(u_j\) and left probability \(d_j\), the expected time \(t_j\) from \(j\) to \(j+1\) satisfies

\[
t_{-L}=1/u_{-L},\qquad t_j=1/u_j+(d_j/u_j)t_{j-1}.
\]

Each contiguous product of \(d_j/u_j\) in this recurrence is at most \(e^{2H}\) on the good event, and \(1/u_j\le2/c\). Summing \(t_j\) from 0 to \(L-1\) gives \(O_c(L^2)\) expected moves. For negative drift reverse the interval and the favored direction. For every pilot outcome the reflected recurrence gives the crude upper bound \(O(L^2 c^{-2L-1})\) (each ratio is at most \(1/c\)). Multiplying by the bad-event probability leaves \(O_c(L^2)\) unconditional expected moves. A move takes at most \(1/c\) expected input tosses. Including the pilots, one comparison uses \(O_c(1+L^5)\) expected tosses. Its finite expected running time and its exact outcome law both hold at equality \(P=Q\).

The ordering matters. Put \(L=2k\) and take \(k\) right/left odds \(1/3\) followed by \(k\) odds \(3\). To exit, the walk must hit \(k\) or \(-k\). On each departure from zero, reaching that intermediate boundary before returning has probability at most \(C3^{-k}\), by the ordinary biased-interval difference recurrence (on either side the interior drifts toward zero). The expected grouped time grows at least proportionally to \(3^k\). Alternating the same odds has bounded prefix deviations and quadratic mean time. The exact exit probability is \(1/2\) for both orders.

## From pair contests to a full draw

Choose a uniform unordered pair and use the product contest to pick its winner. The corresponding random map sends both pair entries to their winner and fixes the other entries. The induced chain preserves \(\pi_a=W_a/\sum W\) by pairwise detailed balance. Draw these independent maps into the past and compose each new map on the input side of the accumulated map. When the composition is constant, emit its unique image. This gives the stationary law exactly. For a fixed horizon a chain started from an independent stationary state stays stationary, and the probability that its image disagrees with the stopped output is bounded by the probability that coalescence has not yet occurred.

In forward order the image size drops from \(s\) to \(s-1\) exactly when both offered entries are already in the image. An update with just one present entry can exchange that entry for an unoccupied one. Thus the expected number of updates until one image is

\[
\sum_{s=2}^q {\binom q2\over\binom s2}=(q-1)^2 .
\]

Reversing an iid finite sequence preserves its law, so the backward stopping time has the same tail probabilities. Precomputing independent pilot orders for all pairs, or caching them lazily at first use, preserves the law: conditional on all pilot outcomes, every pair race still has its specified distribution. Each next pair is uniform independently of the prior maps used to check coalescence. Consequently the expected total toll is polynomial even when a rare pilot choice makes one pair slow. A one-row menu returns that row immediately.

The checker solves 3,905 rational Dirichlet systems by tridiagonal elimination, verifies every prefix bound, and checks all 543 backward-map harmonic equations on four menus. At \(k=64\) the alternating mean is exactly \(65536/3\), while the grouped mean exceeds \(10^{31}\). It also exercises pilot tosses, a singleton with empty products, and 8,000 actual three-way draws. The intended application has positive factors given by individual closed-component tree trials on repeated-register quaternary additions. [Algorithm](../experiments/exact_selection_from_products_of_local_coins.py) · [Independent exact controls](../experiments/check_exact_selection_from_products_of_local_coins.py)
