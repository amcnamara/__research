# The same-trajectory wait for a polarized, passing folded SAT word

November 29, 2026. On a typical successful genuine regular YES layout let \(k\) be the actual number of designated four-site marks missed by a coherent honest exterior. Start the original truthful affine heat bath from fair bits and keep the same signed input for every update. The expected time to a word that **both** lies in the required polarized region and passes the true verifier in both orientations is at most
\[
                              67(1-a)^{-k}+o(1).
\]
This bounds the expected first entrance into the region as well. Moreover, already at the first sweep the probability of a passing first entrance is at least \(0.014(1-a/2)^k\), with an exact nonnegative correction from the linear dependencies among the \(k\) errors. The algorithm receives no honest exterior and never censors an opportunity. For every original YES layout in this typical family, \(\beta k/N<4.31\cdot10^{-15}\), where \(\beta=-\log(1-a)\). Thus by time \(\exp(4.32\cdot10^{-15}N)\) it has visited a polarized passing word with exponentially high probability. On certified NO layouts even an entrance through \(\exp(10^{-8}N)\) is exponentially unlikely. At \(k=O(\log P)\) the upper bound is polynomial. The original fixed positive noise permits extensive \(k\). These estimates leave the general polynomial hitting probability and the verdict at arbitrary first entrances open. [Native cutoff on the true complete lift](a-six-percent-typed-advantage-passes-the-genuine-folded-sat-verifier.md) · [First entrance and the NO time window](the-transition-into-first-polarization-on-the-genuine-folded-sat-lift.md)

## Deleting a retained row prices an update from any old word

Write \(P\) for the pivot count, \(N=60P/D\) for the number of exterior bits, \(D=3571320,\ d=P/N=59522,\ a=1-(98303/98305)^2\). Fix the old word \(x\), the received layout and an arbitrary comparison exterior \(h\) missing \(k\) marks. Let \(E\) be its set of missed marks and \(k_+(x)\) their number currently correct at \(x\). Closing the coins on these currently eligible errors costs exactly \((1-a)^{k_+(x)}\). All other eligible rows are still sampled with their honest independent Bernoulli opportunities. The signed heat bath draws a uniform affine solution \(Y\) of those retained rows. This is the conditional law of the specified update.

Call a row outside \(E\) good. For a good row initially wrong at \(x\), translation by \(x+h\) within the retained homogeneous kernel flips its measured parity. Its failure probability at \(Y\) is exactly a half. For a good row initially correct at \(x\), its failure probability is half the chance that its direction is unspanned by the retained set \(F\). There is an exact deletion identity, summed over these eligible good rows,
\[
    \sum_j\Pr(j\text{ unspanned by }F)
       =\frac{1-a}{a}\mathbb E\big|\{j\in F:j\text{ is a coloop of }F\}\big|
       \le\frac{1-a}{a}N .
\]
Indeed a row whose direction is independent of the other retained rows is unspanned when its coin is closed and a coloop when its coin is open. No other case contributes. Every retained coloop must belong to every basis. These statements use the labelled rows and continue to hold with parallel or conflicting input rows. Charging all \(k\) erroneous rows at full loss gives the statewise bound
\[
 \mathbb E[W(Y)/P\mid x,\ \text{eligible honest errors closed}]
      \le W(x)/(2P)+\frac{1-a}{2ad}+\frac{k}{P}.                    \tag{1}
\]
It needs no intermediate random-rank estimate. The original stronger closure estimates concern the unconditional system with both signs still eligible. [Earlier deletion identity](which-initially-correct-marks-are-forced-on-the-actual-signed-sat-lift.md)

On the original genuine YES print \(k/P\le(1+225/L)2^{-49}\). The last two terms in (1) sum to less than \(0.206441\). Any word with \(W/P\le0.466\) has signed type advantage \(A\ge1-2(0.466+0.0025)=0.063\) by the simultaneous measurement estimate. It passes both native verifiers by the \(0.060\) type cutoff. Also \(R\ge A/(1+225/L)>1/16\) for large \(L\). Jensen gives \(R\ge S^2\); if \(R\le S/4\), then \(S\le1/4\) and \(R\le1/16\). Hence this **same exterior word** has \(S>0.0004,\ R>S/4\). From any \(W(x)\le0.505P\), Markov applied to (1) gives conditional probability greater than \(0.01514\) to this joint event. In particular each such prior gives unconditional next-step probability at least
\[
                            p=0.015(1-a)^k .                          \tag{2}
\]

## The first-sweep price of the actually eligible errors

On a fair start \(x\), let \(A_E\) denote the binary incidence matrix of just the \(k\) erroneous rows. Such a row is eligible exactly when it takes value one on \(x+h\), so \(k_+(x)=|A_E(x+h)|\). Set \(q=a/(2-a)\). Expanding the product in binary characters gives
\[
 Z_E=\mathbb E_x(1-a)^{k_+(x)}
   =(1-a/2)^k\sum_{u\in\ker A_E^\top} q^{|u|}
   \ \ge\ \max\{(1-a/2)^k,\ 2^{-\operatorname{rank}A_E}\}.
\]
Only the zero total character survives uniform averaging and every surviving term is positive. The rank bound also follows by taking \(x+h\) in the kernel. This prices eligibility without pretending that the \(k\) parities are independent.

The fair-initial tails for \(W(X_0)>0.505P\) and for \(S_{X_0}>0.0004\) are respectively at most \(\exp[-0.005^2N/120]\) and \(\exp[-0.0002N+o(N)]\). Charge these events once. On the rest, apply the conditional opportunity price \((1-a)^{k_+(x)}\) and (1). The small tails are negligible compared to \(Z_E\ge (1-a)^{k/2}\). For all large lifts this leaves at least \(0.014Z_E\) on a **first** entrance at time one with the sampled word passing. A later visit to a passing region could have a prior first entrant of either verdict.

## Tails and mean without restarts

Let \(H\) be the first time a polarized passing word is visited. There is also an escape bound uniform over arbitrary starting words, needed for the expectation. In each of the next four sweeps close all the \(k\) erroneous-row opportunities, whether eligible or not; this independent four-round event costs \((1-a)^{4k}\). On it one can iterate (1) by conditioning on each actual predecessor. Starting at \(W/P\le1\) gives respective conditional means below \(0.706441,0.559661,0.486271,0.449576\). Markov gives more than \(0.035\) chance of \(W/P\le0.466\) at the end of the fourth round. Therefore from every state the remaining mean time to \(H\) is at most \(4/[0.035(1-a)^{4k}]\), by iterating complete four-round blocks.

Under fair initialization, charge \(W(X_0)>0.501P\) once, at probability at most \(e^{-\alpha N}\), \(\alpha=0.001^2/120\). The remaining uniform subprobability is dominated by \(2^{-N}e^{\beta(0.501P-W(x))}\), and so is its evolution. Thus \(\Pr(W(X_t)>0.505P,\ W(X_0)\le0.501P)\le e^{-\gamma N}\) at every time, \(\gamma=0.004\beta d>0.00968\), on each fixed layout. Until such an exception, each update has the statewise success probability (2). For every integer \(t\ge1\),
\[
                     \Pr(H>t)\le (1-p)^t+e^{-\alpha N}+t e^{-\gamma N}.      \tag{3}
\]
Indeed the subevent on which the previous states all have low loss and no hit iterates the factor \(1-p\). This accounts for the genuine new retained rows at each sweep and allows previous failed entrances.

Put \(B=\lceil N/p\rceil\). Sum (3) up to \(B-1\) and bound the remaining conditional mean at \(B\) by the worst-start four-sweep estimate, multiplied by \(\Pr(H>B)\). The geometric sum is at most \(1/p\). All remaining terms are \(o(1)\): \(pB\ge N\), \(\beta k/N<4.31\cdot10^{-15}\), \(\alpha>8.33\cdot10^{-9}\) and \(\gamma>0.00968\). These margins pay for both \(B^2\) and the four-sweep worst-start cost. This proves the expected-time claim on every typical genuine YES layout. Substitution of the stated exponential horizon in (3) gives the high-probability comparison with NO.

The first entrant's verdict can also be related to its waiting time. For \(\tau\) the first polarized time, disjoint first appearances give, for any \(T\),
\[
 \Pr(\tau\le T,\ X_\tau\text{ passes})
   \ge p\sum_{j=0}^{T-1}\Pr(\tau>j,\ W(X_j)\le0.505P).
\]
The sum equals \(\mathbb E\min(\tau,T)\) up to the discarded high-loss histories, bounded by \(T(e^{-\alpha N}+e^{-\gamma N})\) using the same guard. On the genuine repeated-scope family polynomially many logarithmic runs miss the region, while the quantitative upper above applies to its sustained run. [Logarithmic consecutive obstruction](logarithmically-many-consecutive-native-failures-on-genuine-folded-sat-inputs.md)

The checker sums 512 exact signed-state deletion experiments and 18,792 compatible fills, including conflicting duplicate rows. All 256 character transforms and the tail constants agree by rational arithmetic. On two original-degree 57,141,120-pivot controls, a high-loss starting exterior underwent four successive conditional updates. The clean control's first retained set was empty and its fourth native score was 1,785,660. The two-pairing control thinned 81, 70, 73 and 77 offered errors at the four rounds; its fourth uniform affine word had \(S=0.97265625\) and actual native cost 8,928,300. Both strict cutoffs were 160,709,400. These finite tests implement the conditional law being priced. The actual unconditioned dynamics gets the event with its stated probability. [Deletion, Fourier and full-score replay](../experiments/check_same_trajectory_hitting_prices_for_near_odd_folded_sat_marks.py)
