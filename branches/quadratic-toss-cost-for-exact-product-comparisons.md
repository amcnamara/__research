# Quadratic toss complexity for exact product-weighted choices

Let \(P=\prod_{i=1}^L p_i\) and \(Q=\prod_{i=1}^L q_i\). For each parameter there is a callable returning independent Bernoulli observations. If all parameters lie in \([c,1]\) for a fixed \(c>0\), one can produce a bit of probability \(P/(P+Q)\) with \(O_c(L^2)\) expected input tosses and expected polynomial bit work. The algorithm is uniform and needs no value of \(c\). At \(p_i=q_i=1/2\) every uniformly exact algorithm needs at least \(L^2\) expected observations. The previous periodic-walk construction establishes polynomial cost with an \(O_c(L^5)\) pilot bound and supplies the exact sampler for a menu of alternatives. [Original product contest](exact-selection-with-products-of-local-bernoulli-probabilities.md) · [Quadratic-cost comparison](../experiments/quadratic_toss_product_contests.py)

## Two streams with known signs

Replace each ratio \(p_i/q_i\) by the two ratios \(p_i/1\) and \(1/q_i\). In the first fixed stream all log increments are nonpositive. In the second they are nonnegative. For each input coin, run \(L\) independent experiments ending on the first head. In one experiment write \(F\) for the number of failures. The observable \(H_F=\sum_{j=1}^F 1/j\) satisfies
\[
  \mathbb E H_F=\sum_{j\ge1}(1-p)^j/j=-\log p .
\]
Use the \(L\)-sample mean as that site's estimated cost. All comparisons are rational, and the common divisor \(L\) can be omitted in the code. This stage needs at most \(2L^2/c\) expected observations.

Merge the two streams in their original internal orders. While both are nonempty, take a negative increment when the current estimated sum is nonnegative and take a positive increment otherwise. Append the remainder. Repeat this period of length \(n=2L\) on the integers and stop the walk at either \(-n\) or \(n\). At each step offer the two local coins with equal probability. A head takes the indicated direction and a failure holds. The unit coin always succeeds. The local right/left odds are the specified ratio. Every pilot record preserves the product of the odds, so the positive exit has probability \(P/(P+Q)\) by the original harmonic-increment calculation.

For the running time, let \(E\) be the sum of the two maxima of the absolute cumulative cost-estimation errors over prefixes of the respective fixed streams. For every fixed \(s>0\),
\[
                  \sup_{L,\;p_i,q_i\in[c,1]}\mathbb E e^{sE}<\infty.
\]
Indeed \(H_F\le1+\log(F+1)\), and \(F\) has a geometric tail bounded uniformly at fixed \(c\). Thus \(Y=H_F-\mathbb EH_F\) has a uniform bound on \(\mathbb E[Y^2e^{s|Y|}]\) for every fixed \(s\). Taylor's inequality gives \(\mathbb E e^{uY}\le e^{C_{s,c}u^2}\) for \(|u|\le s\). In a single stream the final error sums \(L^2\) independent terms \(Y/L\). Its moment generating function at either sign of any fixed \(u\) is bounded independently of \(L\). Applying the nonnegative submartingale maximal inequality at both signs of \(2u\) bounds the maximum's upper tail by \(C e^{-2u x}\). Integrate and then use independence of the streams to obtain the displayed claim. Later decisions in the merge select prefixes of these same two fixed orders.

Each individual pilot cost is at most \(-\log c+2E\). Throughout the greedy portion its estimated prefix sum stays within the largest pilot cost of zero, including its last step, so every true prefix sum there is in \([-H,H]\) with \(H=-\log c+3E\). The rest of the true path is monotone and ends at \(D=\log(P/Q)\). If \(D\ge0\), every interval within this period loses at most \(2H\) in log odds. A wrapped interval loses at most \(\max(H,D)-D+H\le2H\), since all single-period prefix sums lie in \([-H,\max(H,D)]\). Additional whole periods have nonnegative gain. For \(D<0\) apply the same bound in the reverse, favorable direction.

For example when \(D\ge0\), reflect at \(-n\) and absorb at \(n\). If \(u_j,d_j\) are the right and left probabilities per attempt, the mean \(t_j\) to advance one site satisfies \(t_{-n}=1/u_{-n}\) and \(t_j=1/u_j+(d_j/u_j)t_{j-1}\). This includes holding. Each \(u_j\ge c/2\), and every interval product of \(d_j/u_j\) is at most \(e^{2H}\). Summing the resulting bounds over \(j=0,\ldots,n-1\) costs \(O_c(L^2e^{2H})\). Reflection bounds the original exit time and averaging over pilots gives \(O_c(L^2)\) attempts. An attempt consumes at most one input toss. The pilot fractions have polynomial expected bit cost: their denominators divide the least common multiple of the integers up to the longest failure run. That run is at most the total number of pilot observations, whose fixed moments grow polynomially in \(L\) by the geometric bound. The walk itself stores an index and a position.

For \(q\) explicitly listed positive alternatives, the pairwise coupling from the past uses \((q-1)^2\) expected comparisons. Each alternative's pilot costs can be reused. Conditional on the pilots, the output law of every pair comparison is fixed, so the random maps and the event that another map is needed are independent of the pilot records. Each new pair is uniformly offered. Averaging the pair costs gives \(O_c(q^2 L^2)\) expected input tosses for a full draw when \(q\ge2\) and \(L\ge1\). [Menu implementation](../experiments/quadratic_toss_product_contests.py)

## A fixed pilot budget in the original order

A second construction uses exactly \(2L^2\) pilot tosses for a comparison, preserves the original \(L\) sites, and changes the probability of offering each side of the local race. The full expected toss cost remains \(O_c(L^2)\). This construction also needs no lower bound supplied to the code. [Rational calibration](../experiments/rationally_balanced_product_contests.py)

Put \(m=L\ge1\). Toss each parameter coin \(m\) times independently, obtaining head counts \(X_i,Y_i\) on the two sides. Form \(h_i=(1+X_i)/(1+Y_i)\), \(R=\prod_i h_i\), \(e=\lfloor\log_2 R\rfloor\) and \(s=R/2^e\in[1,2)\). For \(i=1,\ldots,L\), set
\[
        u_i=2^{\lfloor ie/L\rfloor-\lfloor(i-1)e/L\rfloor},
\]
and multiply \(u_L\) by \(s\). The product of the \(u_i\) is \(R\). In any cyclic interval of length \(n\), including multiple turns, the product of its \(u_i\) lies between \(R^{n/L}/4\) and \(4R^{n/L}\). The power-of-two part telescopes with error less than one in the exponent. The number of visits to the last site differs from \(n/L\) by less than one.

Offer the \(p_i\)-coin against the \(q_i\)-coin with rational offer odds \(w_i=u_i/h_i\). The first successful side advances the walk. Its right/left odds \(r_i'=w_i p_i/q_i\) satisfy \(\prod r_i'=P/Q\) for every record, since \(\prod w_i=1\). Exact rational offer probabilities use fair binary digits by comparing a uniform binary fraction against the rational threshold. The expected number of fair digits per offer is at most two. The integers used to represent the thresholds have \(O(L\log(L+1))\) bits.

For one head count \(X\sim{\rm Bin}(m,p)\), let \(A=(X+1)/[(m+2)p]\). Direct binomial summation gives
\[
 \mathbb EA=\frac{mp+1}{(m+2)p}\le1+\frac{1}{(m+2)c},\qquad
 \mathbb E A^{-1}=\frac{m+2}{m+1}\bigl(1-(1-p)^{m+1}\bigr).
\]
By concavity of powers between zero and one, \(\mathbb EA^t\le1+O_c(1/m)\) uniformly for \(|t|\le1\). For an interval \(I\) of length \(n\), let \(k_i\) be its number of visits to site \(i\). Using \(h_i=(p_i/q_i)A_i^{(p)}/A_i^{(q)}\), the product of its \(r_i'\) differs from
\[
 \left(\frac P Q\right)^{n/L}
 \prod_i\left(A_i^{(p)}/A_i^{(q)}\right)^{n/L-k_i}
\]
by a factor between \(1/4\) and \(4\). Every \(|n/L-k_i|<1\); the \(2L\) pilot records are independent. For either exponent \(z=\pm1\), the expectation of the interval product raised to \(z\) is at most \(4\exp(O_c(L/m))(P/Q)^{zn/L}\). This controls each adverse interval in the reflected-walk recurrence.

For example if \(P\ge Q\), take \(z=-1\). Measure time first in moves, with conditional right probability \(b_i=r_i'/(1+r_i')\). In the reflected recurrence, expanding \(1/b_i=1+1/r_i'\) makes each summand either an adverse interval product or the same interval extended by one site. There are \(O(L^2)\) terms, each of bounded expectation. When \(P<Q\) use the positive exponent and reflect in the opposite direction. A move needs at most \(1/c\) expected offers, conditional on the record and the current site. Hence \(2L^2\) pilot tosses suffice even in the original factor order, including orders with exponentially slow uncalibrated walks. The checker sums over all pilot records for lengths one through three and independently solves the finite absorption and time equations. [Exact calibration checks](../experiments/check_rationally_balanced_product_contests.py)

## Pricing the individual coin probabilities

Alternatively, on each parameter toss until \(r=L+1\) heads have appeared. With waiting time \(T\), use \(\hat p=(r-1)/(T-1)\) and form \(h_i=\hat p_i/\hat q_i\). This is the same inverse-binomial estimator used for component counts. With \(A=\hat p/p\), its exact moments are \(\mathbb EA=1\) and \(\mathbb E A^{-1}=(r-p)/(r-1)\le1+1/L\). The first follows by cancelling a factor in the negative-binomial mass, and the second by \(\mathbb ET=r/p\). Thus \(\mathbb EA^t\le1+1/L\) for \(|t|\le1\). Every adverse interval product in the calibration proof now has expectation at most \(4(1+1/L)^{2L}\le4e^2\), uniformly over **all** strictly positive input probabilities. [Inverse-binomial counting identity](componentwise-witness-sampling-with-pinned-quaternary-registers.md)

Write \(g_i=1/\min(p_i,q_i)\). At residue \(i\) one move costs at most \(g_i\) expected input tosses for every pilot record. In the favorable reflected recurrence this inserts the multiplier \(g_i\) on both interval terms starting at that site. In the sum over at most \(2L\) starting indices and the \(L\) destinations \(j\), a given residue appears as a start at most \(2L\) times. Consequently the walk costs at most \(16e^2 L\sum_i g_i\) in expectation. The pilots cost exactly \((L+1)\sum_i(1/p_i+1/q_i)\le4L\sum_i g_i\). In total,
\[
             \mathbb E T_{\rm input}<123 L\sum_{i=1}^L\frac1{\min(p_i,q_i)}.
\]
For equal-order factors in \([c,1]\) this is \(O(L^2/c)\) with an absolute hidden constant. The tie lower bound below gives a worst-case \(\Omega(L^2/c)\) on the same promise for \(0<c\le1/2\), by taking interior ties \(s\downarrow c\). The heterogeneous upper bound need not be sharp for each individual instance.

The rational walk uses one input toss per offer, so its public deadline may include pilot tosses. Hitting the deadline in the pilot returns a timeout. Conditional on an entire finished pilot record, the remaining allowance is a fixed walk deadline, to which the cycle-time identity below applies. For a supplied lower bound \(c\), a budget of \(\lceil246L^2/c\rceil\) has success probability at least \(1/2\) by Markov's inequality. Repeating independent capped attempts \(t\) times leaves probability at most \(2^{-t}\) of no result, and the conditional output odds are exact. This bound counts calls of the input coins.

## A matching lower bound at a tie

Choose \(c<s<1\). Compare the model \(p_i=q_i=s\) with \(p_i=s+\delta,\ q_i=s-\delta\). The algorithm can adaptively choose either side and any label. Its transcript KL divergence in the direction from the tie is at most
\[
 \mathbb E_0 T \max_{\pm}D_{\rm KL}(\mathrm{Ber}(s)\Vert\mathrm{Ber}(s\pm\delta)).
\]
This follows by the chain rule at a bounded stopping horizon; extend by truncation for an almost surely halting algorithm. Processing the transcript into its output can only reduce divergence. At the tie the target is \(1/2\); at the alternative its derivative at zero is \(L/(2s)\). Dividing both divergences by \(\delta^2\) and passing to zero gives \(\mathbb E_0T\ge L^2(1-s)/s\). In particular the fair-point bound is \(L^2\) when the class includes a neighborhood of \(1/2\). Here observations are individual fresh tosses. If one fair-bias parameter is shared across all \(p_i=p\) and \(q_i=1-p\), the same perturbation is available; a homogeneous walk to \(\pm L\) uses exactly \(L^2\) mean tosses at \(p=1/2\).

Any fixed uniform additive error \(\eta<1/2\) also requires \(\Omega_\eta(L^2)\) expected tosses at the fair tie. Set \(\delta=\tfrac12\tanh(k/L)\) for a fixed \(k\) with \(\tanh k>2\eta\). The two signs yield targets \((1\pm\tanh k)/2\). Use the alternative on the opposite side of \(1/2\) from the algorithm's tie output probability. The output divergence is at least \(-\tfrac12\log(1-(\tanh k-2\eta)^2)>0\), whereas each observation contributes at most \(\log\cosh(k/L)\le k^2/(2L^2)\). This lower bound assumes access through individual statistical observations and allows parameter-independent internal randomness.

## Public deadlines

In a fixed periodic order, the ratio of positive to negative first exits is \(P/Q\) separately at every attainable time. Split a trajectory at its last return to zero. Reverse the final excursion and translate it by one period to start at zero, leaving preceding unsuccessful excursions intact. The successful segment from zero to \(+n\) stays in the open positive interval between its endpoints. Its image first hits \(-n\). Each undirected residue-edge contributes its right/left traversal ratio once after cancellations, so the path weight ratio is \(\prod_j u_j/\prod_j d_j=P/Q\). Holding steps and deterministic costs depending only on the residue are preserved. This is a nearest-neighbor instance of the generalized Haldane cycle-time equality. [Qian and Xie, cycle-time equality](https://arxiv.org/abs/cond-mat/0507659)

A public attempt deadline may therefore return a winner or a timeout. Conditional on completion, the winner has the same exact odds. Subsequent trials may change order and deadline using the history of timeouts and fresh pilots, provided eventual completion has probability one. A direction-dependent deadline can bias an otherwise fair walk. For two fair sites the positive exit by move two has mass \(1/4\), and the negative exit by move four has mass \(3/8\). The checker compares both clocks and the finite-time laws directly. [Exact stopping and pilot checks](../experiments/check_interrupted_periodic_product_contests.py)
