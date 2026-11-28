# Receiver protection in the unit-rate split-expander walk

On the actual four-lane paired expander with \(k\) sites per shore, the uniform failed-printed-row walk from the exact passive physical law misses the native cutoff \(b\le k/2\) throughout its first \(31k\) printed steps with probability \(1-e^{-\Omega(k)}\). In the continuous realization with each effective row at rate one, the same holds throughout the first 28 units. At any stopping time when at least \(3k/4\) sites in \(Q\) each have a full core fiber, the next 28 units have the same protection, uniformly conditional on the past. The probability of such renewals along a polynomial-length trajectory remains open. [Printed rows, native score and passive starting law](active-core-sets-in-the-resplit-paired-expander.md)

## A lower process for each of the two outgoing literals

Split each rate-one potential row clock into three independent clocks of rate \(1/3\), one per literal choice. At a failed cycle row the two operative choices delete the left one or add the right one. These are monotone maps on a core word. Marks on the pad count as printed steps at a failed cycle row. The total instantaneous rate of printed steps, including these pad choices, is the current native score \(f\).

Each \(Q\) core has six occurrences. Its only negative occurrences are the two outgoing positions \(4,5\), in zero-based order. For each such outlet take the two positive receiver bits \(x,y\) in its own printed work triple. The receiver is a site of \(P\). Every one of these receiver occurrences belongs to just this positive work row. Its only possible loss of a one is the delete-left mark on its own outgoing cycle implication. All \(4k\) outlet rows have distinct receiver occurrences, including the two rows with the same graph arc. [Exact roles and signs](active-core-sets-in-the-resplit-paired-expander.md#the-actual-passive-start)

For each core keep a six-bit word \(w\) bounded coordinatewise by its true word and two bits \(s_\ell\le x_\ell\lor y_\ell\), one per outlet. Start with the actual core word and \(s_0=s_1=0\). Use the native neutral moves on \(w\) and discard all work additions to it. At outlet \(j=4+\ell\), perform the following updates.

* A tail-literal mark erases \(w_j\) when \(s_\ell=0\).
* Either head-literal mark sets \(s_\ell=1\) when \(w_j=1\). Their combined rate is \(2/3\).
* A dedicated mark of rate \(1/3\) erases \(s_\ell\).

To implement the last mark, provide two independent delete-left clocks at the two receiver positions. If exactly one receiver bit is one, give its native delete-left move the dedicated clock. In all other states use the original order of the two clocks. The unused clock always serves the other native receiver. The resulting predictable permutation preserves the native generator, including the rate of every marked row outcome. A sole live receiver can disappear only at the dedicated mark. With both live, one update cannot erase both. At a head mark with \(w_j=1\), either a receiver is already live or the actual row is false and the selected head is set. At a tail mark with \(s_\ell=1\) the true tail is protected. These facts preserve both lower bounds at every mark.

The lower chains have independent driving clocks over *all* \(2k\) cores. The choice of recipient for a dedicated native clock may depend on the true system, but the lower chain uses only the clock's own mark. Neutral clocks on \(Q\), the three choices at each outlet, and the dedicated clocks on \(P\) are disjoint across the chains. A lower core that has become empty never regains a one. Consequently a lower core surviving at time \(t\) certifies a true active site throughout \([0,t]\).

## A computable time window from any observed word

Write \(r_t(w)\) for the survival probability of the lower core from \(w\) with both receiver bits reset to zero. There are \(64\cdot4=256\) states. For any observed native state \(X\) with core pairs \(w_i,v_i\), define
\[
       L_t(X)=\sum_{i\in Q}\big[1-(1-r_t(w_i))(1-r_t(v_i))\big].
\]
The native score dominates the number of active \(Q\) sites. Indeed, active \(P\) sites each pay one, and every active \(Q\) site with an inactive receiver pays an additional failure. The number of \(Q\) sites with both receivers active is at most the number of active \(P\) sites by the lane degrees. Conditional on the history at any finite stopping time \(\tau\), independent future lower chains therefore give
\[
       \Pr\!\left(\inf_{0\le s\le t} f(X_{\tau+s})< L_t(X_\tau)-h
                     \,\middle|\,\mathcal F_\tau\right)
                 \le e^{-2h^2/k}.
\]
This prices the whole future interval even if it is later selected by observing its lowest native score. A union bound covers polynomially many stopping-time restarts, with each eligibility test made at its own start.

At physical zero each \(Q\) core is \(010011\) in fiber order, the integer 50 in the little-endian kernel. Put \(p_t=1-(1-r_t(50))^2\). Direct rational enclosures give
\[
       p_{28}>0.50547,\qquad r_{28}(63)>0.6848.
\]
For \(r_{28}(63)\) the initial core is full. Hence \(3k/4\) sites each with one full core already give \(L_{28}>0.5136k\).

The passive comparison with \(D\) second-center departures from physical zero gives
\[
      \Pr(D>k/100)\le 2^{1+N/32-\kappa k/200}
                      \le 2^{1-9k}
\]
for all sufficiently large \(k\), using \(N\le3136k\) and \(\kappa\ge21504\). At least \(99k/100\) canonical \(Q\) pairs then remain available. At integer \(t=2,\ldots,28\) set \(a_t=(99/100)p_t-1/5000\). With exponentially high probability at least \(a_t k\) canonical pairs survive at each such \(t\). Their earlier survival is automatic. In particular \(a_{28}>1/2\), proving the continuous-time claim. [Passive pin comparison](passive-completion-after-supplying-the-entire-port-mask.md)

## Counting actual printed steps

The score starts at \(27k\) at physical zero. A clone flip alters its one work row and changes the total number of adjacent cycle descents by at most one. A pad flip leaves the score fixed. Thus on the same passive event the initial score is at least \(26.98k\). Up to step \(13k\), each waiting time is stochastically dominated by an independent exponential of rate \(26.98k-2j\) at step \(j\), using a common fresh unit exponential for each holding time. Their total mean is bounded by
\[
       \int_0^{13k}\frac{dz}{26.98k-2z}
          =\tfrac12\log(26.98/0.98)<1.7 .
\]
All rates exceed \(0.98k\). The exponential moment at parameter \(\epsilon k\) bounds the probability of exceeding \(7/4\) by \(e^{-\Omega(k)}\) for sufficiently small fixed \(\epsilon>0\). Indeed the logarithm of the moment is at most \(1.7\epsilon k+O(\epsilon^2 k)\).

From \(7/4\) to 28 the integrated native step rate on the simultaneous survival event is at least
\[
       k\left(\tfrac14 a_2+\sum_{t=3}^{28} a_t\right)>18.09k .
\]
This uses survival at the right endpoint of each interval. For a counting process of intensity \(f\), the exponential with logarithm \(-z\Delta N+(1-e^{-z})\int f\) has mean at most one for \(z>0\). With a sufficiently small fixed \(z\), fewer than \(18k\) arrivals jointly with the displayed integrated bound have probability \(e^{-\Omega(k)}\). Thus at least \(31k\) registered steps occur by time 28 on the high-probability event that the entire interval misses the cutoff. The proof uses the original uniform printed choices throughout.

The checker uniformizes at rate \(16/3\), retains 340 terms of evolution after step zero, and rounds each discrete survival value down to a multiple of \(2^{-44}\). At \(x=16t/3\) it sums the nonnegative numerator through degree 340 and bounds \(e^x\) above by that exponential Taylor sum plus \(\big(x^{341}/341!\big)/(1-x/342)\). All quoted comparisons use rational arithmetic. The checker also exhausts the two coupled one-bit inequalities over 420 literal marked cases and identifies all 128 distinct receiver occurrences on a printed 32-site instance. [Reproducer](../experiments/surviving_q_outlets_in_the_split_walk.py)

    python3 -B experiments/surviving_q_outlets_in_the_split_walk.py

## The earliest possible pass and its probability

Let \(x^0\) be the occurrence word represented by physical zero, and use Hamming distance on the \(48k\) occurrences. Pads can have either value. For every integer \(0\le r\le k\) the exact distance to native score at most \(r\) is
\[
                        d(x^0,\{f\le r\})=20k-2r.                     \tag{1}
\]
The nearest passing word for a strict threshold \(0<b\le k/2\) therefore needs exactly \(D_*=20k-2(\lceil b\rceil-1)\) native steps. This shortest passage itself occurs with probability \(e^{-\Theta(k)}\) at unit rates from the canonical word.

The all-zero occurrence word satisfies every row and differs from \(x^0\) on \(20k\) occurrences. For any candidate \(z\), its saving in distance relative to that word is \(\sum_i(2x_i^0-1)z_i\). In every fiber the sum of these coefficients over the whole cycle is nonpositive. On a proper cyclic interval its maximum in the five respective fiber roles is \(1,2,2,1,1\), by the displayed canonical patterns. Every nonconstant fiber of \(z\) decomposes into one such interval per descent. Thus the total saving is at most twice the number of descents, hence at most \(2f(z)\).

For equality choose \(r\) distinct \(P\) sites and place ones only at slots 6 and 7 of their first guard. These slots have ones in \(x^0\) and occur in the two clauses testing guard word \(11\). The second guard is zero. The construction satisfies all work clauses and has precisely one descent at each selected site. Its distance is \(20k-2r\). This also gives the least loss at every edit radius between \(18k\) and \(20k\) by integer inversion of (1).

Fix this target \(z\). While \(m>0\) coordinates remain different along a path that always flips a coordinate toward \(z\), the distance traveled from \(x^0\) is \(20k-2r-m\). The saving bound gives \(f(X)\ge r+m/2\). At most \(r\) of these failed effective rows also fail at \(z\), and every other failed row offers at least one correcting occurrence among its three actual marked choices. This includes a failed binary implication with its genuine pad choice. The conditional probability of reducing \(m\) is at least
\[
                      \frac{f(X)-r}{3 f(X)}\ge\frac{m}{3(m+2r)}.
\]
Multiplying to \(m=0\) gives probability at least \(3^{-(20k-2r)}/\binom{20k}{2r}\). Every such trajectory hits score \(r\) at the earliest possible step. Every native step changes at most one occurrence, which proves the matching lower bound on time. For the calibrated \(r=\lceil b\rceil-1\), the receiver theorem bounds the chance of even one pass by step \(31k\) above by \(e^{-\Omega(k)}\), including when starting exactly at \(x^0\).

More generally suppose the initial occurrence word differs in at most \(h\) positions from \(x^0\). No walk from that word passes before \(D_*-h\) steps. It is within \(20k+h\) of the all-zero satisfying occurrence word. Every failed effective row offers at least one correcting occurrence toward that satisfying word, so the chance of an exact solution by \(20k+h\) steps is at least \(3^{-\lfloor20k+h\rfloor}\). Taking \(h=k/100\) proves that on every sufficiently large typical passive start the probability of a pass by any integer deadline between \(\lceil20.01k\rceil\) and \(31k\) is \(e^{-\Theta(k)}\), uniformly. Integrating gives the same order on the original passive distribution.

The receiver bound also allows adaptive postprocessing of the returned raw word. On the simultaneous high-probability event there are more than \((1/2+1/5000)k\) active \(Q\) sites throughout the first \(31k\) registered steps. Each edited occurrence deactivates at most one. Any procedure that selects a visited word from polynomially many honest runs, edits at most \(k/5000\) raw bits and completes all private variables arbitrarily therefore has full physical second moment \(e^{\Omega(k)}\). The true YES centers pass with probability \(1-e^{-\Omega(k)}\), so Cauchy–Schwarz on the pass event gives this comparison. [Physical target mass at the native cutoff](failed-clause-repair-on-a-paired-bipartite-expander.md#the-actual-passive-start)

The second checker enumerates 768 fiber masks, verifies 26 attaining targets on the actual printed rows under three pad patterns, and checks the correcting-choice bound on 4,408 prefixes with 1,797,744 native marked choices. [Printed distance and shortest-path checks](../experiments/shortest_paths_to_the_split_expander_cutoff.py)

    python3 -B experiments/shortest_paths_to_the_split_expander_cutoff.py
