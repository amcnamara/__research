# Confinement after a late selector phase entrance from microscopic zero

On the connected positive consecutive-triple cycle, observing almost unanimous selectors once on the actual cold scan suffices for confinement through an exponential time. At sufficiently strong fixed selector coupling this works for either label, for every original admissible spacer length, and with arbitrary work and colors at the observation. A late entrance near the passive state prevents all subsequent native passes after eleven complete sweeps of confinement. A late entrance near the active state gives uninterrupted native passage after the trailing-cover repair time. These native conclusions hold through any polynomial horizon with exponentially high confidence, and through an exponential interval at a possibly smaller rate.

Use rate-one clocks, \(12\mid L,\ N=L^2,\ n=N/2\), the ordered trailing-cover instance and the original gap parameter \(0<\gamma\le1/2\). Let \(q\in(0,1/8]\) be a fixed desired upper fraction of dissenting selectors. Fix any original admissible repetition \(a\). There exist \(\delta(q)>0\) and \(J_0(a,q)\) such that, at every fixed \(J\ge J_0\) and admissible \(K\), the following holds. At a stopping time \(\sigma\ge17\) before a polynomial deadline, observe the selectors. If at most \(\delta N\) differ from a bit \(b\), then fewer than \(\lceil qN\rceil\) differ from \(b\) at **every** subsequent time through
\[
                   \sigma+\exp(aJqN/50000).
\]
The joint probability of the observation and a violation is \(e^{-\Omega(N)}\), uniformly for a polynomial list of stopping rules. A first entrance is allowed. The upper bound is on the original cold trajectory, even when an entrance is rare. The probability of reaching either neighborhood from zero after the early pin reversal remains open. At every original strength the first-visit edge count alone gives a long fixed interval. [All-strength interval and native controls](the-native-report-after-a-nearly-unanimous-selector-observation.md)

## Stationary comparison for the dissenting population

Write \(E_b\) for the shell of exactly \(\lceil qN\rceil\) dissenting selectors, and \(w\) for the entire Boolean word at the observation. Write \(s=-\log\lambda>a/2560,\ c=\log(342/341)\). For any \(w\) with at most \(\delta N\) dissenters, its isolated body loss is at most \(8J\delta N+4N\). There are \(4N\) nonequality rows before private repetitions and at most eight disagreement incidences per dissenter. Every word of \(E_b\) has at least \((2/5)JqN\) equality violations by the Margulis edge expansion, for all large \(N\). The full trit sum at every Boolean configuration is within the common bridge factor of range \(1.01^N\), and there are \(2^{3N}\) Boolean words. Therefore
\[
 \frac{\Pi(E_b)}{\Pi(\mathrm{Boolean}=w)}
 \le (1.01\cdot8)^N
      \exp[-sN((2/5)Jq-8J\delta-4)]
 \le e^{-aJqN/10000}.                                                   \tag{1}
\]
For the last inequality it suffices that \(\delta\le10^{-5}q,\ Jq\ge10^8\). In the stationary chain a shell entrance changes a selector. Stationarity bounds its entrance intensity by its departure intensity, at most \(N\Pi(E_b)\). The chain initialized at \(\Pi(\cdot\mid\mathrm{Boolean}=w)\) thus has probability at most \((1+Nt)\) times (1) of hitting the shell by time \(t\). [Full bridge factors](interior-selector-marginal.md) · [Edge expansion and first visits](active-components-before-a-late-cold-pass.md)

## Two color configurations with a shared Boolean path

Restart at the observed microscopic word. The first color configuration \(X\) consists of its actual trits. Independently conditional on \(w\), choose a second configuration \(Y\) from the physical conditional color law given \(w\). To construct \(Y\) with a clock history, start it in that conditional law sixteen units earlier, keep \(w\) fixed until the restart, and use its ordinary trit clocks. Its law at the restart is still the exact conditional. After the restart share the Boolean word, all clock addresses, and both layers' trit update randomness. With probability \(\theta=(341/342)^2\) use the same independent draw from the site's field in both layers. Otherwise use a common uniform quantile for their two residual conditionals. This is possible since the trit has two incident weights between 341 and 342.

Under law \(R\) each Boolean outcome uses the physical conditional from \(X\); under law \(P\) it uses the conditional from \(Y\). The first layer under \(R\) gives the actual continuation. The second layer under \(P\) gives the chain initialized as in (1), even for a prescribed first color word. The laws have the same initial joint distribution and trit transition mechanism. On the augmented records the log likelihood \(\log(dR/dP)\) is the sum, at Boolean rings, of the log ratios of probabilities of the chosen Boolean outcome. The records integrate out the uniforms selecting those outcomes. Auxiliary Boolean marks can still be used to prove high-probability estimates under \(R\). [Two-layer physical heat bath and logarithmic odds comparison](exponential-mean-native-passage-from-microscopic-zero.md)

Choose the fixed parameters
\[
 u=\lceil2\log(10^8/q)\rceil+4,\qquad
 z=q/[10^9(u+1)],\qquad \delta=z/100 .
\]
Increase \(J\) so that \(J\ge10^8(u+1)/q\), \((u+3)p_J<z\), \(16u e^{-aJ/2048}<z/100\), and \(2u e^{-caJ/8}<aJq/10^7\), where \(p_J=\tfrac12(342/341)^{-\lceil13aJ/100\rceil}\). These are simultaneous for all sufficiently large \(J\). The first \(u\) time units require a separate likelihood estimate. The late part of the estimate will depend only on the colored sites that still remember their initial configuration.

## Likelihood during the first fixed interval

On the original cold path the number of strict-vote exceptions per late unit grid interval is at most \(10^{-30}p_JN\), simultaneously up to the last possible observation plus \(u+2\), with failure probability \(e^{-\Omega(N)}\). The first-visit expansion calculation therefore bounds the union of dissenters up to elapsed time \(u\) by \(zN\). Its seed count is \(\delta N+O(L)+(u+3)10^{-30}p_JN\). This is the only part of the comparison that uses the prior cold history. It applies jointly, without conditioning the estimate on the time or word of a rare observation. [Strict-vote count on the physical cold trajectory](tied-selector-updates-and-the-active-three-core.md)

Until the population exceeds \(zN\), the rate of selector rings adjacent to a dissenter, or at an irregular site or the probe, is at most \(9zN\) for large \(N\). Exponential Poisson domination bounds their count over \(u\) by \(20uzN\), except with exponentially small probability. At any remaining site all eight neighbors equal \(b\). In the shadow \(Y\), each comparison equality bundle favors truth by at least \(aJ/32\) in base-\(342/341\) log odds, except on a sufficient local envelope failure. Indeed a pair's two endpoints each had a ring with a final field mark in the preceding sixteen units with joint probability \([\theta(1-e^{-16})]^2\). On that event the false-over-true exponent has mean \(-2/15\). On its complement the exponent is at most one. The upper envelope has mean below \(-1/10\), is independent across private copies at a prescribed ring, and fails the bundle bound with probability at most \(e^{-aJ/2048}\). The shadow prehistory makes this valid starting at elapsed time zero. The tests depend only on the private trit clocks, field marks and draws, independently of the selector's clock. At most sixteen bundles are queried at a site. Bounded-dependence coloring of the centers and domination of each center's count by its Poisson(\(u\)) count bound the number of these bad rings by \(zN\) with exponentially high confidence. The sufficient envelope permits arbitrary Boolean updates and both kinds of trit residual choices. [Private-row calculation and color fields](native-loss-after-the-private-pin-reversal.md)

A clean, unexceptional shadow selector favors \(b\) with odds at least \(\exp[c(8aJ/32-5a-1)]\ge\exp(caJ/8)\), irrespective of the current work and the incumbent bit. An actual write of \(1-b\) at a site with all neighbors \(b\) is charged to the original strict exceptions. Other than at most \(22(u+1)zN\) charged selector rings, the log likelihood contribution of each selector ring is at most \(e^{-caJ/8}\). A charged ring costs at most \(\log2+c[(16J+6)a+1]\le aJ\). With exponentially high confidence the total selector ring count is at most \(2uN\). There are \(2N\) nonselector Boolean clocks and at most \(4uN\) of their rings with the same confidence. Any of these costs at most \(\log2+13ac\le a\) in log likelihood. Summing the three bounds and using the choice of \(J\), the entire first interval costs less than \(10^{-6}aJqN\). This estimate allows arbitrary raw and gate errors at the observation.

## The total cost after the color configurations begin to agree

When a Boolean ring reads discrepancies at \(k\) incident private endpoints, its log likelihood contribution is at most \(2ck\). Each affected pair changes its log-odds contribution by at most \(2c\), and the log probability of either Bernoulli outcome is 1-Lipschitz in its log odds. Charge multiplicities. At most \(100aJN\) endpoint incidences are read in total by one ring of each Boolean clock, including the probe.

Dominate the discrepancy at trit \(i\) by an indicator \(D_i\) initially one, which resets to zero on a field mark and otherwise becomes the logical OR of its two neighbors. Both trit draws agree when their neighbors and their shared Boolean controls agree. This domination holds pathwise and uses only the exogenous trit tapes. Write \(r_i\le3\) for the total number of Boolean read incidences at trit \(i\) and give it weight
\[
       w_i=\sum_j2^{-\operatorname{dist}(i,j)}r_j,
       \qquad I=\sum_i w_iD_i,
       \qquad W=\sum_i w_i\le300aJN.
\]
The distance is along the physical color ring. Thus \(r_i\le w_i\le9\) and either neighboring weight is at most \(2w_i\), however long the spacers. Set \(d_0=1-\theta<0.006\). The trit generator satisfies
\[
 \mathcal LI\le-(1-4d_0) I,
 \qquad \sum_{\text{trit rates}} (\Delta I)^2
 \le9\sum_i w_i[D_i+d_0(D_{i-1}+D_{i+1})]\le10 I.
\]
The sum over rates includes the probability of each outcome. For \(0<y\le1/100\), each jump of \(yI\) is at most \(9y\) in absolute value. The quadratic exponential remainder gives \(\mathcal L e^{yI}/e^{yI}\le-0.9yI\). Using the time-dependent multiplier \(y(v)=y e^{-0.9(u-v)}\) for \(0\le v\le u\) yields
\[
                         \mathbb E e^{yI(u)}\le e^{y e^{-0.9u}W}.
\]
After \(u\) let \(H\) count all read incidences of infected endpoints at the Boolean rings. At site \(v\) its increment is \(k_v\), with \(\sum_v k_v=\sum_i r_iD_i\le I\). Write \(M\) for the maximum possible increment at a single Boolean clock, a constant at fixed \(a,J\). Choose \(y=\min(1/100,1/M)\) and \(h=y/4\). Since \(0\le h k_v\le1/4\), the Boolean clocks increase the exponential generator ratio of \(e^{yI+hH}\) by at most \((4/3)hI\). Its full drift is nonpositive. Integrating the nonnegative supermartingale and using \(H\) monotone gives, even on the infinite future,
\[
            \mathbb E e^{hH(\infty)}\le\exp(300y aJN e^{-0.9u}).
\]
The choice of \(u\) gives \(300e^{-0.9u}<q/10^7\). Exponential Markov bounds the chance that \(H(\infty)>10^{-6}aJqN\) by \(e^{-\Omega(N)}\). This argument controls the *total likelihood cost*, including repeated reads of one disagreeing color. Its time and strength estimates use only the number of read endpoints and remain valid for every admissible spacer length. Together with the first interval, the full log likelihood through the proposed exponential horizon is at most \(10^{-5}aJqN\) outside the stated exceptions under \(R\).

On that event the probability under \(R\) of a shell visit is at most \(e^{10^{-5}aJqN}\) times its probability under \(P\). Applying (1) at \(t=e^{aJqN/50000}\) proves confinement. The shadow and fresh-tape errors are uniform conditional on the stopped past. For the original cold strict-vote error one integrates the single simultaneous bound over the actual trajectory. This proves the joint statement and permits a polynomial union over observations.

## Native reporting and physical importance cost

Take \(q=\gamma/18000000\). Over a polynomial future horizon every report after \(\sigma+12\) fails on the passive side. On the active side every report after \(\sigma+2+\lceil2700\log(8/\gamma)\rceil\) passes. Both statements use the same confinement event, the eleven-sweep peak requirement, and the all-active violation repair with slack between integer endpoints. The peak, work-anomaly, scheduled-repair and contact estimates each cost at most a fixed number of uniform \(e^{-c_0N}\) errors per tested integer grid interval. Their proofs therefore also cover \(e^{c_1N}\) subsequent sweeps for a sufficiently small \(c_1(a,J,K,\gamma)>0\) by the same union bound. For the ordinary uniform site scan take a stopping index at least \(18S\), with \(S\) the number of microscopic sites. Poisson concentration places it after time 17 and transfers the conclusions with, for example, twice the respective delays in \(S\) updates. [Both reporting bounds and timing margins](the-native-report-after-a-nearly-unanimous-selector-observation.md)

A proposal that reports a word only after the indicated delay following a passive entrance, and uses raw zero if no eligible word is available, has passing probability \(e^{-\Omega(N)}\), also for polynomially many honest cold runs. This permits arbitrary selection among eligible states and any completion preserving the chosen raw bits. The true physical YES law passes with probability at least \(1-0.55^N\). Cauchy–Schwarz on that event yields full reverse second moment \(\exp[\Omega(N)]\). The probability that the unrestricted zero start passes before either near-unanimous return remains undetermined. [Full physical target mass](completing-raw-words-on-the-full-spin-reduction.md)

The checker verifies 13,296 weighted disagreement-generator states, 4,416 Boolean likelihood factors and 6,122 coupled record sums with their direct single-layer projections on three twisted physical rings. It checks 24 inequalities for the prefix, shell and tail budgets. [Reproducer](../experiments/phase_confinement_from_an_observed_cold_state.py)

    python3 -Bu experiments/phase_confinement_from_an_observed_cold_state.py
