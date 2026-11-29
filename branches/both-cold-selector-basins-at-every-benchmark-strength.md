# Both cold selector basins at every original benchmark strength

On the connected positive trailing-cover triple cycle at \(\gamma=1/3500\), one late observation of nearly unanimous selectors determines the native verifier for exponentially many sweeps, at **every original admissible \(a,J,K\)**. The observation can be made while the work and ternary colors are arbitrarily far from their equilibrium laws. Take \(12\mid L,\ N=L^2,\ n=N/2\) and run the original microscopic single-site heat bath from all zero. At a stopping time \(\sigma\ge17\) before a polynomial deadline suppose at most \(10^{-50}N\) selectors differ from \(b\).

* On the passive side \(b=0\), every visited raw word fails the verifier after \(\sigma+12\).
* On the active side \(b=1\), every visited raw word passes after \(\sigma+2+\lceil2700\log(8/\gamma)\rceil\).

Both conclusions run through \(\sigma+e^{cN}\) for some \(c(a,J,K)>0\). The joint probability of a qualifying observation and an exception is \(e^{-\Omega(N)}\), including for polynomially many stopping rules. At \(J\le10^{22}\) one can take \(c=a\gamma/100000\). The observation need only inspect selectors. How frequently either basin is reached on a typical zero-start run, or whether passage occurs earlier in a mixed configuration, remains open. [All-strength fixed observation window](the-native-report-after-a-nearly-unanimous-selector-observation.md) · [Two-layer path likelihood and strong-coupling result](confinement-after-a-late-selector-phase-entrance.md)

For \(J\ge10^{22}\) apply the strong-coupling proof with \(q=\gamma/18000000\). Its four sufficient bounds on \(J\) all hold at \(J=10^{22}\), using \(a>591500000\), and only improve as \(J\) grows. The allowed starting radius there exceeds \(10^{-50}\). Below assume \(3\le J\le10^{22}\). Write \(V_b\) for the total nonequality body loss with the selectors overwritten by \(b\) and every work bit retained. In particular \(V_1\) counts wrong gates plus false trailing rows. \(V_0\) counts raw ones, reward ones, gate ones and false trailing rows.

## Reaching small homogeneous work loss on the actual scan

Use \(z=10^{-45}\), \(T=200000,\ u=200\) and \(s=\lceil\sigma\rceil+T\). The all-strength strict-vote count and first-visit calculation give fewer than \(zN\) distinct dissenters from \(\sigma\) through \(s+u\), with exponentially high joint confidence. In the seed estimate, \(20[10^{-50}+(T+u+4)10^{-30}p+o(1)]<z\) since \(p<\tfrac12e^{-133/\gamma}\). In this interval the previous fixed-window proof gives the prescribed native outcomes after the two stated delays.

At every late unit grid interval the number of original raw, reward or gate rings at which any queried private row leaves the band \([-4a/25,-a/10]\) for the false-over-true exponent, or the Boolean uniform is within \((341/342)^{a/25}\) of either endpoint, is at most \(10^{-45}N\) except with exponentially small probability. Indeed a row band costs at most \(2e^{-a/8192}\) and a site reads at most thirteen possible rows. At the benchmark the resulting expectation per unit per site is below \(10^{-100}\). Use the sufficient exogenous private endpoint tests, bounded-dependence coloring and the Poisson second exponential moment exactly as in the native heat-bath estimate. All current grid intervals before \(s+u\) may be included simultaneously. [Exogenous row bands and literal raw and gate updates](native-loss-after-the-private-pin-reversal.md)

When \(b=1\), repeat the printed two-update trailing-cover repair with additive schedule tolerance \(\eta n\), \(\eta=10^{-24}\). Its success probability is at least \(\beta=1/450\) on each damaged group of at most six violations. Conditional bounded differences give at least \(\beta V_1/6-\eta n\) scheduled repairs per unit. Until the minority exceeds \(zN\), the raw or gate rate touching a wrong selector is at most \(4zN\). Its count is at most \(\eta n\) per interval with exponential confidence. The band/mark anomalies cost at most \(\eta n\) as well. Thus at every qualifying integer interval
\[
         V_1(j+1)\le (1-1/2700)V_1(j)+9\eta n .
\]
Between endpoints it can rise by at most \(6\eta n\). From \(V_1\le2n\) at \(\lceil\sigma\rceil\), this gives \(V_1<10^{-18}N\) throughout \([s,s+u]\). The proof of the scheduled repair permits any fixed positive additive tolerance. [Cover and gate schedules](native-loss-after-the-private-pin-reversal.md#a-sustained-active-population-suffices-for-native-passing)

When \(b=0\), a gate or reward at a passive host writes zero at every nonanomalous ring. Zero satisfies all its rows and one falsifies at least one. In \([s-160,s+u]\) the rate of gate or reward rings at active hosts is at most \(2zN\) before exit. With exponential confidence there are at most \(10^{-36}N\) such rings and at most \(360\cdot10^{-45}N\) anomalous rings. All but \(10^{-30}N\) gates and rewards have refreshed in the first eighty time units, by their independent clocks. Thus at most \(2\cdot10^{-30}N\) of them are one throughout \([s-80,s+u]\). For a raw site with passive pin, passive first-clause hosts and zero incident gates, only its pin changes on updating it, and zero is favored. The raw rate touching a required active host or a nonzero gate is at most \(4zN+6\cdot10^{-30}N<10^{-29}N\). With exponential confidence this gives at most \(10^{-25}N\) contacts in the final 280 units, and at most \(10^{-30}N\) raw sites miss a refresh in \([s-80,s]\). It follows that \(V_0<10^{-18}N\) throughout \([s,s+u]\). These clock bounds are uniform over the possible integer windows and use stopped predictable intensities when a population condition is needed.

## A stationary boundary for either wrong native report

At the restart \(s\) retain the whole observed Boolean word \(w\). Its actual isolated loss is at most
\[
                [\,10^{-18}+(8J+5)z\,]N<2\cdot10^{-18}N.
\]
Let \(E\) be the union of the selector shell at \(\lceil N/600\rceil\) dissenters and the event that the selector majority is \(b\) with the wrong native verifier result for that label. The shell costs at least \((2/5)J N/600\) in equality losses. In the majority event, for the dissenting set \(D\), the actual total loss satisfies
\[
               V\ \ge\ V_b + (Jh_{\rm exp}-5)|D|\ \ge\ V_b .
\]
The first inequality restores all minority selectors to \(b\) at fixed work, paying for at most five changed work rows per vertex. The second uses the original compiler condition. If \(b=1\) and the verifier fails, \(V_1\ge f\ge\gamma N/4\). If \(b=0\) and it passes, the raw ones must cover more than \((1-\gamma/2)n\) triples, so \(V_0\) is at least the number of raw ones and exceeds \(n/4\). All words of \(E\) therefore cost at least \(\gamma N/4\). The full bridge distortion is at most \(1.01^N\) and the Boolean word count is \(2^{3N}\). With \(a\gamma>169000\) this gives
\[
       \frac{\Pi(E)}{\Pi(\mathrm{Boolean}=w)}
       \le (1.01\cdot8)^N
            \exp[-(a/2560)(\gamma/4-2\cdot10^{-18})N]
       \le \exp[-a\gamma N/15000].                                     \tag{1}
\]
Only raw and selector rings can enter or leave \(E\). Under the chain started at the conditional thermal color law given \(w\), the chance of visiting \(E\) by elapsed time \(t\) is at most \((1+2Nt)\) times (1). [Physical sector comparisons](interior-selector-marginal.md)

## Paying for the actual work writes

Couple the actual colors to the conditional thermal color configuration at \(s\) using the previously proved change of path law. Share all Boolean outcomes. Price the actual law \(R\) relative to the law \(P\) in which the thermal color layer supplies the Boolean conditional. Start the thermal layer with its sixteen-unit equilibrium color prehistory. Its work and equality bundles have the same band \([-0.16m,-0.1m]\), with \(m=a\) or \(aJ\), except on an exogenous event of probability at most \(2e^{-m/8192}\) per prescribed bundle. At every time the probability of final field marks at both endpoints in the last sixteen units exceeds \(0.9875\). The two envelope means are then bounded by \(1-17(0.9875)/15\) above and \(-1+13(0.9875)/15\) below, leaving a \(1/64\) Hoeffding margin. Except with exponentially small probability the entire thermal layer incurs at most \(10^{-42}N\) Boolean rings with a failed bundle in the interval of length \(u\). This estimate permits arbitrary shared Boolean choices. [Fresh envelopes from arbitrary initial trits](selector-occupation-in-the-joint-scan.md)

A nonselector Boolean ring is called clean if all selectors in its incident work rows have label \(b\) and all those rows are currently satisfied at template \(b\). At most \(15zN+3V_b<4\cdot10^{-18}N\) sites are unclean. Until either bound is lost there are at most \(2\cdot10^{-15}N\) unclean rings through \(u=200\), with exponential confidence. At a clean ring the alternative bit either keeps every truth status or makes at least one row false. In the first case the two write probabilities are identically fair in both layers. In the second the thermal layer assigns the incumbent probability at least \(1-(341/342)^{a/10}\) on good bundles, and the actual layer keeps the incumbent except at the counted original anomalies. This argument includes free reward bits on the active side. It accounts for the extensive number of legal moves of the active work.

At a regular selector away from the probe with all eight neighbors equal to \(b\), good thermal bundles favor \(b\) by a base-\(342/341\) exponent at least \(0.8aJ-0.8a\ge aJ/2\). Each incident equality improvement gains at least \(0.1aJ\); even five work changes cost at most \(0.8a\) in total. An actual opposite write is an original strict-vote exception. The number of rings adjacent to dissent or at irregular or probe sites is at most \(20uzN\) with the same confidence. Thus fewer than \(6\cdot10^{-42}N\) selector rings need the arbitrary-color log-likelihood bound \(aJ\), including the thermal band failures. For work rings the arbitrary bound is \(a\). At most \(6uN\) Boolean rings occur with exponential confidence. Together with the small costs on clean correct writes, the whole prefix costs less than \(a\gamma N/10^7\) in log likelihood, using \(J\le10^{22}\).

For every later time use the weighted discrepancy/read supermartingale, with the same \(u=200\). Its bound is
\[
                \mathbb E e^{yH(\infty)/4}\le
                         \exp(300y aJN e^{-0.9u}).
\]
Here \(H\) counts discrepant endpoint reads, \(y>0\) is a fixed constant at these strengths, and \(300J e^{-180}<\gamma/10^9\). Except with probability \(e^{-\Omega(N)}\), \(H(\infty)<a\gamma N/10^6\). The late log likelihood is at most \(2\log(342/341) H(\infty)\). Hence the full log likelihood is bounded by \(a\gamma N/10^6\) outside the priced exceptions. [Path likelihood identity and weighted supermartingale](confinement-after-a-late-selector-phase-entrance.md)

Apply (1) at \(t=\exp(a\gamma N/100000)\) and multiply by the likelihood bound. The actual trajectory cannot escape the selector neighborhood without visiting the shell, and cannot give a wrong native report inside it without visiting \(E\). The stored word at \(s\) already has the correct native report. This proves the assertion from \(s\) onward. The fixed-interval calculation supplied it from the stated reporting delays to \(s\). Original cold anomalies and early minority control are joint events on the original path. The comparison's new trit and clock bounds are conditional on the stopped past. Thus no equilibrium assumption on the observed work or colors enters the result.

For any polynomial number of discrete scans, an observed return after \(18S\) updates to this passive neighborhood followed by a wait of \(24S\) updates now excludes every later native pass through a polynomial horizon with exponential confidence, where \(S\) counts microscopic sites. Independent Poisson timing gives this transfer with the stated slack. A proposal constrained to report from these eligible states, with raw zero fallback and any completion preserving the selected word, consequently has exponential full reverse second moment at every original benchmark strength. Its physical target gives passing mass at least \(1-0.55^N\). This bound leaves unrestricted reports before such a return open. [Full target mass](completing-raw-words-on-the-full-spin-reduction.md)

The checker evaluates the homogeneous work loss on 8,320 printed words, with 69,598 clean fair updates and 67,340 clean updates whose alternative falsifies a row. It also verifies 1,440 work and cut comparisons on the actual selector graph and fourteen extremal rate and timing budgets. [Checker](../experiments/both_selector_basins_at_original_strengths.py)

    python3 -Bu experiments/both_selector_basins_at_original_strengths.py
