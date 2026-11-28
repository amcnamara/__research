# Thermal clause losses and the microscopic cold-start word

On the positive cycle of \(n\) consecutive triples, write \(f(x)\) for the number of false source clauses and \(\lambda=(5118/5120)^a\) for the physical body penalty. Use \(3\mid n\), the original fixed strengths, and any legal first literals, selector placement and order of the connected ternary ring. At equilibrium, for all sufficiently large \(n\),
\[
           2^{-17}\lambda n\ \le f(X)<64\lambda n
\]
with probability \(1-e^{-\Omega(\lambda n)}\). The constants in this interval do not grow with the strength. Both inequalities concern the full physical target \(\pi\). [Compiler and minority comparison](interior-selector-marginal.md)

From microscopic zero, take **any visited raw word** by time \(T\), allowing inspection of the entire path and arbitrary completion of its other variables. For fixed \(0<T\le \tfrac13\log(1/(128\lambda))\), its full reverse second moment satisfies
\[
                  C=\sum_z\frac{\pi(z)^2}{Q(z)}
                    \ \ge\ \frac1{12}\exp(ne^{-3T}/24)
\]
for all sufficiently large \(n\), in continuous sweeps. In the discrete scan the same bound holds up to a factor \(8(\sqrt{TS}+1)\), where \(S\) counts microscopic sites. Trying polynomially many honest trajectories costs at most their number in either lower bound. The zero-start raw process also remains exponentially far from the *passive* equilibrium raw population between \(2/5\) and \(\log(1/(256\lambda))\) continuous sweeps. The original native acceptance test uses the larger threshold \(\gamma n/2\); its longer-time probability remains open.

## Upper tail from repairing specified clauses

After summing the ternaries, the weight of each Boolean word is proportional to \(\lambda^V U\), where \(V\) is its number of body violations. Changing \(d\) private controls changes \(U\) by a factor at most \(\rho^{2d}\) in either direction. The original constants give \(\rho^{2D_1}\le2\), \(D_1=a(5+2J\Delta)+1\), with \(\Delta=8\). We use \(N=\lceil\sqrt{2n}\rceil^2\le41n/20\) for all large \(n\). At fixed nonselector Boolean word, the integrated weight of a minority set \(M\) relative to the homogeneous selector word of its majority is at most \(\zeta^{|M|}\), \(\zeta\le2\lambda\). This comparison includes the read-only probe. [Local bridge ratio and phase probabilities](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

First make every selector active. For a given set of \(r\) false native clauses, each contains one site of \(L_0=\{i:i=0\bmod3\}\). Set the \(k\le r\) distinct such sites to one. At each of the \(3k\) incident clauses, set its private gate to one minus its new first raw bit. Every incident clause now has a true literal, a correct gate and a true trailing row, including when the edited site appears first. Other bodies retain their values. Each originally false clause had at least one violation at either gate setting, so \(V\) falls by at least \(r\). Each repaired clause had at most two false rows and now has none. At most \(6ak\) private controls change, giving a bridge price at most \(2^k\). The specified set determines the edited sites, their former zeros and all affected clause indices. Only their \(3k\) old gate bits need recording for inversion. If \(P_1\) denotes the homogeneous active law,
\[
              P_1(\text{every specified clause is false})
                       \le 16^k\lambda^r\le(16\lambda)^r .
\]
In particular \(\mathbb E_1 2^f\le(1+16\lambda)^n\), by expansion over all subsets of false clauses.

Summing minority sets at fixed nonselector word costs at most \((1+\zeta)^N\). The active-sector normalizer is at least the homogeneous one, and the passive majority has physical probability below \(0.55^N\) on this satisfiable source. For every real \(m\ge64\lambda n\),
\[
                  \pi(f\ge m)\le0.55^N+2^{-m/2},
\]
since \(16\lambda n+\zeta N\le20.1\lambda n<(m/2)\log2\).

## A matching lower scale in the connected target

Use \(\lfloor n/7\rfloor\) patches, each with five successive raw sites starting at \(7j\), and the seven clause gates that can read one of those sites. The raw sets are disjoint, as are the gate sets including at the wrap. Call a patch available for fixed selectors if its five pin hosts and seven gate hosts are active. Under active majority, the probability of more than \(n/64\) inactive selectors is at most \(2^{-n/64}(1+2\zeta)^N\le2^{-n/128}\) for large \(n\), by summing at fixed nonselector word against the homogeneous weight. One inactive host spoils at most one patch. Except on that event at least \(n/8\) patches are available.

In an available patch freeze the entire exterior Boolean word. Plant the raw word \(10001\) and set its seven gates correctly for their respective first literals. Exactly one touched clause is false. Both boundary ones satisfy every clause straddling the patch, whatever the exterior raw values. All affected raw pins stay true. The planted body has at most one more violation than *any* of the \(2^{12}\) local fillings. At most fifteen body-row statuses differ, since the old fillings can fail at most two rows per touched clause. Thus \(15a\le D_1\) gives a bridge price of at most two. The conditional probability of the planted raw pattern is at least \(\lambda/8192\) for every exterior. This proof first integrates the full ring; it does not require pinning or approximating its ternary states.

Expose the raw patterns on the available patches one at a time. The same conditional floor holds at every prefix by averaging. Their number of planted patterns therefore dominates a binomial with at least \(n/8\) trials and success probability \(\lambda/8192\). Distinct patterns contribute distinct false clauses. A half-mean lower tail, the preceding minority bound and the exponentially small passive probability prove the lower endpoint, with failure probability at most \(e^{-\lambda n/524288}+2^{-n/128}+0.55^N\), allowing integral rounding at \(n/8\).

For an isolated active check, the gate sum for one false clause is \(2\lambda\); at any satisfied clause it is either \(1+\lambda\) or \(1+\lambda^2\). At fixed \(n\), the derivative of \(\mathbb E_1^{\rm iso} f/n\) at \(\lambda=0\) is twice the number of words with exactly one false clause divided by \(n\) times the number of satisfying words. It is independent of the first literals. To compute its large-cycle limit, count raw words by the transfer matrix
\[
 M(z)=\begin{pmatrix}1&1&0\\1&0&1\\1&0&z\end{pmatrix},
 \qquad \sum_x z^{f(x)}=\operatorname{tr} M(z)^n .
\]
The state records zero-run length capped at two. The simple Perron root near zero solves \((r-z)(r^2-r-1)=1\); the smaller eigenvalues have strictly smaller modulus there. Differentiating the finite trace and taking \(n\) large gives \(2/[r^2(3r^2-2r-1)]\) at the positive tribonacci root \(r\). This derivative is an isolated-sector control. The finite-\(K\) physical estimate above uses local changes of actual private controls.

## Consequences along the full cold trajectory

Through time \(T\) any triple whose three raw clocks have stayed silent remains false from the all-zero start. Put \(p=e^{-3T}\). For each of the three residue classes of clause indices, the silent triples have the binomial law with \(n/3\) trials and probability \(p\). Thus with probability at least \(1-3e^{-pn/24}\), every visited word has at least \(pn/2\) false clauses. This statement is simultaneous in the choice of the returned time. At \(p\ge128\lambda\), the target event \(E=\{f<pn/2\}\) has probability at least \(1-0.55^N-2^{-pn/4}>1/2\) eventually. Cauchy–Schwarz gives \(C\ge\pi(E)^2/Q(E)\). A union bound allows a choice among multiple trajectories, even when their individual honest laws are coupled.

For the discrete deadline \(\lfloor TS\rfloor\), condition the Poisson construction on exactly that number of clock rings at time \(T\). The ordered sites then follow the uniform scan. This count is a mode of the Poisson distribution; its probability is at least \(1/[8(\sqrt{TS}+1)]\) by Chebyshev on the interval within two standard deviations of the mean. This proves the stated discrete factor. The compiler gives \(\lambda\le 2^{-96/\gamma}\), so the continuous budget for the physical obstruction includes \((32/\gamma-7/3)\log2\) sweeps.

For passive equilibrium, fix all selectors at zero and compare a nonselector Boolean word of weight \(h\) to zero. Each nonzero raw, gate or reward contributes its own violated pin, guard or reward row. At most \(13ah\) private controls change, since even a raw occurring first three times has only thirteen potentially changed rows. Consequently the weight ratio is at most \((2\lambda)^h\). Summing selector minorities and using the mass of the all-zero word in the passive denominator gives
\[
     \mathbb E_{\rm passive}2^{|X|}
      \le(1+\zeta)^N(1+4\lambda)^n(1+2\lambda)^{n+N}
      \le e^{14.2\lambda n}.
\]
In particular \(\Pr_{\rm passive}(|X|\ge m)\le2^{-m/2}\) for \(m\ge48\lambda n\).

On every layout the cold scan has more than \(0.14n\) raw ones at \(2/5\) sweeps with exponentially high probability. Conditional on that history, the ones whose raw clocks remain silent through any fixed \(T\ge2/5\) survive simultaneously throughout the interval, independently with probability \(\exp(2/5-T)\). As \(0.14e^{2/5}>1/5\), a binomial lower tail gives \(|X(t)|>e^{-T}n/5\) at every \(t\in[2/5,T]\) except with probability \(e^{-\Omega_T(n)}\). For \(T\le\log(1/(256\lambda))\) this exceeds the passive threshold. A raw law dominated pointwise by \(e^{o(n)}\) times the passive equilibrium law assigns exponentially small probability to this simultaneous survivors' weight range. In particular a choice of return time after the early excursion cannot produce a warm passive raw law in that interval. [Initial population of ones](cold-joint-scan-on-the-positive-triple-cycle.md#a-local-clock-event-that-forces-a-raw-one) · [Actual selector excursion](selector-votes-through-the-cold-pin-reversal.md) · [Exact checker](../experiments/thermal_losses_on_the_positive_cycle.py)
