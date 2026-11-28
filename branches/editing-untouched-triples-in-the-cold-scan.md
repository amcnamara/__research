# Editing a cold raw word before physical completion

Take the positive consecutive-triple cycle from microscopic zero at the original fixed strengths, with \(3\mid n\). The body penalty is \(\lambda=(5118/5120)^a\). A proposal may inspect \(R\) honest heat-bath runs through time \(T\), choose one visited raw word, edit up to \(r\) raw bits using everything it saw, and complete the other physical variables by any rule. The runs may be coupled. At the published deadline \(T_0=\tfrac13\log(1/(128\lambda))\), every legal layout and all sufficiently large \(n\) satisfy
\[
 r\le98\lambda n\quad\Longrightarrow\quad
 C(\pi,Q)\ \ge\ \frac{e^{\lambda n/1024}}{4R}
\]
in continuous sweeps. For the discrete uniform scan through \(\lfloor T_0 S\rfloor\) updates the denominator is \(8R\), where \(S\) counts microscopic sites. These bounds also hold at earlier deadlines. They extend the loss obstruction to a positive density of arbitrary edits. [Thermal loss on the connected physical target](thermal-clause-loss-on-the-positive-cycle.md)

## The exact repair cost of a silent record

At fixed \(T>0\) call a raw site silent if its rate-one clock has never rung. Write \(u=e^{-T}\). The silent indicators are independent Bernoulli variables of parameter \(u\). Every triple of silent sites is false throughout the run. Given this record, set every other site to one for free. Let \(M_r\) be the minimum number of remaining false triples after setting at most \(r\) silent sites to one. Every actual returned word made with that budget has at least \(M_r\) failures. This includes adaptive choices of the time, the sites and the new values on the selected run.

A maximal run of \(\ell\) silent sites has \(j=(\ell-2)_+\) triple starts. One edit covers at most three starts. The first three starts have a common site, as do each successive group of three and the final group of one or two. Choosing one site for each group attains these gains. Thus the run contributes \(\lfloor j/3\rfloor\) available gains of size three and one gain of size \(j\bmod3\) if that residue is nonzero. Cut the cycle at any nonsilent site to obtain these runs. If the entire cycle is silent, use \(j=n\) once and group its cyclic starts in the same way. Each group has a common site, and for disjoint groups of three the chosen sites are distinct.

Let \(B_i\) be the number of gains of size \(i\), let \(F=B_1+2B_2+3B_3\), and let \(H=B_1+B_2+B_3\). Take the largest \(r\) gains first, choosing full groups before the remainder of each run. The exact optimum is
\[
                 M_r=\max\{F-3r,\ F-B_3-2r,\ H-r,\ 0\}.
\]
In particular \(H\) is the least edit budget that clears every forced triple.

For an exact finite mean, each nonsilent site followed by at least \(3k\) silent sites contributes one unit to \(H\) for every such \(k\ge1\). Adding the all-silent case gives \(\mathbb EH=n(1-u)\sum_{k\ge1:\,3k<n}u^{3k}+u^n\lceil n/3\rceil\). For \(0<u<1\) let \(d=1+u+u^2\). A run of fixed length \(\ell\ge1\) has limiting density \((1-u)^2u^\ell\). Summing its gains gives
\[
     b_3=\frac{u^5}{d},\qquad b_2=\frac{(1-u)u^4}{d},\qquad
     b_1=\frac{(1-u)u^3}{d},\qquad h=b_1+b_2+b_3=\frac{u^3}{d}.
\]
For example the \(k\)th gain of size three exists in any run of length at least \(3k+2\). A gain of size one occurs at lengths \(3,6,9,\ldots\), and a gain of size two at lengths \(4,7,10,\ldots\). The weighted sum \(b_1+2b_2+3b_3=u^3\) recovers the total silent-triple density.

Uniformly over budgets \(0\le r\le n\), the residual density \(M_r/n\) is within any fixed \(\varepsilon>0\) of
\[
              \Phi_u(r/n)=\max\{u^3-3r/n,\ u^3-b_3-2r/n,\ h-r/n,\ 0\}
\]
except with probability \(e^{-\Omega_{\varepsilon,T}(n)}\). To see convergence of expectations, first truncate the run lengths at a fixed cutoff. Each retained pattern frequency converges in mean square by finite-range dependence. The expected omitted gain density is bounded by a constant times \(\sum_{\ell>L}\ell u^\ell\), plus a vanishing contribution from the all-silent and single-nonsilent cycles. Taking \(L\) to infinity gives \(B_i/n\to b_i\) in mean absolute deviation. The finite maximum formula bounds the error in the means uniformly in \(r\). Changing one silence bit changes the loss for any fixed edit mask by at most three, so it changes the minimum by at most three. Bounded differences and a union over the \(n+1\) budgets give the stated confidence. Likewise \(H\) changes by at most one, since editing a newly silent site covers every newly forced triple. Its density concentrates exponentially about \(h\).

Consequently the critical edit density for reducing the forced loss to a specified density \(\eta\ge0\) is
\[
   \delta_*(u,\eta)=\max\{0,(u^3-\eta)/3,(u^3-b_3-\eta)/2,\ h-\eta\}.
\]
At a fixed density strictly below it, the residual exceeds \(\eta n\) with exponentially high probability. Strictly above it the optimistic completion attains loss at most \(\eta n\) with the same confidence. At \(\eta=0\) this last assertion uses concentration of \(H\). The achieving edits certify exactly what can be repaired from the silent-site record when the refreshed sites are free.

## Transfer to the thermal target

The published marked-repair bound gives \(\mathbb E_1 2^f\le(1+16\lambda)^n\) in the homogeneous active sector. Passing to the full target costs a factor at most \((1+2\lambda)^N\) in the active-majority tail and an additive \(0.55^N\) for the passive majority. Since \(N\le41n/20\) eventually, Markov's inequality gives
\[
   \pi(f\ge29\lambda n)\le 0.55^N+
               \exp[-(29\log2-20.1)\lambda n],\qquad 29\log2>20.1 .
\]
The target therefore gives \(E=\{f<29\lambda n\}\) probability above \(1/2\) for large \(n\). For fixed \(T\) and \(\delta\) with \(\Phi_{e^{-T}}(\delta)>29\lambda\), a returned word using at most \(\delta n\) edits has \(Q(E)\le R e^{-\Omega(n)}\). Projecting onto this event gives \(C(\pi,Q)\ge\pi(E)^2/Q(E)\) for any physical completion. For unedited words this covers every fixed \(T<\tfrac13\log(1/(29\lambda))\). [Marked repair and selector comparison](thermal-clause-loss-on-the-positive-cycle.md#upper-tail-from-repairing-specified-clauses)

At \(T=T_0\) we have \(u^3=128\lambda\) and \(u<2^{-20}\) by the original compiler inequality \(\lambda\le2^{-96/\gamma}\), \(0<\gamma\le1/2\). Here \(b_1>29\lambda\), so \(\delta_*(u,29\lambda)=128\lambda/(1+u+u^2)-29\lambda\). The forced triples at this time are usually isolated. A quantitative exponent follows by dividing the raw cycle into \(\lfloor n/b\rfloor\) disjoint blocks of \(b=1024\) sites and keeping at most one silent triple wholly inside each block. Distinct triples in one block involve at least four sites. Bonferroni's inequality gives the block success probability at least
\[
         (b-2)u^3-\binom{b-2}{2}u^4 .
\]
The independent block success count has mean at least \(127.5\lambda n\) for large \(n\), using the strict bound obtained by substituting \(u\le2^{-20}\) and \(u^3=128\lambda\). Its probability of falling below \(127\lambda n\) is at most \(e^{-\lambda n/1020}\le e^{-\lambda n/1024}\) by the multiplicative binomial lower-tail bound. Each edited site hits at most one of the retained triples. On the complementary event, \(98\lambda n\) edits therefore leave at least \(29\lambda n\) failures. A union bound over runs and projection onto \(E\) give the advertised moment bound.

For discrete time, couple all step budgets to one infinite sequence of independent uniform site choices. The event \(M_r<\eta n\), and the event of a shortage of successful blocks, are increasing in the number of updates. At time \(T\) this count is Poisson with mean \(TS\), independent of the chosen sites. For \(k=\lfloor TS\rfloor\), \(\Pr(\operatorname{Pois}(TS)\ge k)\ge1/2\). At integer mean \(k\ge1\), the mass at \(k+i\) dominates that at \(k-1-i\) for \(0\le i<k\) because their ratio has denominator \(k\prod_{j=1}^i(k^2-j^2)\) and numerator \(k^{2i+1}\). Increasing the mean preserves the inequality for the upper tail. Thus each small-loss probability at step \(k\) is at most twice the continuous bound, giving denominator \(8R\). The limiting repair curve in both directions also transfers to this discrete deadline. Conditioning on exactly \(k\) costs at most \(8(\sqrt{TS}+1)\) by the Poisson mode estimate, which preserves exponential concentration.

Finally, the original strengths give \(T_0\ge(185/3)\log2>42\) sweeps. The physical cost bound with edits therefore holds throughout the late intervals in which the actual cold trajectory already has more than \(n/20\) active-selector time. This applies for every allowed fixed \(\gamma\). How often the trajectory meets the larger native passing tolerance \(\gamma n/2\) later remains open. [Attained occupation windows](selector-occupation-in-the-joint-scan.md#when-the-cold-scan-meets-the-necessary-occupation-level) · [Finite repair checks](../experiments/editing_untouched_triples.py)
