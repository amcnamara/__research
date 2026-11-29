# Growing groups of cutoff candidates on the thermal Fano cycle

On the two stitched 1,024-repeat Fano printers, grouping four adjacent source blocks gives the following full microscopic second moments. The limit is for even \(m\), activity \(2^{-256}\), budget \(B=\lfloor mb_*-u\rfloor\), and \(\sqrt m\ll u\ll m\). Logs are natural. Here \(b_*=21/16-\bar f\) is the exact edit threshold for ordered local cutoffs, defined below. The sampler draws one complete candidate, applies the budget to the seven source bits per block and fills every private variable conditional on its reported source. [Physical endpoint](the-exact-edit-threshold-for-local-fano-cutoffs.md)

| Printer | Prior two-block \(\lim (m/u^2)\log C\) | Four-block \(\lim (m/u^2)\log C\) |
|---|---:|---:|
| Bare | \((.96610574,.96610575)\) | \((.96605428,.96605430)\) |
| Decorated | \((.95690440,.95690441)\) | \((.95684751,.95684754)\) |

Every further doubling gives a strict improvement on both printers. Even unrestricted grouping and a choice among \(R\) candidates pay a coefficient strictly above the earlier variance-corrected lower bound. The improvement in the lower bound is greater than \(2^{-31098}\) bare and \(2^{-34779}\) decorated. The best achievable coefficient within the remaining interval is open. Both families themselves admit an exact physical generator. These bounds price the ordered-cutoff candidate and its edit allowance. [Two-block construction](pairing-fano-blocks-at-the-moderate-edit-budget.md) · [Earlier converse](finite-edit-deficits-on-the-positive-thermal-fano-cycle.md)

## A strict lower bound for any number of grouped blocks

Put \(D=\{29,39,58,78,83,105,116\}\), \(d(x)=d_H(x,D)\), \(Z=\{x:|x|\le d(x)\}\) and \(f(x)=\min(d(x),|x|-2/3)\). Write \(P\) for the full thermal law, \(p_Z\) for the stationary probability of \(Z\), \(v_P\) for the limiting variance per site of the sum of \(f\), and \(C=\sum P^2/Q\) for the full returned proposal \(Q\). In particular \(\bar f\) is the stationary mean of \(f\). Since \(d\) and \(|x|\) are integral,
\[
 f_\delta(x)=\min(d(x),|x|-2/3+\delta)=f(x)+\delta 1_Z(x),\qquad |\delta|<1/3.
\]
Both functions in the minimum are 1-Lipschitz, so every \(f_\delta\) obeys the same hard edit constraint.

Exhaust all 2,835 elementary cutoffs of the seven-bit printed score. Every mean of \(f\) is at least \(\mu=21/16\). On the 84 nonuniform minimizers \(X\), the variance is \(a=135/256\) and \(\Pr(X\in Z)=0\). On the 357 uniform minimizers the variance is \(\tilde a=325/768\) and the probability is \(d_0=36/128=9/32\). There is a strictly positive mean gap on the remaining finite set. A decreasing profile is a mixture of the elementary cutoffs. For fixed \(c\), writing \(L(2s)\) for the largest cutoff expectation of \(\exp(-2s f_{cs}(X))\), one gets
\[
 \log L(2s)=-2s\mu+2s^2\max(a,\tilde a-cd_0)+O(s^3).
\]
The physical two-state positive trace has
\[
 \log E_P e^{-s\sum f_{cs}(Y)}
 = m[-s\bar f+s^2(v_P/2-cp_Z)+O(s^3)]+O(q^m),\qquad q<1 .
\]
This is the two-variable Taylor expansion of the log Perron root with arguments \((-s,-cs^2)\). [Stationary transfer and variance bound](finite-edit-deficits-on-the-positive-thermal-fano-cycle.md)

For each reported source, its test weight with exponent \(-2s\) is at most \(e^{2sB}\) times the sum of these weights on the \(R\) candidates. Successive conditioning at each legal cutoff bounds its expectation by \(R e^{2sB}L(2s)^m\). Cauchy–Schwarz applied to the full laws bounds the squared physical mean with exponent \(-s\) by \(C\) times this expectation. Set
\[
 c=-(a-\tilde a)/d_0=-10/27,\qquad T=2a-v_P-(20/27)p_Z.
\]
Here \(p_Z\le 2^{-20000}\) and \(0\le v_P\le40\,2^{-20000}\) from the registered transfer. Taking \(s=u/(mT)\) gives
\[
 \liminf_{m\to\infty}\frac m{u^2}\log(RC)\ \ge\ T^{-1}.
\]
It holds for adaptive histories and growing group sizes. Within the entire family \(f_{cs}\), this choice maximizes the lower bound since \(2\max(a,\tilde a-cd_0)+2cp_Z-v_P\) decreases up to the tie and increases afterward. The strict inequalities \(0<p_Z<d_0\) use positivity of the printed thermal activities. The gain above \(1/(2a-v_P)\) is at least \((20/27)\Pr_P(Y=0)/(2a)^2\), since \(0\in Z\). The checker encloses this last quantity by evaluating the zero insertion before rescaling. Thus even the infimum over arbitrarily large groups is strictly above \(128/135\). [Thermal densities](the-signed-distance-budget-on-the-stitched-fano-source.md)

## Joining two groups at fixed seams

Use the two-block joint from the earlier construction in reverse order. The seam bit of a label is \(a(y)=(y\mathbin{\gg}2)\mathbin{\&}1\). For group length \(r\), let \(J_L,J_R\) denote the old joint probabilities in the left and right groups given their respective right seams \(c=a(Y_{R,1})\), \(b\), the first seam of the ring, and their positions. Before the join the joint law is \(J_LJ_R\). Given the target, write \(d_L=d_H(X_L,Y_L)\), \(H_L=E[d_L\mid Y_L,c]\), \(V_L=\operatorname{Var}(d_L\mid Y_L,c)\), and likewise for the right group. Normal sites have distance at most 3 each. All positive atoms are tight, with total distance equal to the sum of \(f(X)-f(Y)\).

Pick a signed array \(l_R=l_b(Y_R,X_R)\) with \(|l_R|\le J_R\). At fixed \(b,X_R,c,\sum_{j\in R}f(Y_j)\), its sum over \(Y_R\) must vanish. Assign the new joint mass
\[
 J_L\,[J_R-\epsilon(d_L-H_L)l_R],\qquad 3r\epsilon<1 .
\]
It is positive everywhere the original joint was positive. Averaging over the left candidate at fixed targets preserves the full target marginal. Summing over right targets at the specified fixed data preserves the joint of both candidates, left target, intermediate seam and right target sum of \(f\). By tightness, total edits and the two outer seams retain their joint law. For a forward implementation, generate the old joint, retain those data, then resample the right target conditional on them. Future cutoffs to the left use the retained leftmost seam. Induction realizes the same complete legal candidate, including its original conditional choices made using temporary target values. The four initial positions use independent uniform candidates. Smaller even remainders use the largest available dyadic groups.

For sampling, draw the exact complete target first. Given its labels take independent old left and right posterior candidates, and an independent second left posterior with cost \(d'_L\). Accept the first two candidates with probability
\[
 \frac{1-\epsilon(d_L-d'_L)l_R/J_R}{1+3r\epsilon}.
\]
Integration over the second left draw gives the new conditional joint after normalization. The exact acceptance probability averaged over one attempt is \(1/(1+3r\epsilon)\) for every target. Inactive targets take the original product directly. Only auxiliary posterior draws repeat. The procedure outputs one admissible candidate. The acceptance race uses directed enclosures of the original positive two-site atoms. [Constructor](../experiments/growing_cutoff_transports_on_the_fano_cycle.py)

Set \(p_R=\sum_{X_R}J_R\) and \(k_R=\sum_{X_R}l_R\), for each target word and right seam. The conditional mean changes by
\[
 H_{2r}-(H_L+H_R)=-\epsilon V_L k_R/p_R .
\]
In computing this first moment the term containing \(d_R\) vanishes on averaging \(d_L-H_L\) over \(X_L\). A bar on \(V\) or \(V^2\) denotes its stationary expectation over a left target group given incoming seam \(c\). Write \(\pi_b\) for the stationary seam probability. Per site, the change in the asymptotic variance of the conditional mean is
\[
 \Delta_{2r}=\frac1{2r}\sum_b\pi_b\sum_{Y_R}
 \left[-2\epsilon\overline V(c)H_R k_R
       +\epsilon^2\overline{V^2}(c) k_R^2/p_R\right].
\]
Indeed the seam transition over the larger groups is the original \(K^{2r}\). The same Poisson compensator telescopes across both old groups. The conditional expectation of the new mean change is zero given \(b\), because the signed weights balance within each \(c\). On squaring the compensated increment, the terms involving \(H_L\), a constant, or either outer seam's compensator vanish by this same balance after summing over right targets. Only the displayed cross term with \(H_R\) remains. Since total cost jointly with the two outer seams is preserved, its asymptotic variance at fixed grouping stays fixed. The change in the mean conditional variance per site is consequently \(-\Delta_{2r}\). If \(c_r\) is the actual moderate coefficient, the calculation below gives \(c_{2r}^{-1}=c_r^{-1}-4\Delta_{2r}\).

## Integer capacities on four blocks

For \(r=2\) take \(\epsilon=1/128\). Use the previously certified one-site integer floors \(n_{b,z,v}\) in units \(1/S\), \(S=2^{24}\), for preferred label \(z\) and candidate \(v\). For fixed \(b\), write a right atom as \((l,z,u,v)\), with targets and candidates in left-to-right order. In units \(1/(96S^2)\) it has the integer floor
\[
 96\,n_{b,z,v}n_{a(z),l,u}+\text{signed two-block adjustment at this atom}.
\]
All floors are nonnegative. They hold at every normal prefix on the ring and both anchor bits. For each \(b,a(l),u,v\), sort the preferred target pairs by the old conditional mean at the midpoint of the certified prefix-ratio interval on the preferred model, including its two-block correction. Break ties by target labels. Pair equal available capacities at the two extremes while the nominal mean gap exceeds \(1/256\). Give the high side positive sign and the low side negative. Thus the signed mass has zero sum in each group and satisfies the entrywise capacity bound. All targets used have the same right sum of \(f\), namely zero. [Prior capacity proof and interpolation](pairing-fano-blocks-at-the-moderate-edit-budget.md)

To certify the change in variance, evaluate the full physical \(\Delta_4\) at its stationary prefix ratio by directed rational intervals. For each preferred left target pair form the first two moments of the exact perturbed two-site distance histogram. Its contribution to \(\overline V,\overline{V^2}\) is weighted by the physical target probability. The omitted targets have probability at most \(2\cdot2^{-20000}\), \(V\le9\), and are covered by \(2^{-60}\) outward slack in each upper endpoint. The signed array on the right uses only preferred pairs. The per-site changes are in \((-1.378232,-1.378231)10^{-5}\) bare and \((-1.553038,-1.553036)10^{-5}\) decorated, proving the four-block coefficients in the table.

## A strict improvement at every further doubling

For \(r=2^j\ge4\) set \(\epsilon=2^{-j-12}/(3r)^2\). At the following fixed seam use these two rightmost target pairs and the indicated common rightmost candidate.

| Printer | \(b\) | Lower-mean target | Higher-mean target | Candidate |
|---|---:|---:|---:|---:|
| Bare | 0 | \((83,58)\) | \((58,116)\) | \((123,127)\) |
| Decorated | 1 | \((58,58)\) | \((105,58)\) | \((127,126)\) |

For both targets, fill the preceding \(r-2\) positions of the right group with label 1. This is an imperfect word and is deterministically decoded to itself in the posterior. Inductively the posterior on either special word consists of this fixed padding and the original two-site posterior. At each join on the path to the terminal pair the entire left child is padding with zero cost, so its centering term vanishes. The rest of the padding also costs zero. Consequently the two terminal pair means determine the complete right mean gap. Across the full interval of prefix ratios the gap exceeds \(0.1552\) bare and \(0.1167\) decorated. Both terminal targets have the same left seam, so the conditional target probability of the padding is identical at the two terminal pairs. The sums of \(f\) agree on the two right words.

Give the two special atoms opposite signed weights of magnitude \(z>0\). Use for \(z\) the common conditional padding probability times the smaller of the two terminal pair floors. It is positive for both ring anchors at every normal prefix, and \(|l_R|/J_R\le1\). For the posterior coin the padding probability cancels, leaving a ratio of the fixed floor to the true terminal pair joint. Each floor exceeds \(1/200000\), so no numerical operation needs precision proportional to the reciprocal of the rare padding mass. Outside these two atoms set \(l_R=0\). For the affected seam the negative linear term in \(2r\Delta_{2r}\) is \(-2\pi_b\epsilon\overline V(c)z(H_{\rm hi}-H_{\rm lo})\). The positive quadratic term is at most \(2\pi_b\epsilon^2(3r)^2\overline V(c)z\), since \(z\le p_{\rm hi},p_{\rm lo}\) and \(V^2\le(3r)^2V\). Here \(\overline V(c)>0\) by positive support on different costs at preferred labels. Our choice of \(\epsilon\) proves \(\Delta_{2r}<0\) for every \(j\), with no estimate of a vanishingly small tail probability by subtraction.

The construction is available on all even rings. At fixed maximum group size, the total size of the leftover groups and the boundary is bounded. These sites have no effect on the limit. Each proposal to a larger group needs at most three child posterior draws per attempt, each child size halves, and the mean attempt count is below \(1.05\). Thus even selecting the group size from the input gives polynomial expected sampling work, including the physical transfer and named completion. The coefficient stated for each group takes \(m\to\infty\) with that size fixed. Monotonicity of this sequence and the universal bound already separate its limit from \(128/135\).

## The cost of the source actually returned

For fixed maximum group size \(s\), write \(H_m,V_m\) for the conditional mean and variance of total edits given a full target word. Let \(h_s\) be the limiting variance per site of \(H_m\), and \(v_s=\lim E[V_m]/m\). The finite-prefix ratio converges geometrically to the stationary one. For fixed \(s\) the defining sums, minima, products and ratios with positive target masses are Lipschitz on its compact prefix interval. Hence replacing the finite-prefix functions by the stationary ones changes the total by \(O_s(1)\) uniformly in the target. The log generating function of a stationary group function comes from attaching its exponential to the \(s\)-label entry of \(M^s\) and taking the positive two-state Perron root. It gives a local quadratic rate \(x^2/(2h_s)\) for \(x=(H_m-mb_*)/u\), at speed \(a_m=u^2/m\), and exponential concentration of \(V_m/m\) at \(v_s\). The mean \(mb_*+O_s(1)\) follows from the preserved total cost. The special words above also give positive \(h_s\), since different conditional means at the same two outer seams give a positive squared compensated increment. [Two-state moderate deviation proof](finite-edit-deficits-on-the-positive-thermal-fano-cycle.md)

The following estimates control the reciprocal delivery probability \(1/F_Y\) outside a bounded \(x\)-window. They also apply to each larger fixed grouping. Write \(n_0\) for the number of nonpreferred normal labels. Its probability of exceeding \(m/1000\) is at most \(2^{-19m}\). For every normal preferred pair, rational tilt enclosures through \(t=\log3\) give mean at \(t=0\) below 2.81 and variance under the negative tilt above .672. Under each join the conditional cost density relative to the independent child product lies between \(1-\eta\) and \(1+\eta\) with \(\eta=3r\epsilon\). The tilted variance is at least \((1-\eta)/(1+\eta)\) times the old tilted variance since variance is the minimum mean square around a constant. Iterate this ratio down the levels and add the child variances. The first \(\eta\) is \(6/128\) and the sum of subsequent \(\eta\)'s is below .001. At \(n_0\le m/1000\) there are at least \(m/2-2-n_0\) preferred pairs. The tilted variance remains greater than \(m/4\) for all large \(m\) and \(0\le t\le\log3\). Also \(F_Y\ge128^{-m}e^{-m/10}\) at every target, by multiplying the original zero-cost probability by the lower density factors over every actual join. Thus the exceptional \(n_0\) tail contributes exponentially little to \(E[1/F_Y]\).

At four blocks the conditional mean change per group has magnitude \(g_4=9/128\). At size \(2r\ge8\) its magnitude is at most \(g_{2r}=2^{-j-12}\). The base-pair conditional mean is at most \(2.81m/2+6n_0+28\), so \(w=(H_m-mb_*-O_s(1))_+<m/5\) on the small-\(n_0\) event. The two-block proof bounds the log moment of its centered mean, allowing a fixed endpoint constant, by \(mt^2/24\) for \(0\le t\le4\). At any additional level the sum of mean changes over its disjoint groups is a reverse martingale sum, centered even at each finite prefix by the signed seam balance. Hoeffding bounds its log moment by \(mt^2g_{2r}^2/(4r)\). Apply Hölder to the base term and all level sums with reciprocal exponents proportional to the square roots of their log moment bounds. Then the total coefficient on \(mt^2\) is at most
\[
 \left(1/\sqrt{24}+g_4/\sqrt8+\sum_{j\ge2}g_{2^{j+1}}/\sqrt{4\cdot2^j}\right)^2 <1/18 .
\]
For total \(t\le3\) the base term still has argument below 4. With a fixed endpoint allowance this gives \(\Pr(w>z)\le e^{-(9/2)z^2/m}\) for \(0\le z\le m/5\).

Independence across target-conditioned groups, the variance lower bound through \(\log3\) and a tilted Chebyshev window of width \(O_s(\sqrt m)\) give
\[
 F_Y^{-1}\le 2\exp\{(w+u+O_s(\sqrt m))^2/(2(m/4))\}.
\]
Indeed tilt to mean \(\min(B,H_m)-O_s(\sqrt m)\). The needed shift is below \((m/5+o(m))/(m/4)<\log3\), and bounded independent group costs have tilted variance \(O_s(m)\). Integrating their variance lower bound gives the quadratic term in undoing the tilt. On squaring \(w+u+O_s(\sqrt m)\) the coefficient on \(w^2/m\) can be taken as 4, strictly below the tail coefficient \(9/2\). Outside \(x\le L\) the integral is therefore exponentially small at speed \(L^2a_m\) for large \(L\). For \(x<-L<-1\), Chebyshev gives \(F_Y=1-o(1)\).

On a compact central window, independent bounded group costs have conditional log moment \(t^2V_m/2+O_s(m|t|^3)\) after centering. Tilting to the cap and using a window of width \(O_s(\sqrt m)\) gives \(-\log F_Y/a_m=(1+x)_+^2/(2(V_m/m))+o(1)\) wherever \(V_m/m\) is bounded away from zero. The variance exceptions cost \(e^{-\Omega_s(m)+O_L(a_m)}\) by the preceding bounds. Integrating the central window gives
\[
 \lim a_m^{-1}\log E_P[1/F_Y]
 =\sup_x\left\{(1+x)_+^2/(2v_s)-x^2/(2h_s)\right\}
 =1/[2(v_s-h_s)] .
\]
Here \(v_2>h_2\) by the two-block enclosure, and each join increases their difference. Failed deliveries return the candidate. The actual source marginal is \(Q(y)=P(y)F_y+q_{\rm fail}(y)\). Near the finite maximizer of the last display, the decrease from the fallback is bounded by \(\sum_y q_{\rm fail}(y)/F_y^2\). On this central window with typical variance and \(n_0\le m/1000\) the reciprocal factor is \(e^{O_L(a_m)}\). The candidate probability of so many preferred sites is \(e^{-\Omega(m)}\), since its unchanged forward law has at most \(1/8\) chance of a preferred label at each cutoff used. Thus the same limit holds for the actual returned source, and exact conditional completion preserves its second moment on the full named law.

The checker enumerates all cutoff slopes and signed capacities, encloses both thermal corrections, tests both anchors and the conditional padding cases, and replays hard-cap outputs through group size 32. On the bare eight-block draw it scored 19,611,648 printed rows on 10,321,977 named bits. The sampler delivered its desired word using 24 edits with zero printed loss. With cap zero, the decorated draw returned its candidate and had 111,615 failures on both the source and the 25,804,800 printed rows, with 13,418,553 named bits. [Executable checks](../experiments/check_growing_cutoff_transports_on_the_fano_cycle.py)

    python3 -Bu experiments/check_growing_cutoff_transports_on_the_fano_cycle.py --registered-full
