# Exact physical sampling from uniform witnesses on the balanced template

On each satisfiable raw 3-CNF, independent exactly uniform satisfying assignments suffice to sample **every named Boolean and microscopic color** of its calibrated seven-window physical image exactly. The expected bit cost is polynomial in the explicit printed length plus a constant expected number of witness calls at each fixed retained degree. The full relative second moment is one. Conversely, independent exact native samples give exactly uniform original witnesses with the same expected-polynomial overhead. Both directions use the physical law with both selector majorities. Neither direction needs a witness count. The forward construction gives an unconditional full sampler on the connected affine family below. [Seven-window compiler](near-uniform-sat-witnesses-on-a-common-physical-template.md) · [Named sampler and reverse correction](../experiments/completing_balanced_physical_witnesses.py)

## Sampling all maximizing orientations over a given witness

Let \(m\) be the total number of ternary clauses in the six-row program, \(q=6m+2\) the number of opposition cycles, and \(A\subseteq\{0,1\}^q\) the maximizing orientations. An orientation specifies the first parity of each cycle and hence every physical edge parity by alternation. Write \(M=|A|\). At any satisfying original assignment \(w\), draw the unused first-stage raw bits and global padding bit fairly, fill each nine-name affine register by its recurrence, and draw all remaining declared or direct-printer padding bits fairly.

In a signed candidate slot with literal truths \((a,b,c)\), take its required enable \(s\). Let \(N(t)\) count the three-helper assignments satisfying all four guarded triangles on a sorted row with truth \(t\). The eight counts in truth order are \((0,1,1,2,1,4,3,5)\). Draw its data helper \(d\) with weights
\[
                 N(a,1-s,d)N(b,c,1-d),\qquad d=0,1 .
\]
Draw its two enable pads fairly and independently. Their four rows have helper multiplicity product \(N(100)N(101)N(110)N(111)=60\) at every pad pair. For every sorted row draw uniformly from its own allowed three-helper words. Set the switch and anchor to one and zero, and draw every unused old cycle fairly. These choices give uniform mass to each complete maximizing orientation over the given padded word. Sorting by unsigned scopes preserves each actual private row and its three helper indices. The disabled-slot products, affine-equation products and seven-window product \(1/1815\) are constant over all satisfying padded words. Consequently every original solution has the same number of complete orientations and an independent uniform original witness gives an independent \(U_A\) draw. Membership in \(A\) is checked from the two control bits and the four triangles per row. [Complete slot multiplicities](which-native-witness-the-common-physical-template-returns.md)

## A positive proposal for every physical word

Write \(W(x)\) for the unnormalized physical mass of the complete fixed orientation \(x\), summed over all remaining coordinates. The following inequalities hold within each selector phase, hence also for their positive sum,
\[
 \max_{x,h\in A} W(x)/W(h)\le e^\eta,\qquad
 \sum_{x\notin A}W(x)\le e^{-16m}\min_{h\in A}W(h).                 \tag{1}
\]
At the registered strengths \(\eta=\varepsilon_m=o(1)\) for fixed retained degree. At the precision-controlled strengths one can take \(\eta=\epsilon/8\). The explicit rational certificates for both statements apply at the published replication and physical couplings. [Registered comparison](which-native-witness-the-common-physical-template-returns.md#the-remaining-mass-at-the-registered-strengths) · [Precision-controlled comparison](near-uniform-sat-witnesses-on-a-common-physical-template.md#controlling-the-accuracy-at-polynomial-printed-size)

For a first proposal use the uniform maximizing draw with probability \(1-\nu\) and independent fair values on all \(q\) orientation bits with probability \(\nu=2^{-m}\). In either case sample the actual conditional microscopic law. For the normalized target \(\pi\) and this proposal \(Q\),
\[
 C(\pi\Vert Q)\le\max_\omega\frac{\pi(\omega)}{Q(\omega)}
 \le\max\left\{\frac{e^\eta}{1-\nu},\ \frac{2^q e^{-16m}}{\nu}\right\}.
\]
The second entry is below one. Thus even without any physical correction of the orientation mixture, \(C=1+o(1)\) at registered strengths and \(C=1+O(\epsilon)\) in the precision-controlled construction. More generally, a source supported on witnesses with law \(\mu\) gives
\[
 C(\pi\Vert Q_\mu)\le
 \frac{e^{2\eta}}{1-\nu} C(U_{\rm wit}\Vert\mu)
       +\frac{2^q e^{-32m}}{\nu}.
\]
Indeed the conditional lift splits each witness into the same number of equiprobable orientations. On the complement use \(\sum\pi(x)^2\le\pi(A^c)^2\). The exact conditional stage cancels from both likelihood ratios.

## Correcting the proposal without knowing the number of maximizers

Draw a reference \(h\) from \(U_A\) once. Take the known integer \(c=4\,2^{\lceil2\eta\rceil}\), so \(c\ge4e^\eta\). In each trial choose one of the following branches with equal probability.

* Draw \(x\) from \(U_A\) and accept with probability \(W(x)/(cW(h))\).
* Draw \(x\) uniformly from all \(2^q\) orientations. If \(x\in A\), restart. Otherwise draw a fresh independent \(U_A\) word and continue only if it equals \(h\). Accept with probability \(2^qW(x)/(cW(h))\).

All ratio coins have probability at most \(1/4\) by (1) and \(2^{6m+2}e^{-16m}<1\). For an acceptance \(W(x)/(aW(h))\), race the two actual fixed-parity stages with positive rational multipliers \(1,a\). Its first-win probability \(p=W(x)/(W(x)+aW(h))\) is at most \(1/5\). The bounded odds factory gives a coin of probability \(p/(1-p)\) at constant expected race cost. Equality \(x=h\) on the first branch uses the rational coin \(1/c\) directly. The two possible multipliers \(c,c/2^q\) have polynomial bit length. [Canonical stage race](../experiments/affine_physical_xor_path.py) · [Bounded odds factory](../experiments/exact_padded_old_transfer.py)

Conditional on \(h\), the accepted mass of **every** orientation in a trial is
\[
                            \frac{W(x)}{2McW(h)}.
\]
On the second branch the single collision supplies the factor \(1/M\). A failed collision restarts the whole trial immediately. No trial waits for a collision to happen. The first branch alone succeeds with probability at least \(e^{-\eta}/(2c)\) per trial including its branch choice. The expected number of trials is bounded uniformly in the source size because \(\eta=o(1)\) at the registered strengths, and is uniformly bounded at the requested precision as well. Complete the accepted orientation by the exact fixed-word sampler. This proves the forward assertion even when the two phases have exponentially imbalanced masses or the number of witnesses is unknown.

For the converse read the parity at the first site of every cycle from its 24 actual output names. Reject until obtaining a maximum \(h\), then obtain independent physical maxima \(x\) by the same test. Each test succeeds with probability at least \(1/(1+e^{-16m})\). Accept \(x\) with probability \(W(h)/(cW(x))\), using the same two-stage comparison. At fixed \(h\) each \(x\in A\) now has the identical accepted mass \(W(h)/(c\sum_{y\in A}W(y))\). A trial on the restricted law succeeds with probability at least \(e^{-\eta}/c\). Project its first raw values to obtain an exactly uniform witness. The forward oracle must supply independent uniform witnesses on the given satisfiable source. The construction calls it on that source alone.

## Uniform bit cost at the actual growing couplings

The fixed-parity stage sums the two canonical physical phases, recovers the independent reference parents and parity-conditioned groups, then completes the individual outputs, gates, selectors and ring colors. The sampler uses an exact capped-gas draw on induced hosts and a race across the phase- and word-specific prefactors. Its vacancy estimates are needed to inverse-polynomial relative precision. At the growing equality and spacer strength \(J\), the ordinary host degree grows with \(J\). The following estimates give a single polynomial for each retained order. [Fixed-parity conditional sampler](observing-the-parity-of-the-physical-xor-outputs.md) · [Insertion ratios, gas draws and the exact race](physical-xor-tables-with-the-parents-supplied.md#choosing-the-chart-exactly-at-inverse-polynomial-precision)

Put \(\ell=r+1,\ a=200000\ell,\ \lambda=(2559/2560)^a\). For a capped connected support with selector set \(S\), the closed isolated loss at every permitted work word rises by at least \(J|\partial S|-5|S|\ge(2J/5-5)|S|\). Restricting individual outputs and parents preserves that pointwise estimate. The stronger activity envelope therefore uses \(\xi=\lambda^{\max(1,2J/5-5)}\) per selector in **both** the fixed-parity stage and its final fixed-output stage. Their respective spacer envelopes are \(\theta=3/(1024^{J+1}-1)\) and \(\kappa=3/(1024^J-1)\). For the one-selector miniature its cap forbids every selector defect. By the known neighborhood counts, either sharpened closed-neighborhood mass \(\zeta\) is bounded by
\[
  1204\xi+\left[8072a+\max(2016a,(32J+1010)a+2)\right]\kappa
       = e^{-\Omega_\ell(J)}
\]
for large \(J\). The positive birth map and its thinning test may keep their original looser rates. Their uncertainty contraction uses a fixed bound on the total neighbor rate. Each map reads at most polynomially many named entries, uses rational weights of polynomial bit length, and tests a large support by randomized local trials. Its expected polynomial bit cost is consequently uniform in \(J\). Recovering selected component data by repeating the local trial is paid for by the probability that this component is occupied, at most its activity. The majority filter retains both true canonical charts. [Boundary and analytic estimates](full-physical-cost-of-finitely-many-spacer-coefficients.md#a-complex-bound-for-one-deletion)

For the deterministic step, put a fugacity \(z\) per marked vertex, so the physical point is \(z=1\). For every induced host \(H\), the insertion ratio \(g_v(z)=Z_H(z)/Z_{H-v}(z)\) is analytic and has modulus at most two on \(|z|\le1/(16\zeta)\), by the connected-set insertion induction. If \(16\zeta\le1/2\), the absolute error of the Taylor polynomial through \(d\) at one is at most
\[
                       \frac{2(16\zeta)^{d+1}}{1-16\zeta}.             \tag{2}
\]
The log coefficients of \(g_v\) are sums of the connected-support log coefficients containing \(v\). Enumerate supports through \(d\) in the actual induced host, use the exact component activities and exponentiate the resulting formal series through \(d\) with rational arithmetic. An activity of size \(s\) costs at most \(144^s\operatorname{poly}(L)\) on the parity stage and at most \(3^s\operatorname{poly}(L)\) in the final stage, for printed length \(L\). A rational enclosure of additive width \(w\) also has relative ratio at most \(1+w\) because \(g_v(1)\ge1\). [Exact connected-support coefficients](../experiments/truncating_physical_cycle_scores.py)

For clarity about the scale, the registered inequality \(100[2^{19}\xi_0+16\delta(16\zeta_0)^\ell]\le g_\ell\theta^\ell/(32m)\) uses the printer's conservative envelopes \(\xi_0,\zeta_0\), with \(\delta\ge1008a\theta,\ \zeta_0\ge32aJ\theta\). It implies \(mJ^\ell\theta=O_\ell(1)\). Since \(R=\lceil128m/(g_\ell\theta^\ell)\rceil\) and \(K\le100mR\), the full number of sites, printed labels, spacer interiors and their naming bits obey \(\log L=O_\ell(1+J)\). The stronger precision-controlled test retains the registered inequality. Thus a **bounded** \(d=O_\ell(1)\) suffices in (2) for the inverse-polynomial widths in the fixed number of competing charts. Enumerating even \(L^{O(d)}\) terms with their rational coefficients takes polynomial bit time. Bounded \(J\) can also use the original fixed-strength insertion algorithm. The race depends polynomially on the number of sites and the bit length of the rational prefactors, uniformly in the possibly tiny winning probability of any particular chart. This proves the asserted expected cost on the explicit image. At fixed \(r\) that image itself has size polynomial in the raw input size and \(1/\epsilon\) at controlled precision.

## A connected source with an implemented witness generator

Use \(k\) triples \((x_i,u_i,x_{i+1})\) in a path. Print their four forbidden corners to enforce \(x_{i+1}=x_i\oplus u_i\). The raw instance is connected, has \(2k+1\) variables and \(4k\) proper clauses, and has \(2^{k+1}\) witnesses. Choose \(x_0,u_0,\ldots,u_{k-1}\) fairly and propagate. Composing this generator with the construction gives unconditional exact expected-polynomial full sampling for all \(k\), at either registered calibration. A polynomial-time general witness generator on arbitrary satisfiable inputs remains a separate requirement for the project objective.

The checker prices 28,800 local maximizing completions and independently scores 48 perturbations of full \(131{,}042\)-bit orientations. It checks 43,688 affine assignments, 10,794 accepted atom identities and 960 insertion enclosures against exact interacting gas sums. Twelve registered vacancy cutoffs are between two and six, including a program-size parameter \(2^{900}\). Four complete microscopic draws use a dispersed physical miniature. Another 216 output addresses come from the actual indexed balanced compilation. The registered output-size bound for the whole image is analytic. [Independent finite controls](../experiments/check_completing_balanced_physical_witnesses.py)

    python3 -Bu experiments/check_completing_balanced_physical_witnesses.py
