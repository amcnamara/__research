# Flattening Hamming weight and actual clause loss on the signed expander

Give each nonempty pair \((j,f)\) of raw weight and actual ordinary clause loss equal stationary mass, retaining the full physical conditional law within the cell. Grant its exact normalizer. On the degree-nine signed Margulis double there are legal original fixed strengths and physical edge orders for which **every prescribed sequence of single-bit invariant kernels** from zero has
\[
 \Pr_0\{\exists t\le T:\ f(X_t)<9n/20\}
         \le (T+1)\exp[-c_a1024^{-2K}n] .                         \tag{1}
\]
Paths can leave the independent-set face and use every count cell. The layout construction succeeds with probability tending to one. The hitting bound covers fixed passing tolerances \(0<\xi\le1/10\), since the original test is \(f<9\xi n/2\). The physical target concentrates on the event in (1) at the original strengths, giving exponential full importance cost even if another nominal tolerance is scored. Separately, **on every original layout and strength**, a walk confined near either layer at weight \(\lfloor n/64\rfloor\) encounters an exponential obstruction at every \(0<\xi\le1/2\). That obstruction permits a linear number of ones in the smaller layer and departures from the independent-set face.

Write \(h=n/2\), with \(h=s_0^2\) for the source side length \(s_0\) divisible by four. There are \(9h\) cross-layer edges, counted with multiplicity, each costing one failed ordinary clause when its endpoints agree. The two layer words are perfect. If \(S\) is the set of ones, \(j=|S|\), and \(i(S)\) counts edges internal to \(S\), then
\[
                 f=9(h-j)+2i(S),\qquad f\ge9|h-j|.                \tag{2}
\]
For \(0\le j\le h\) the lowest face consists of **all** independent \(j\)-sets, including mixed-layer sets. At \(j=h\) all edges cross between the chosen set and its complement. Connectivity gives exactly the two gauges in the zero-loss cell. Let \(\mathcal C\) be the set of nonempty cells, \(\nu(x)=W(x)/(|\mathcal C|Z_{j,f})\), where \(W\) is the full physical raw weight. Then \(|\mathcal C|\le(n+1)(9h+1)\) and \(\nu(0)=1/|\mathcal C|\). [Signed double and compiler](passive-escape-on-a-signed-expander.md#a-regular-bipartite-source-with-an-exact-loss-profile)

## A necessary two-layer detour on every layout

Let \(j=j_0=\lfloor h/32\rfloor\), \(t=\lfloor j/4\rfloor\). Fix any feasible \((j,f)\) and a smaller layer count \(r\le j/64\), specifying which layer it occupies. At least \(j-10r\) ones in the larger layer have no chosen neighbor. Erase \(t\) of them. Add \(t\) previously unchosen sites in the smaller layer having no neighbor among the **original** larger-layer ones. There are at least \(h-r-9j\) available sites. Every such swap preserves \(j\) and \(i(S)\), hence the actual \(f\), even if the original word had internal edges.

An image has at most \(\binom{r+t}{t}\binom ht\) preimages at this \(r\), by specifying the smaller-layer sites removed in reverse and the larger-layer sites returned. The ratio of the forward count to this upper bound is at least
\[
 \frac{\binom{j-10r}t\binom{h-r-9j}t}{\binom{r+t}t\binom ht}
 \ge \left[\frac{j-10r}{r+t}\left(1-\frac{r+9j}{h-t+1}\right)\right]^t
 \ge 2^t .
\]
The two factors are at least \(54/17\) and \(2/3\), since \(h\ge32j\). Thus the uniform conditional fraction with smaller occupancy at most \(j/64\) is at most \(2(j+1)2^{-t}\), simultaneously in every feasible loss cell at this weight.

The actual physical weights within any such cell differ by a factor at most \(3e^{2\cdot10^{-6}n}\) for sufficiently large \(n\), uniformly over the original layouts. In the fixed-word physical comparison, every atom has the same homogeneous passive lower bound at \(j\), and the passive upper-to-lower ratio is at most \(2e^{2\cdot10^{-6}n}\). Since \(f\ge9(h-j)>4n\), the active upper term divided by that same passive lower bound is exponentially small: it is bounded by \(2e^{n/1000}2^{11n}(4\lambda)^f(2/\lambda)^j\) with \(\lambda\le2^{-96}\). [Physical shell comparison, equations (3) and (4)](flat-hamming-weights-on-the-physical-expander.md#resolving-the-variation-inside-a-passive-shell)

Consequently the full flattened mass of this low-minority slice is at most \(e^{-n/500}\) for large \(n\), since \(t/n\to1/256\). Initial domination by \(|\mathcal C|\nu\) and a union bound show that visiting it by \(T\) has probability at most \((T+1)e^{-n/1000}\). Every one-bit route to a passing word must reach \(j_0\), since weights at most \(n/4\) have \(f\ge9n/4\). In particular the bound applies to a one-bit Metropolis walk reflected to \(\min(\ell,r)\le\lfloor j_0/64\rfloor\) and made the identity outside this set, even with the actual atom scores supplied. The unrestricted conclusion at this step is a necessary detour: an early successful path must have occupied both layers macroscopically. The following construction prices paths making that detour as well.

## A weak random field on a large set of words

Let \(\mathcal F\subseteq\{0,1\}^n\) have \(\log|\mathcal F|\ge\eta n\), with natural logarithms, and write \(U\) for its uniform law. Choose independent fair signs \(\sigma_i\) and \(Y(x)=\sum_i\sigma_i x_i\). Put \(Z=\mathbb E_U e^{uY}\), where \(0<u\le\min(1,\eta/4)\), and let \(b=\eta^3/512\). For large \(n\),
\[
        \mathbb E_\sigma\log Z\ge b u^2 n,\qquad
        \Pr_\sigma\{\log Z<bu^2n/2\}\le e^{-b^2u^2n/8}.           \tag{3}
\]
The same signs work simultaneously for any polynomial list of such sets, each with the following separation between \(U\) and its normalized tilt \(U^u\):
\[
 U\{Y\ge L\}\le e^{-b^2u^2n/256},\qquad
 U^u\{Y\le2L\}\le e^{-bu^2n/4},\qquad L=bu n/8.                 \tag{4}
\]
The probability of a marking that fails any member tends to zero exponentially at fixed \(\eta,u\).

To prove (3), expose the signs in an independent uniform order. After any partial tilt the log ratio of the largest to the smallest word weight is at most \(un\), so its Shannon entropy is at least \(\log|\mathcal F|-un\ge3\eta n/4\). During the first \(\lfloor\eta n/(4\log2)\rfloor\) exposures, the sum of the unvisited coordinate entropies is at least \(\eta n/2\) by subadditivity and the one-bit entropy bound. A Bernoulli marginal \(p\) has entropy at most \(2\sqrt{p(1-p)}\): Jensen gives the bound \(2\log(\sqrt p+\sqrt{1-p})=\log(1+2\sqrt{p(1-p)})\). Cauchy–Schwarz gives mean \(p(1-p)\) on a uniformly chosen unvisited coordinate at least \(\eta^2/16\).

Revealing its sign increases the expected log partition by
\[
 \tfrac12\log[1+2p(1-p)(\cosh u-1)]\ge u^2p(1-p)/4 .
\]
This follows by averaging the two log factors \(1-p+pe^{\pm u}\), using \(\cosh u-1\ge u^2/2\) and \(\log(1+v)\ge v/2\) for \(0\le v\le1\). Every remaining expected increment is nonnegative. There are at least \(\eta n/8\) early increments for large \(n\), proving the first bound. Changing one sign changes \(\log Z\) by at most \(2u\), giving the second by bounded differences. At fixed \(x\) the sign tail above \(L\) is at most \(e^{-L^2/(2n)}\). Average over \(U\), then apply Markov's inequality to the marking to get the first part of (4) except with probability \(e^{-b^2u^2n/256}\). The lower tail under the tilt is at most \(e^{2uL}/Z\); (3) gives the second part. A union bound gives the simultaneous statement. No product assumption on the uniform word law is needed.

## The actual weight/loss cells at the selector crossover

Use the physical layout of two adjacent repetitions of each marked raw pin, with every other non-equality edge a single unit and at least \(\lfloor J/2\rfloor\) existing selector-equality edges between units. Mark site \(i\) when \(\sigma_i=1\), independently here. The buffer count works for every number of marks. For any fixed originally allowed body repetition \(a\), choose sufficiently large fixed \(J\) and \(K=\lceil\log_{1024}(10^8(a+1)J)\rceil\). The previously checked transfer gives a false-clause activity \(v\to\lambda\le2^{-96}\), marked multiplier \(\kappa-1=\Theta(1024^{-K})>0\), and \(z=2v/(1+v^2)\). Now set \(u=(\log\kappa)/2\). In a fixed \((j,f)\) cell the two scalar chart weights, after removing common factors, are
\[
         P(x)=P_0(j)e^{uY(x)},\quad P_0=(1+v)^N v^j e^{uj};
         \qquad H(f)=2^N z^f .
\]
This uses \(M=(Y+j)/2\) for the number of marked ones. The active conditional is **uniform on this exact fiber**. The passive conditional is precisely its tilt in (4). Pointwise the actual \(W\) lies between a common scale times \(e^{\pm(\epsilon_J n+C)}(P+H)\) with \(\epsilon_J=O_a(2^{-J/2}+\lambda^{Jh_0-5})\) and \(C=O_{a,J,K}(1)\), where \(h_0\) is the selector expansion. The proof includes the finite ternary ring, probe and both selector majorities. [Transfer and original-edge budget](flattening-both-layer-counts-on-the-physical-expander.md#a-residual-preference-that-only-the-passive-chart-sees)

Let \(D=\log(P_0/H)\). Every nonempty cell with \(|D|\le2n\) has at least \(e^{n/100}\) words for all sufficiently large \(n\). First, \(v\le2^{-95}\), \(u\le1/4\) and \(10n\le N\le11n\) for large chosen \(J\) and \(n\). From
\[
 (f-j)\log(1/v)=D+N\log(2/(1+v))-uj+f\log(2/(1+v^2))
\]
we get \(0<f-j<n/5\): the upper bound uses \([2+(11+9/2)\log2]/(95\log2)<1/5\). Together with (2) this gives \(0.43n\le j\le0.5875n\) and \(0.43n<f<0.8n\).

Start at the left gauge and flip \(d_1\) left and \(d_2\) right sites. The new word has \(j=h-d_1+d_2\) and \(f=9(d_1+d_2)-2e'\), where \(e'\) counts edges joining the two defect sets. Choose the least integer \(d\ge f/9\) of the same parity as \(h-j\). Then \(d\ge |h-j|\), \(d_1=(d+h-j)/2,\ d_2=(d-h+j)/2\) are nonnegative, and \(e'=(9d-f)/2\) is an integer from zero to eight by (2). Also \(0.43n/9<d\le0.09n\) for large \(n\). Write \(A=\max(d_1,d_2)\), \(B=\min(d_1,d_2)\).

If \(B=0\), feasibility and \(d=|h-j|\) force \(e'=0\); any \(A\) defects on the larger side work. Otherwise put one smaller-side defect at the base point \((1,1)\). It has nine distinct opposite-side neighbors: the identity and the horizontal and vertical displacements \(\pm2,\pm3\). Fix \(e'\) of them as larger-side defects. Select \(B-1\) further smaller-side vertices avoiding the root and the neighbors of those fixed sites, excluding at most 73 sites in total. Choose the remaining \(A-e'\) larger-side defects outside the neighborhood of the entire chosen smaller side. Every choice gives exactly \(e'\) edges with the intended multiplicities. There are at least \(h-9B\) available sites, leaving slack at least \(h-9B-A\ge h-5d\ge0.05n\). Also \(A-e'\ge d/2-8\ge0.02n\) for large \(n\). In either case the binomial count is at least \(2^{\lfloor0.02n\rfloor}\ge e^{n/100}\). The elementary inequality \(\binom pq\ge2^{\min(q,p-q)}\) follows by making disjoint binary choices between pairs of sites. This argument handles fibers one or a few edges above the independent-set face as well as those in its interior.

## Crossing between scalar chart weights

Use (4) with \(\eta=1/100\) on every \(|D|\le2n\) fiber. Choose any marking for which its conclusions hold. The following three events have total scalar conditional probability \(O(e^{-c_\eta u^2 n})\) in every nonempty cell.

* \(|D|\le2n\) and \(L\le Y\le2L\). Uniform and tilted tail bounds both apply.
* \(n\le D\le2n\) and \(Y\le2L\). Here \(H/P(x)\le e^{-(1-u)n}\), and the passive conditional has the lower-tail bound.
* \(-2n\le D\le-n\) and \(Y\ge L\). Now \(P(x)/H\le e^{-(1-u)n}\), and the active conditional has the upper-tail bound.

At zero, \(D>3n\) by \(f=9h,j=0\). At any \(f\le j\), \(D<-3n\) by \(z\ge v,\ N\ge10n\) and \(e^{uj}\le e^{n/4}\). The event \(f<9n/20\) has \(f<j\) by (2). A one-bit step changes \(Y\) by at most one and \(D\) by at most the fixed constant \(|\log v+u|+9|\log z|\). Every route to the event must cross the positive band \(n\le D\le2n\) en route to the negative band. Unless it hits the second event it enters the middle near \(D=3n/2\) with \(Y>2L\). To reach \(D=-3n/2\) without hitting the first event it must keep \(Y\) above the low side, whereupon it encounters the third event. Excursions back into \(D>3n/2\) restart the argument. Formally one may use the last downcrossing of \(3n/2\) before the first downcrossing of \(-3n/2\). For large \(n\) the step bounds are smaller than the half-widths of the displayed bands.

The difference between physical and scalar cell probabilities costs at most \(e^{2\epsilon_J n+2C}\). Since \(u=\Theta(1024^{-K})=\Theta_a(1/J)\) on this parameter sequence, take sufficiently large fixed \(J\) so \(2\epsilon_J<c_\eta u^2/4\). Averaging over the physical flattened cells, using initial domination by \(|\mathcal C|\nu\), and taking a union bound in time proves (1). The same proof allows any fixed step fraction \(\alpha>0\) satisfying \(\alpha<bu/16\) and \(\alpha(|\log v+u|+9|\log z|)<1/4\). The marks give a uniform randomized polynomial-time construction of adverse layouts, since the entropy and cardinality lemmas prove its success with exponentially high probability.

At every original strength the physical mass of \(f<9n/20\) is at least \(1-2^{1-8n}\) for large \(n\). Thus (1) implies full moment at least \((1-2^{1-8n})^2e^{c_a1024^{-2K}n}/(T+1)\) for any physical completion of a word selected among the visited states. At equilibrium, exact physical conditional completion gives moment \(|\mathcal C|\sum_{c\in\mathcal C}\pi_X(c)^2\le|\mathcal C|\). With exact atom scores, the nonlocal kernel sending zero to either gauge in proportion to its physical weight, sending either gauge to zero, and fixing all other states preserves \(\nu\). It hits a witness in one \(h\)-bit move because the two named cells have equal total mass. [Physical mass bound](flattening-both-layer-counts-on-the-physical-expander.md#a-cut-for-paths-on-the-entire-count-grid)

## One computable extra bit permits one-bit escape

Recover one gauge by propagating the opposite-bit relation along a spanning tree. Order its \(h\) one-sites, and let \(x_i\) have ones on the first \(i\) of them, \(0\le i\le h\). Add the binary observable \(p(x)=\mathbf1[x\in\{x_0,\ldots,x_h\}]\), flattening all nonempty \((j,f,p)\) cells and retaining their full physical conditionals. For \(p=1\) the weight \(j\) identifies \(x_j\) uniquely. All \(h+1\) path atoms therefore have the same mass **on every original layout and at every strength**.

At step \(i+1\), transpose \(x_i,x_{i+1}\) and fix every other word. This prescribed kernel preserves the augmented law and changes at most one bit. Starting at zero, the sequence reaches the perfect word after exactly \(h\) steps. No atom scores or cell normalizers enter these moves. A single time-homogeneous reversible alternative takes a fair step in either direction on the path, reflecting at its endpoints, and fixes all off-path words. Its mean time from zero to the gauge is \(h(h+1)\), by the one-dimensional hitting recurrence. The extra observable is computable here because the input supplies its bipartition. This proves search from the specified initial word under the augmented invariant law. A sample restricted to the visited path has zero mass on other raw words and can have infinite full importance cost.

The finite verifier enumerates the exact weight/loss fibers of the side-two double and checks the conditional partition products over every partial sign exposure. It constructs words realizing the prescribed few-edge defect counts on two larger source graphs and makes literal weight- and loss-preserving swaps from words both on and off the independent-set face. It also checks the augmented-law transpositions on all words and the reflected walk's hitting equations. [Reproducer](../experiments/flat_weight_and_actual_loss.py)

    python3 -B experiments/flat_weight_and_actual_loss.py
