# Total time in wrong verifier states near the two selector patterns

On the ordered positive triple cycle at \(\gamma=1/3500\), fix any original admissible strengths \(a,J,K\), take \(12\mid L\), and put \(n=L^2/2\). Use the actual random-site heat bath on all printed coordinates. Let \(h\) repeat the six row masks \((6,6,7,7,7,7)\), and let \(h'\) be its transpose. A wrong outcome means \(f\ge n/7000\) near \(h\), or \(f<n/7000\) near \(h'\), where \(f\) is the loss on the original consecutive triples. Both selector patterns and the conditional physical laws at these exact words are described in the [pattern construction](transposing-a-strict-selector-majority-changes-native-passage.md).

From **any** microscopic initial state, the total time spent with one of these wrong outcomes and selectors within \(10^{-8}n\) sites of the corresponding pattern is bounded by a constant number of sweeps with probability \(1-e^{-\Omega(n)}\). This holds through \(e^{c n}\) sweeps for some \(c>0\), hence through every polynomial horizon. The constants depend on the fixed strengths. The result covers both deterministic numbers of random-site update attempts and the rate-one-per-site clock. There are also at most a constant number of such visits separated by a fixed positive waiting time in sweeps, with the same confidence. A state chosen to have the wrong initial outcome can occupy the enlarged wrong region for a positive time. These statements allow short visits and leave the first-passage probability from microscopic zero open.

## From local tests to an occupation tail

Let a finite continuous-time chain be reversible with probability measure \(\pi\), generator \(-H\), rates \(r(x,y)\), total exit rate at most \(Dn\), and \(\min_x\pi(x)\ge e^{-Cn}\). Write \(\mathcal E(g)=\langle g,Hg\rangle_\pi\). Suppose a region \(B\) has a killed Dirichlet bound \(\mathcal E(g)\ge\kappa n\|g\|_\pi^2\) whenever \(g\) vanishes outside \(B\). Suppose \(A\subset B\) and every path of allowed jumps from \(A\) to \(B^c\) takes at least \(\omega n\) steps. Here \(D,C,\kappa,\omega>0\) are independent of \(n\).

Choose a fixed \(u>0\) so that \(D(e^u-1)^2<\kappa\). Use the multiplier

\[
       \phi(x)=\mathbf 1_B(x)e^{-u\,\operatorname{dist}(x,A)} .
\]

Split the increment of \(\phi g\) across an edge into a scaled increment of \(g\) and one of \(\phi\), then use \((a+b)^2\le2a^2+2b^2\) and reversibility. Since \(0\le\phi\le1\),

\[
 \mathcal E(\phi g)
 \le 2\mathcal E(g)+
        \sum_x\pi(x)g(x)^2\sum_y r(x,y)(\phi(y)-\phi(x))^2 .
\]

On edges inside \(B\) the change of \(\phi\) is at most \((e^u-1)\phi(x)\). At a boundary edge the endpoint in \(B\) has distance at least \(\omega n-1\) from \(A\). Applying the killed bound to \(\phi g\) yields the quadratic form inequality

\[
   H\ \ge\ \theta n\,\mathbf1_A-\varepsilon_n I,\qquad
   \theta=\tfrac12[\kappa-D(e^u-1)^2],\qquad
   \varepsilon_n=\tfrac12 Dn e^{-2u(\omega n-1)} .
\]

Feynman–Kac (equivalently the finite matrix exponential for a diagonal potential) now gives, for every state \(x\),

\[
 E_x\exp\left(\theta n\int_0^T\mathbf1_A(X_s)\,ds\right)
       \le \pi(x)^{-1/2}e^{\varepsilon_n T}.
\]

Indeed evaluation at \(x\) has \(L^2(\pi)\) norm \(\pi(x)^{-1/2}\) and the constant function has norm one. For \(T\le e^{cn}\) with \(c<2u\omega\), the probability of occupation exceeding \(b\) is at most \(\exp[(C/2-\theta b)n+o(1)]\).

For an inspection time uniform on \([0,T]\) and independent of the walk, Jensen's inequality for the same exponential moment gives \(\Pr_x[X_{\rm inspection}\in A]\le C/(2\theta T)+\varepsilon_n/(\theta n)\). This is a bound on joint occurrence of the neighborhood and the wrong outcome. Conditioning on visiting a neighborhood of tiny probability would require accounting for that probability.

For the actual discrete scan let \(S\) be the number of printed sites, \(P=I-H/S\) its one-attempt transition, and \(v=\theta n/S\). Define \(D_v=e^{v\mathbf1_A/2}\). From the quadratic form and \(e^v(1-v)\le1\),

\[
        D_v P D_v \le (1+e^v\varepsilon_n/S)I .
\]

The tilted matrix is self-adjoint and entrywise nonnegative. Taking absolute values of a test function therefore also bounds the absolute value of its quadratic form and gives the same operator-norm bound. At a deterministic \(M\) attempts, the exponential moment of \(v\sum_{j<M}\mathbf1_A(X_j)\) is \([D_v(D_vPD_v)^M D_v^{-1}\mathbf1](x)\), at most \(\pi(x)^{-1/2}e^{v/2}\exp(Me^v\varepsilon_n/S)\). This prices the occupation in sweeps \(\sum_{j<M}\mathbf1_A(X_j)/S\), including update attempts that hold.

## A killed bound from work blocks

For a block \(U_i\), write \(P_i g=E_\pi[g\mid X_{U_i^c}]\). Suppose \(O(n)\) bounded tests \(Y_i\) have \(P_iY_i\le0\), and \(\sum_iY_i\ge m n\) everywhere on \(B\) for some fixed \(m>0\). By subtracting \((P_i g)^2\) and applying Cauchy–Schwarz,

\[
       \langle Y_i,g^2\rangle_\pi
           \le 2\|Y_i\|_\infty\,\|g\|_\pi\,\|g-P_i g\|_\pi .
\]

Summing this inequality for \(g\) supported in \(B\) shows \(\sum_i\|g-P_i g\|_\pi^2\ge c n\|g\|_\pi^2\). In the application each block has bounded size and each site belongs to boundedly many blocks at fixed strengths. Every single-site heat bath has probabilities bounded away from zero, uniformly in the exterior: site degree and the local weight ratios are bounded. The block with fixed exterior therefore has a uniformly positive single-site spectral gap. For instance a prescribed sequence updating every block coordinate has positive probability bounded below of writing a given word, uniformly in its initial value. Equivalently the finite block Dirichlet form controls conditional variance by a constant uniform in the exterior. Summing over the blocks gives \(\sum_i\|g-P_i g\|_\pi^2\le C_1\mathcal E(g)\), which proves the killed bound.

This also prices excursions of the tests themselves with arbitrarily changing selectors. If \(Z=\sum_i Y_i\) changes by at most a constant \(l>0\) per jump, take \(B=\{Z\ge mn\}\) and \(A=\{Z\ge2mn\}\). The jump distance between \(A\) and \(B^c\) is at least \(mn/l\), so the total time with this many excess failures is \(O(1)\) sweeps with exponentially high probability on a polynomial run. This estimate depends on the uniform conditional tests and the bounded overlap, and does not condition the process on a chosen selector history.

In particular use the original printed selector tests \(G_i,V_j\) from the general spatial certificate. Set \(U=\sum_i(1-G_i)\) and \(H_s=\sum_j V_j\), with \(j\) running over the designated disjoint six-site starts; \(F_i\) is the native clause failure. Its compact-block calculation gives nonpositive conditional means for \(G_i(F_i-2^{25}\lambda)\) and \(V_j(1/3-F_j)\). One update changes each family sum by a bounded constant because their queried addresses have bounded overlap. For every fixed \(\epsilon>0\), violation of

\[
         H_s/(3n)-\epsilon\ \le\ f/n\
                \le\ U/n+2^{25}\lambda+\epsilon
\]

forces one of the two sums above \(\epsilon n\). Apply the form estimate with half this margin in the buffer. **Over the entire \(e^{c_\epsilon n}\)-sweep run, the total exceptional time is \(O_\epsilon(1)\) with exponentially high confidence**, from every microscopic start. In particular, if selectors accumulate more than that constant time in the region \(U/n+2^{25}\lambda+2\epsilon<1/7000\), the native verifier passes at least once, except with exponentially small probability. The occupied intervals can be separated throughout the run. This is an implication on the actual trajectory; the probability of accumulating this time starting from zero is still unknown. [General selector tests and compact conditional bounds](native-passage-from-spatial-selector-occupation.md)

## Native tests for the transposed pattern

Each six-raw-site block of the transposed test has eight incident clause gates. Include those gates, the six raw bits, the private endpoints of their pin and gate rows, and all interiors of spacers touching those private pairs. Keep the selectors outside the block. Six pin controls and at most \(8\cdot5\) gate controls affect the isolated table, with \(a\) private pairs per control. A spacer ending at a fixed exterior color still has its original two-sided transfer bounds. Hence the ratio between the largest and smallest correction to the isolated conditional law is at most \(\rho^{92a}\le1.01^{92}<3\). Here \(\rho\) is the ratio of the largest to smallest summed spacer entry, and the admissible bridge bound is \(\rho^{D_0}\le1.01\) with \(D_0\ge a\). The argument counts at most two touching spacers per private pair and allows the shifted demand. Blocks need not occupy contiguous segments of the color cycle. [Exact spacer transfer](interior-selector-marginal.md)

Use the at least \(n/19\) interior six-site blocks from the pattern construction. Let \(G_i\) indicate that their relevant pin and clause selectors match the template, and \(Z_i\) indicate failure of the tested native triple. Conditional on \(G_i=1\) and all outside coordinates, the isolated probability of \(Z_i=1\) is greater than \(2/5\) for every raw exterior. After the spacer comparison it exceeds \(1/8\). Thus \(Y_i=G_i(1/8-Z_i)\) has nonpositive exterior conditional mean. Each selector change spoils at most 14 local matches, since block starts are distinct and there are only six pin and eight gate positions. Every failure counted here contributes to \(f\). On

\[
       B_{\rm tr}=\{d_H(\tau,h')\le10^{-7}n,\quad f\le n/3500\}
\]

the sum of the tests is at least \((n/19-14\cdot10^{-7}n)/8-n/3500>n/200\). This verifies the killed bound on the transposed buffer.

## Native tests for the untransposed pattern

Let \(F\) count native failures at template-active clause starts and \(P_0\) count ones at template-passive raw pins, using the fixed pattern \(h\) even when the actual selector word differs. The trailing-cover word inequality is \(f\le2F+P_0+O(L)\) at every raw word. We use bounded conditional tests for each contribution.

For an active start \(i\), count its failed native clause only if the pin and clause selectors at \(i\) agree with \(h\). Resample \(x_i\), the three affected gates and the private pairs and spacer interiors for these controls. With both selectors active, changing \(x_i\) to one costs no pin and satisfies the failed clause. In the table with gates summed, that clause's former weight is \(2\lambda\) and its new weight is at least one. All other positive clauses are either still in the same satisfaction state or become satisfied. A satisfied or passive gate sum lies in \([1,1+\lambda]\). The isolated odds of the counted event are therefore at most \(2\lambda(1+\lambda)^3\).

For a passive pin \(i\), count \(x_i=1\) only when the three pin selectors and the three clause selectors at starts \(i-2,i-1,i\) agree with \(h\). Use the three raw sites and the five gates touched by them. Repair a counted word by clearing \(x_i\) and setting \(x_j=1\) for each active start \(j=i-2,i-1\). These raised bits have active pins. Every active clause touching \(i\) now has a one at its own start. All other raw changes only turn zeros into ones. Thus no active clause becomes false, the isolated pin weight improves by \(\lambda^{-1}\), and the repair has at most four preimages. In the gate-summed table the counted odds are at most \(4\lambda(1+\lambda)^5\). These repairs use only positivity of the three literals, so they apply for the actual local port ordering. Take cyclically indexed ordinary starts and discard any seam exceptions already charged to \(O(L)\).

Both work blocks touch fewer private controls than the six-site transposed block and obey the same spacer comparison. Each counted conditional probability is thus at most \(p=64\lambda\) at the calibrated strength, where \(\lambda^{\gamma/16}\le1/64\), \(\gamma=1/3500\). Subtract \(p\) from each counted indicator, weighting the active-clause tests by two. Each selector difference can spoil at most one active-clause indicator and three passive-pin indicators. Hence the test sum is at least \(f-5d_H(\tau,h)-O(L)-3pn\). On

\[
        B_{\rm orig}=\{d_H(\tau,h)\le10^{-7}n,\quad f\ge n/14000\}
\]

it exceeds \(n/40000\) for all sufficiently large \(n\). Each raw site, gate, private endpoint and spacer interior belongs to boundedly many of these blocks. For a spacer this follows by counting the work blocks that include either of its neighboring private pairs. This verifies the other killed bound.

## Time and repeated visits

For the transposed pattern take \(A_{\rm tr}\) to have selector radius \(2\cdot10^{-8}n\) and \(f\le n/6000\). For the original take \(A_{\rm orig}\) at the same radius with \(f\ge n/8000\). A single microscopic move changes selector distance by at most one and native loss by at most three. Both \(A\)'s are separated from the complements of their respective \(B\)'s by at least \(10^{-8}n\) jumps for large \(n\). The scan has \(S=\Theta_{a,J,K}(n)\) sites. Bounded positive factors at each site give \(\min\pi\ge e^{-C_{a,J,K}n}\). Applying the two occupation bounds and adding the exceptional probabilities yields the stated constant total time.

More precisely, a wrong visit at selector radius \(10^{-8}n\) starts a stretch of at least \(\lfloor10^{-9}n\rfloor\) attempts in the corresponding enlarged \(A\), by the same one-step bounds. Extend the observation horizon by this many attempts to cover a last visit near the deadline. Disjoint stretches consume their full length in the occupation budget, giving a constant bound on the number of visits spaced by at least this many attempts. In continuous time, a rate-\(S\) Poisson process supplies the attempts. On a grid of intervals of length \(\lfloor10^{-9}n\rfloor/(4S)\), a double interval has expected count at most \(\lfloor10^{-9}n\rfloor/2\). Its probability of exceeding \(\lfloor10^{-9}n\rfloor\) attempts is at most \(\exp[-(\log 2-1/2)\lfloor10^{-9}n\rfloor]\). The grid union bound works to \(e^{cn}\) sweeps for sufficiently small fixed \(c>0\). This gives the same conclusion with a fixed positive separation in sweeps. Taking all raw bits one at \(h'\), or all zero at \(h\), realizes an initial wrong visit for arbitrary starting words. It supplies a positive-duration lower control on the uniform occupation bound and explains why the estimate allows a first visit.

The finite spectral controls certify 47 killed and 341 full radial pivots on spin cubes and 64 full-word pivots, including a nonuniform cyclic-OR heat bath. Sixteen exact occupation histograms agree with tilted-transfer calculations and 28 continuous-time coefficients agree with the clock expansion. The native controls enumerate 48 active-start repairs, 3,072 passive-pin repairs, 3,072 adverse-block assignments and 594 fixed-color endpoint sums. The large-system constants above follow from the form inequalities at fixed strengths. [Finite occupation and spectral checks](../experiments/check_occupation_from_a_local_dirichlet_bound.py) · [Literal conditional work repairs](../experiments/check_native_repairs_for_cycle_occupation.py)
