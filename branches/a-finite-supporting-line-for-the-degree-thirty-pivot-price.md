# A finite supporting line for the degree-thirty pivot price

Let \(X,Y\) be independent binomials with fifteen trials and common success probability \(p\). Write \(h(p)=\mathbb E\min(X,Y)/30\). Put
\[
 D=288230376151711744,\qquad A=131601328998721864,\qquad B=5834344442811821 .
\]
The affine lower bound \(h(p)\ge(Ap-B)/D\) holds throughout \([0,1]\), with equality at \(p=1/4\). The certificate is an identity of homogeneous polynomials. It provides a finite arithmetic check of the averaged-price step of the degree-30 reduction at its registered operating point. [Balanced-pivot working paper](balanced-pivot-threshold-working-paper.md) · [Independent all-word audit](independent-soundness-audit-of-the-balanced-pivot-reduction.md)

## Counting the actual minimum

Write \(p=x/(x+y)\) for nonnegative hit and miss weights. On the \(16\)-by-\(16\) array with entries \(\min(i,j)\), eliminate one Bernoulli trial at a time by replacing adjacent entries \(a,b\) with \(ya+xb\). Fifteen eliminations on each axis give the numerator \(S(x,y)=30(x+y)^{30}h(p)\). This computation counts two separate binomial draws and permits the pivot to choose the cheaper side after both draws.

There is a homogeneous degree-28 polynomial \(Q\) with 29 strictly positive integer coefficients such that
\[
 D S(x,y)+30B(x+y)^{30}-30A x(x+y)^{29}=(y-3x)^2 Q(x,y).
\]
To find \(Q\), let \(c_i\) be the coefficient of \(x^iy^{30-i}\) on the left. Starting at \(q_{-2}=q_{-1}=0\), set \(q_i=c_i+6q_{i-1}-9q_{i-2}\). The first 29 results are positive, and the two remaining coefficients vanish. The Lean proof independently computes both sides in its kernel from the adjacent-entry recurrence. Its evaluation theorem holds for every pair of integer weights, and its inequality assumes both weights are nonnegative. In particular the equality characterizes \(p=1/4\) when the total weight is positive, and the double root gives the tangent there. [Coefficient identity and supporting inequality](../lean/BalancedStarPrice.lean)

At the pinned Lean 4.19.0 revision \(\mathtt{6caaee842e94}\), trust-zero compilation verifies \(\mathtt{BalancedStar.price\_diagonal}\) and \(\mathtt{BalancedStar.diagonal\_support}\). Each declaration reports \(\mathtt{propext}\), \(\mathtt{Classical.choice}\) and \(\mathtt{Quot.sound}\). The proof uses only the standard library.

## Heterogeneous sign banks and the sharp scalar budget

Give every pivot bank a nonnegative integer weight \(w_i\). Use a common denominator \(m>0\) for its critical probabilities, clearing finite rational denominators if needed. Let its two hit weights be \(x_i+s_i,x_i+t_i\), where \(0\le s_i,t_i\le m-x_i\). In the actual application \(x_i/m\) is the smaller critical probability. Coupling a newly designated hit to a former miss increases the minimum at every terminal outcome. The Lean proof performs this comparison on the adjacent-payoff recurrence, first on the negative trials and then on the positive trials. It allows either side to have the smaller rate at each pivot. [Bank monotonicity and weighted transfer](../lean/BalancedStarBanks.lean)

Put \(W=\sum_i w_i\), \(T=30Wm^{30}>0\), and let \(Q\) be the weighted sum of the two-rate binomial numerators. The two inputs from the hardness reduction are explicit.

1. Every coherent old word obeys the NO bound. Taking one random clone bit per old name and using distinct names within each row gives \(\sum_i w_i x_i\ge Wm(1/4-72\eta)\).
2. Given an arbitrary assignment on all copies, repair independent indices to a uniform injection and enumerate integer pivot multiplicities as in the independent audit. For \(F\) failures among \(M>0\) actual rows, this gives \((1+\eta)F/M\ge Q/T-59/(4(K-1))\). [Coherent-word comparison, directed repairs and multiplicities](independent-soundness-audit-of-the-balanced-pivot-reduction.md)

At \(\eta=2^{-25}\), summing the supporting line proves
\[
 \frac QT\ge\frac{14190224563792424587663}{151115727451828646838272}.
\]
The Lean declaration \(\mathtt{BalancedStar.printed\_at\_larger\_bank}\) takes the two displayed input inequalities in their integer forms and proves \(32F>3M\) for **every \(K\ge96390\)**. It is a theorem about the actual two-rate minimum and the stated printer estimates. The PCP game, deletion of improper queries, and the directed probabilities of index repair are paid for by those inputs. At \(K=96390\) the proved normalized margin is \(9050869548285421387/14565894287451775922708938752>6.21\cdot10^{-10}\). At \(K=100000\) it exceeds \(5.5249\cdot10^{-6}\).

There is a matching boundary for these two scalar estimates even if the exact binomial minimum is used. Take a single bank with \(m=2^{27}\), \(x=2^{25}-288\) and \(s=t=0\). The old bound holds at equality. At \(K=96389\) its exact binomial numerator permits \(F=3,M=32\) in the directed sampling inequality. That inequality only weakens as \(K\) decreases toward the minimum feasible size. The declaration \(\mathtt{BalancedStar.preceding\_budget\_permits\_cutoff}\) verifies this finite calculation without axioms. Attaining these three failures on an emitted formula would require additional evidence.

The clean trust-zero build checks two modules and eleven axiom reports. The printed implication uses \(\mathtt{propext}\), \(\mathtt{Classical.choice}\) and \(\mathtt{Quot.sound}\). The independent executable divides the polynomial from the other end, counts 5,456 literal trial words and compares 1,785 heterogeneous bank rates by binomial tails. It also reproduces the \((2,10)\) counterexample to a universal balanced-price convexity argument. Run \(\mathtt{python3\ experiments/check\_lean\_balanced\_star\_banks.py\ --lean\ /path/to/lean}\) for the pinned Lean 4.19.0 build. [Checker](../experiments/check_lean_balanced_star_banks.py)
