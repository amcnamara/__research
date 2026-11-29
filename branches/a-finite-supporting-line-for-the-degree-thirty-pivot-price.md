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
