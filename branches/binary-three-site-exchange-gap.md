# A strict gap for three observed copies of a binary terminal law

Consider three distinct observed bits of a product-weighted symmetric binary terminal law, after an arbitrary positive-probability pinning and ordinary summation over all remaining hidden sites. Let \(a=q(000)\), \(b=q(111)\), and let \(L\) be the sum of the six other probabilities. For the fair law \(P_3\) on the two endpoints,
\[
  6\sqrt{ab}\le 6L+\max(a,b),\qquad
  H(P_3,q)^2=\frac{(\sqrt a+\sqrt b)^2}{2}\le\frac57 .
\]
A real self-dual Lorentzian cubic with nonnegative coefficients attains the sharp relaxed value \(3/4\). The separation between the relaxed and binary suprema is therefore at least \(1/28\). A binary law attains \(1/2\), leaving the binary optimum in \([1/2,5/7]\).

## Exchange inside one hidden assignment

Use the pairs \(x_i,y_i\) of the binary representation \([I\mid A]\), swapping each twisted pair first. Every joint word selects one column per pair. It has positive support when its selected columns form a basis. Give the two columns their site activities. Rescale each visible pair to have activity product one, and normalize all coefficients by the common sum of the eight visible transversal weights. A zero visible activity gives a zero endpoint and squared affinity at most \(1/2\). The first displayed inequality is immediate in that case.

Write \(a_i=q(e_i)\), \(b_i=q(111\oplus e_i)\). Starting with the all-\(x\) triple, let \(c_{ij}\) be the coefficient after replacing \(x_i\) by \(y_j\). Let \(d_{ij}\) be the coefficient after replacing \(y_i\) by \(x_j\) in the all-\(y\) triple. Then \(c_{ii}=a_i\) and \(d_{ii}=b_i\). For a fixed hidden word \(h\), use \(I_t(h)\) for the binary basis indicator before the activities in coefficient \(t\). Complementation followed by interchange of every pair preserves bases since \(A\) is symmetric, fixes the hidden transversal, and sends the triple of \(c_{ij}\) to that of \(c_{ji}\). Hence \(I_{c_{ij}}=I_{c_{ji}}\) pointwise. Balanced activities give \(c_{ij}=c_{ji}\) after weighting. The same statements hold for \(d\). [Cubic construction and self-duality](sampler-counterexamples.md#a-three-site-probability-inequality)

Fix distinct \(i,j,k\). Quotient by the hidden columns of \(h\) and by \(x_k\). If these columns are dependent, all the following indicators are zero. Otherwise the quotient has dimension two. For the four residual columns \(x_i,x_j,y_i,y_j\), the sum of the three products of complementary two-by-two minors vanishes in \(\mathbb F_2\). Since a nonzero binary determinant is one and \(I_{c_{ij}}=I_{c_{ji}}\), this gives
\[
 I_{c_{ij}} =
 (I_a I_{b_k})\mathbin{\oplus}(I_{a_i}I_{a_j})
 \ \le\ I_a I_{b_k}+I_{a_i}I_{a_j}.
\]
The inequality uses real arithmetic on indicators. Swapping all \(x\) and \(y\) gives the second orientation.

Let \(v_i=w_{i1}/w_{i0}\) be the visible odds and \(r=\sqrt{v_i v_j}\). The visible activity in \(c_{ij}\) is \(r\) times the all-\(x\) activity and \(1/r\) times the activity at the transversal \(b_k\). It is also the geometric mean of the activities at \(a_i,a_j\). Multiply the indicator inequality by its visible and hidden weights and sum over \(h\). Bound the first indicator product by either factor and apply Cauchy–Schwarz to the second. Reversing bits changes \(r\) to \(1/r\), giving
\[
 \begin{aligned}
   c_{ij}&\le\min(ra,b_k/r)+\sqrt{a_i a_j},\\
   d_{ij}&\le\min(b/r,r a_k)+\sqrt{b_i b_j}.
 \end{aligned}
\]
The two minima use the same \(r\) because the visible site weights apply to every hidden word.

## Summing both orientations

Write \(U=\sum_{i,j}c_{ij}\), \(V=\sum_{i,j}d_{ij}\). The bivariate projection of the cubic is Lorentzian for product site weights, including on the hidden sites. Its normalized coefficients \(a,U/3,V/3,b\) are log-concave without internal zeros. Thus \(U\ge3a^{2/3}b^{1/3}\), \(V\ge3a^{1/3}b^{2/3}\), and \(U+V\ge6\sqrt{ab}\). [Cubic interpolation](sampler-counterexamples.md#a-three-site-probability-inequality)

For \(r\ge1\) the two minimum terms sum to at most \(b_k+\sqrt{b a_k}\). For \(r<1\) they sum to at most \(a_k+\sqrt{a b_k}\). Denote these respective expressions by \(y_k+\sqrt{e_k z_k}\). Thus \(y_k+z_k=a_k+b_k\) and \(e_k\le m=\max(a,b)\). The diagonals contribute \(L\). The terms \(2\sum_{i<j}(\sqrt{a_i a_j}+\sqrt{b_i b_j})\) contribute at most \(2L\). It follows that
\[
 6\sqrt{ab}\le U+V\le 3L+2\sum_{k=1}^3 (y_k+\sqrt{e_k z_k})
             \le 6L+m .
\]
The last step uses \(\sqrt{ez}\le e/6+3z/2\) and \(y+3z/2\le3(y+z)/2\).

For \(m>0\), put \(s=\sqrt{\min(a,b)/m}\). Then \(L/m\ge s-1/6\). Since \(m(1+s^2)+L=1\), the squared affinity is \((1+s)^2/[2(1+s^2+L/m)]\). The claimed bound follows from
\[
      10(1+s^2+s-1/6)-7(1+s)^2=3(s-2/3)^2 .
\]
Both endpoints zero gives affinity zero. Unit activities on the direct sum of the equality-pair matrix \(\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\) and the one-by-one matrix \([1]\) give \(a=b=1/4\) and squared affinity \(1/2\).

## A real cubic attaining three quarters

Set \(O=2\mathbf1\mathbf1^\top/3-I_3\), \(D=[I_3\mid O]\), and
\[
 F(z)=\det(D\operatorname{diag}(z)D^\top)
     =\sum_{|T|=3}\det(D_T)^2\prod_{j\in T} z_j .
\]
Cauchy–Binet gives the expansion. When all variables have positive imaginary parts, the imaginary part of the matrix in the determinant is positive definite because \(D\) has full row rank. Hence \(F\) is stable and Lorentzian. [Brändén and Huh, Proposition 2.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v192-n3-p04-s.pdf)

The matrix \(O\) is symmetric orthogonal with determinant one. Its diagonal entries are \(-1/3\) and its off-diagonal entries are \(2/3\). Its order-two cofactors equal the corresponding entries of \(O\). Thus the twenty coefficients of \(9F\) are 9 at each endpoint, 1 at each of the six mixed transversals and 4 at each of the twelve nontransversals. These coefficients are self-dual under complementation followed by pair interchange. The transversal sum is 24, so \(a=b=3/8\) and \(H^2=3/4\). The two-orientation cubic bound proves optimality over this relaxation. The example violates the binary inequality already at the unnormalized weights, where \(6\sqrt{ab}=54\) and \(6L+\max(a,b)=45\). [Upper bound for the relaxation](symmetric-three-site-affinity.md)

## Full physical second moment

On the connected XOR path with 24 writes of each of \(k\) independent differences, retain three writes per difference. Each reachable clean prefix pins other sites, so each admissible product-weighted component has squared affinity at most \((5/7)^k\) against the observed clean law. For a mixture with weights \(w_j\), summing square roots costs at most \(\sum_j\sqrt{w_j}\) in affinity. The physical marginal dominates the clean law pointwise by \([4(1+u)^{1656k}]^{-1}\) at the fixed strengths, \(0\le u\le2^{-95}\). The projection and Hellinger inequalities therefore give, for any completion on the other physical variables,
\[
  C(\pi,Q)\ge
  \frac{[(7/5)/(1+u)^{3312}]^k}{16(\sum_j\sqrt{w_j})^2}
        \ge \frac{2^{12k/25}}{16(\sum_j\sqrt{w_j})^2}.
\]
For the last inequality let \(n=25\cdot3312\), use \((1+u)^n\le(1-nu)^{-1}\), and check \(7^{25}(2^{95}-n)>2^{12}5^{25}2^{95}\). A mixture of \(R\) components satisfies \((\sum_j\sqrt{w_j})^2\le R\). This establishes the physical bound at every hidden cut rank. Allowing an arbitrary joint hidden weight changes the class and removes the Lorentzian interpolation used above. [Physical transfer](sampler-counterexamples.md#independent-check-of-the-conditional-triple-transfer) · [Joint hidden weights and the cut rank](cut-rank-of-projected-terminal-laws.md)

The exact checker verifies 21,312 oriented binary exchange identities on 3,552 hidden fibers, 7,104 weighted exchange bounds on 1,184 marginals, all twenty real determinants, the binary lower example and the physical exponent. It enumerates every symmetric matrix on three and four sites and also exercises twists, hard hidden pins and larger matrices with a fixed random seed. [Reproducer](../experiments/binary_three_site_exchange_gap.py)
