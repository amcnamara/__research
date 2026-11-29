# Kernel proof of the two-bank native loss on the public Pauli SAT gap

At twelve qubits the optimized loss fraction exceeds \(3/32+2/10^6\) under the two estimates on the printed source stated below. The proof checks the expectation of two fifteen-row banks with arbitrary, possibly unequal real biases. Its global inequality and the final weighted comparison compile at trust zero. The source of the two estimates is the complete folded reduction. Its thirty-five-qubit regularization uses a different tilted expectation. [Original reduction and the two expectations](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md) · [Lean declarations](../lean/PauliBankTriangleCertificate.lean)

## The cost of optimizing one pivot

Condition on the base pivot and Pauli direction. A fair-marginal pair of signed literals with correlation \(x\) is doubly false with probability \((1+x)/4\). Let \(I\) and \(J\) be independent binomial counts with fifteen trials and success probabilities \((1+x)/4\) and \((1+y)/4\). The two choices of the pivot lose \(I\) or \(J\) clauses among thirty, so their optimized loss fraction has expectation \(G(x,y)=\mathbb E[\min(I,J)]/30\). The common fair pivot sign changes both biases together. Its average is
\[
 G_*(x,y)=\tfrac12[G(x,y)+G(-x,-y)].
\]
Lean scores the actual signed OR rows for both choices of the pivot. Summing the independent hit-record masses over all subsets of fifteen slots of a given size gives the binomial law. The proof derives its hit probability from the four joint literal masses, then verifies normalization, the cost identity, and invariance under bank exchange and simultaneous sign reversal. Separate sign draws change the score. At \((1,-1)\) the common-sign cost is zero, whereas the average over two independent signs is \(57414019/1073741824>1/20\). Lean also evaluates the unequal pairs \((1/3,-2/5)\) and \((1/3,2/5)\) exactly. [Literal clauses and independent records](../lean/PauliBankLiteralRows.lean) · [Binomial expectation](../lean/TwoBankNativeCost.lean) · [Rational controls](../lean/PauliBankBiasControls.lean)

## A sharp inequality on the whole square

Put \(U=27065987806868645\), \(S=44814046060476615\), \(\mu=U/2^{58}\) and \(C=S/2^{58}\). For every \(x,y\in[-1,1]\),
\[
 G_*(x,y)\ \ge\ \mu-\frac C2(x^2+y^2).
\]
Bank exchange and simultaneous sign reversal allow \(x\ge |y|\). The two remaining triangles have \(m=r+s+w>0\), \(r,s,w\ge0\), \(x=(r+s)/m\), \(y=\sigma r/m\), \(\sigma\in\{-1,1\}\). Write \(A(x,y)\) for the unnormalized numerator of \(G\), namely \(30\cdot 4^{30}G(x,y)\). On either triangle the desired comparison, multiplied by \(60\cdot4^{30}m^{30}\), has positive sides
\[
\begin{split}
 P &=m^{30}\big[A(x,y)+A(-x,-y)\big]
       +120S\big[(r+s)^2+r^2\big]m^{28},\\
 Q &=240U m^{30}.
\end{split}
\]
Every hit and miss factor after homogenization is a linear form with nonnegative integer coefficients. In each triangle, each of the 496 coefficients of \(P\) dominates its counterpart in \(Q\). Three comparisons are equalities on the same-sign triangle and seven on the opposite-sign triangle. This proves the inequality through the diagonal, edges and origin. [Homogenization](../lean/PauliBankTriangleGeometry.lean) · [Reduction from the square](../lean/PauliBankCutoffTransfer.lean)

The kernel checks the comparison without importing a generated vector of coefficients. The sums of the coefficients of each side are below \(b=2^{128}\). Evaluating a homogeneous integer polynomial at \(r=b^{31},s=b,w=1\) puts its \(r^i s^j w^{30-i-j}\) coefficient at digit \(31i+j\). The verified extraction lemma uses positivity and the mass bound to exclude carries. Two exact integer decisions compare all digits of the 119103-bit and 119104-bit packed values. An independent reconstruction obtains the coefficients from \(\mathbb E\min(I,J)=\sum_{\ell=1}^{15}\Pr(I\ge\ell)\Pr(J\ge\ell)\); it verifies all 1,984 recovered digits, 52 barycentric values and 289 unequal-or-equal grid values. [Digit lemma](../lean/PackedTriangleComparison.lean) · [Positive coefficient masses](../lean/PauliBankPositiveMass.lean) · [Packed comparisons](../lean/PauliBankPackedNumbers.lean) · [Independent tail expansion](../experiments/check_lean_two_bank_native_margin.py)

The slope is necessary. Write \(b_i={15\choose i}3^{15-i}/4^{15}\), \(\ell_i=(4i-15)/3\), and \(q_i=((4i-15)^2-8i-15)/18\). In the hit-count law at bias \(x\), the coefficients through second order are \(b_i(1+\ell_i x+q_i x^2)\). Thus the coefficient of \(x^2\) in \(G_*(x,-x)\) is
\[
 \frac1{30}\sum_{i,j=0}^{15} b_i b_j\min(i,j)(q_i+q_j-\ell_i\ell_j)
 =-44814046060476615/2^{58}.
\]
The finite sum is evaluated from these formulas in the independent checker. A smaller slope fails near the origin. The kernel proof establishes sufficiency at this exact slope. [Exact anti-diagonal expansion](../experiments/check_lean_two_bank_native_margin.py)

## Transfer to the native cutoff

The final declaration quantifies over every finite probability law of \((x_i,y_i)\) in the bias square, with nonnegative weights \(w_i\). Its two source premises are
\[
 \sum_i w_i(x_i^2+y_i^2)/2 \le 4/2^{12},\qquad
 L_{\rm native}\ge\sum_i w_i G_*(x_i,y_i)-2^{-54}.
\]
The first comes from the Pauli quartic estimate at each bank. The second accounts for the discarded ordinary correlations, conditioning the copy indices, and the finite printing and connector allowances in the complete NO reduction. With its original choice \(\xi\le2^{-53}\), their combined fractional-loss cost is at most \(\xi/2\). Here the native loss fraction uses the original thirty ordinary clauses per star as its denominator. The two microscopic printers preserve the minimum absolute loss at the original cutoff. [Source transfer and normalization](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md) · [Microscopic loss identity](sat-loss-at-five-row-private-junctions.md)

Weighting the real-square inequality gives
\[
 L_{\rm native}\ge \mu-C/1024-2^{-54}
 =\frac{27670757468172999481}{295147905179352825856}.
\]
The excess above \(3/32\) is \(0.0000021730041020698506\ldots\). Lean concludes the strict advertised margin. The quartic trace estimate, folded SAT soundness and signed-socket tilt retain their respective source proofs. [Formal weighted comparison](../lean/PauliBankTriangleCertificate.lean)

## Reproducing the proof

Use Lean 4.19.0 and a Lake project with built mathlib at commit **c44e0c8ee63ca166450922a373c7409c5d26b00b**. Run the following from a fresh checkout. Supply the matching Lake executable through the optional argument if it is outside the search path.

```sh
python3 -B experiments/verify_two_bank_lean_certificate.py --lake-project /path/to/project
python3 -B experiments/check_lean_two_bank_native_margin.py
python3 -B experiments/check_a_public_pauli_table_on_the_full_folded_sat_gap.py
```

The first command rebuilds all ten local modules into an empty temporary directory with **--trust=0**. It requires the axiom reports for **binomial_cost**, **two_bank_minorant**, **twelve_qubit_native_margin**, **unequal_signs**, **optimized_literal_loss** and **counted_bernoulli_records** to contain exactly **[propext, Classical.choice, Quot.sound]**. The third command replays the parent folded and Pauli controls and uses NumPy. [Cold build driver](../experiments/verify_two_bank_lean_certificate.py) · [Parent finite checks](../experiments/check_a_public_pauli_table_on_the_full_folded_sat_gap.py)
