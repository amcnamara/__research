# The signed-socket exponent at thirty-five Pauli qubits

The thirty-five-qubit regular SAT reduction clears its claimed exponent after charging every exterior clone word. With the original signed degree \(D=3{,}571{,}320\) and total variation allowance \(2^{-53}\), an independent rational enclosure gives a per-star rate above \(2.262629599105\cdot10^{-12}\). Lean proves the advertised \(2.2\cdot10^{-12}\) even with allowance \(2^{-44}\). The inputs from the reduction are its quartic squared-bias estimate and the stated total perturbation bound for every independently biased base assignment. [Formal rate and assumptions](../lean/PauliSocketThirtyFive.lean) · [Folded reduction](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md)

## Counting false literals in a star

Fix a base pivot, direction and common sign. Each bank has fifteen independent literal pairs. If both literals are marginally fair and their correlation is \(x\), the pair agrees with probability \((1+x)/2\). Within each agreement status the two orientations are equiprobable. Write \(m,n\) for the counts of equal pairs across the two banks, with respective biases \(x,y\). Given these counts, the numbers \(i,j\) of doubly false pairs are independent fair binomials of sizes \(m,n\). Optimizing the pivot loses \(F=\min(i,j)\) rows. The total number of false exterior literals is \(B=30-m-n+2(i+j)\). The kernel verifies both identities on all Boolean records, the four-atom probability identities, and the count of fair orientations on any chosen equal set. [Literal exponents](../lean/PauliSocketLiteralCounts.lean) · [Equal-pair law](../lean/PauliSocketEqualPairs.lean)

Use the original rational tilts \(z=994972537353826466283963/10^{24}\) and \(u=1001150902242120987965758/10^{24}\). Let \(H(x,y)=\mathbb E[z^F u^{B-30}]\). A common fair pivot sign gives \(H_*=(H(x,y)+H(-x,-y))/2\). The two banks can have unequal biases. At \((1/3,-2/5)\), this average is \(0.988757237572877\ldots\). At \((1,-1)\), the pivot always loses zero rows and the false-count factor has expectation \(((u+u^{-1})/2)^{15}>1\). [Full-size rational controls](../experiments/check_two_tilt_socket_margin_with_equal_pairs.py)

## The inequality at the exact origin

For every \(x,y\in[-1,1]\),
\[
 H_*(x,y)\le H(0,0)+0.023235\,(x^2+y^2)/2.
\]
To bound the conditional rational weights, put \(U=2^{60}\) and round each scalar price \(p=z^F u^{B-30}\) to \((\lfloor Up\rfloor+1)/U\). Every rounded cell given \(m,n\) exceeds its true value by at most \(1/U\). The rounded expectation \(\widehat H_*\) satisfies the centered inequality with slope \(c=23234901/10^9\). Its origin is exactly \(1310503313758280116689834344057619972/2^{120}\). [Conditional weights](../lean/PauliSocketEqualPairs.lean) · [Full real square](../lean/PauliSocketTiltEnvelope.lean)

Bank exchange and common sign reversal reduce the square to the two triangles \(x=(r+s)/(r+s+w)\), \(y=\pm r/(r+s+w)\), with nonnegative barycentric coordinates. After clearing denominators both sides of each rounded inequality have nonnegative homogeneous integer coefficients of degree thirty. Their coefficient sums are below \(2^{256}\). Evaluation at \((r,s,w)=((2^{256})^{31},2^{256},1)\) encodes the coefficient of \(r^i s^j w^{30-i-j}\) in digit \(31i+j\). The kernel verifies all 496 digit comparisons on each triangle. Both lower polynomials have 238,231-bit encodings and each comparison has three ties. [Geometry](../lean/PauliSocketTiltGeometry.lean) · [Digit certificates](../lean/PauliSocketTiltDigits.lean)

The rounding error can be removed at the origin. For a fixed equal-pair pattern, let \(p,q\) be its likelihood ratios relative to the center at the two opposite common signs. Their product is
\[
 h=(1-x^2)^{15}(1-y^2)^{15}.
\]
Thus \((p+q)/2\ge\sqrt h\ge h\ge1-15(x^2+y^2)\). Summing against the nonnegative cell residuals gives \(R(x,y)\ge R(0,0)-15(x^2+y^2)/U\), where \(R=\widehat H_*-H_*\). Subtract this lower bound from the rounded upper envelope. The resulting slope \(c+30/U\) is smaller than \(0.023235\), including arbitrarily close to zero. [Reflection argument](../lean/PauliSocketCenterResidual.lean) · [Exact centered envelope](../lean/PauliSocketThirtyFive.lean)

## Which losses enter the rate

Let \(P\) be the number of stars after replication, and let \(A\) be their mean unconditioned tilted mass for a fixed clone word. With \(w_j\) the distribution of the base pivot and direction, the two source premises are
\[
 \sum_j w_j(x_j^2+y_j^2)/2\le4/2^{35},\qquad
 A\le\sum_j w_j H_*(x_j,y_j)+u^{30}\xi.
\]
The score takes values between zero and \(u^{30}\). The parameter \(\xi\) pays for the discarded ordinary correlations, copy-index errors, finite printing and the combined connector and calibration mass. Applying the envelope gives \(A\le M=\widehat H_*(0,0)+4(0.023235)/2^{35}+u^{30}\xi\). For \(b_0=3/32+10^{-12}\), the rate after all \(2^{60P/D}\) clone words is at least
\[
 30b_0\log z-\log M-60\log(2)/D.
\]
The table gives outward intervals for this specific expression, in units of \(10^{-12}\). [Logarithmic certificate](../lean/PauliSocketTiltParameters.lean) · [Independent rational series](../experiments/check_two_tilt_socket_margin_with_equal_pairs.py)

| Combined perturbation \(\xi\) | Per-star rate times \(10^{12}\) |
| --- | --- |
| \(2^{-53}\) | \([2.262629599105,\ 2.262629599110]\) |
| \(2^{-44}\) | \([2.203066295310,\ 2.203066295316]\) |
| \(2^{-43}\) | \([2.143386429278,\ 2.143386429283]\) |
| \(2^{-38}\) | \([-1.556765264749,\ -1.556765264743]\) |

In a signed group of size \(S\) with \(k\) false sockets, uniform matching gives independent Bernoulli-\(k/S\) bits conditioned on their total being \(k\). The binomial adjacent-weight identity proves that \(k\) is a mode, including \(k=0,S\). Its probability is at least \(1/(S+1)\). For \(G\) signed groups the inverse conditioning probability is at most \((1+60P)^G\). Each exterior clone has exactly \(D/2\) sockets of each sign. Consequently \(\sum_e(B_e-30)=0\) for every clone word on this conditioning event. Distinct base exterior types at the sixty positions of each star allow the independently biased base assignment in the two premises above. [All integer group sizes in Lean](../lean/PauliSocketBinomialMode.lean) · [Signed matching and transfer](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md)

On the event of at most \(30Pb_0\) optimized failures, the product of the tilted scores is at least \(z^{30Pb_0}\) after conditioning. Before conditioning, independent stars and arithmetic–geometric mean bound its expectation by \(A^P\). Markov's inequality and the clone union bound give \((1+60P)^G\exp[-P\,\mathrm{rate}(A)]\), using a uniform lower rate over clone words. Each pivot choice was already optimized. Replicate until \(P(2.2\cdot10^{-12})\ge4+G\log(1+60P)\). Since \(G\) is measured before replication, the size requirement is polynomial. Lean bounds the resulting probability by \(1/16\). [Finite probability transfer](../lean/PauliSocketThirtyFive.lean)

The original capped shuffle and short-cycle test each spend at most \(1/16\). Fewer than \(2\tau P\) same-signed-type switches, with \(\tau=2^{-48}\), repair short cycles and connect components. A swap between opposite truth values can increase one row's loss and decrease another's for a fixed word, costing at most one optimized failure in the unfavorable direction. The normalized loss remains above \(b_0-\tau/15>3/32+99/10^{14}\) on the good event. Both microscopic printers preserve the absolute minimum and cutoff, and the fallback preserves YES completeness. The parent theorem states NO success of at least \(3/4\). The constructive step towards the project's conditional objective is a uniform polynomial-time quantum procedure producing a passing Boolean word on every reduced YES. [Repair proof and failure allocations](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md) · [Source theorem and native scope](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md)

## Reproduction

Use Lean 4.19.0 with mathlib at **c44e0c8ee63ca166450922a373c7409c5d26b00b**. The first command rebuilds twenty local modules in an empty directory with **--trust=0**. It checks eighteen axiom reports, each exactly **[propext, Classical.choice, Quot.sound]**, including **PauliSocket.two_tilt_envelope**, **PauliSocket.thirty_five_qubit_rate**, **PauliSocket.signed_mode_cost** and **PauliSocket.after_conditioning**. The Lean transfer takes the stated folded and quartic inputs and the probability estimate for the fixed-count experiment. The original reduction supplies the graph construction and switch guarantee. [Build driver](../experiments/verify_two_bank_lean_certificate.py)

~~~sh
python3 -B experiments/verify_two_bank_lean_certificate.py --socket-tilt --lake-project /path/to/project
python3 -B experiments/check_two_tilt_socket_margin_with_equal_pairs.py
python3 -B experiments/check_a_public_pauli_table_on_the_full_folded_sat_gap.py
python3 -B experiments/check_exact_exterior_sign_balance_on_the_complete_pivot_reduction.py
~~~

The independent literal test covers all 1,536 two-slot words over its signed environments, 1,274 exact signed-group modes, all 256 full conditional cells, and 52 full-bank barycentric evaluations. The parent controls include both honest microscopic outputs, with 20,520 and 27,000 scored rows. The asymptotic NO statement uses polynomial replication and the displayed concentration bound. [Literal and rate tests](../experiments/check_two_tilt_socket_margin_with_equal_pairs.py) · [Parent printer controls](../experiments/check_a_public_pauli_table_on_the_full_folded_sat_gap.py)
