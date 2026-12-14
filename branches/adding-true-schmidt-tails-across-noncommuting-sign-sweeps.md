# Adding true Schmidt tails across noncommuting sign sweeps

The [rational dense-sign sampler](compressing-many-dense-sign-phases-under-a-true-state-tail-bound.md) can use a **single sum of squared true tails** over its entire unitary trajectory. Its thresholds, bit budget and calls to the sign learner are unchanged. This permits some cuts to exceed the former individual tolerance by a factor growing with the number of steps.

Use the same ordered $n$ qubits, $m$ steps, real cut rank bound on the signs, supplied rational matrix-product input and one-site gates as in that result. Take $`m,n,r\ge1`$ and $`0\lt\epsilon\le1`$. At step end $j$, let $`s_{ji}`$ be the Frobenius tail after the largest $r$ singular values of the true normalized state across the cut after site $i$. It suffices that

```math
 \sum_{j=1}^{m}\sum_{i=1}^{n-1}s_{ji}^2\le(\epsilon/32)^2 .
```

The old bound $`s_{ji}\le\alpha=\epsilon/(128mn)`$ implies this condition. The algorithm does not test it. The conclusion is a bounded-time classical sampler within total variation $`\epsilon`$ for the final output, including subsequent classical verification, in time polynomial in the input size, $r$ and $`1/\epsilon`$ at fixed real cut rank. This is a conditional simulation of the specified circuit class. There is no assumption here that such a circuit produces satisfying assignments.

## Two orthogonal splits

[Oseledets, Theorem 2.2](https://doi.org/10.1137/090752286) bounds tensor-train SVD error by the square root of the sum of squared unfolding errors for a single tensor. The [earlier sequential projection estimate](sequential-projection-disturbance.md#splitting-the-interval-between-the-endpoints) uses orthogonality when projecting a perturbed input about a reference. Here the sweep computes a left span from the approximate input without using its best rank truncation. The charged tails belong to different true states and need not have compatible singular directions. One more split on the right prevents these tails from adding linearly.

At one cut write the truth as $X$, the working matrix as $S$, $`E=S-X`$ and $`e=\|E\|_F`$. Let $P$ be the computed left orthogonal projector, $`R=I-P`$, with $`\|RS\|_{\mathrm{op}}\le\tau`$. For analysis take any right orthogonal projector $Q$ of rank at most $r$. Put $`s=\|X(I-Q)\|_F`$ and $`b=\sqrt r\,\tau`$. The kept and removed left pieces are orthogonal, as are the two right pieces in the removed space. Thus

```math
 \begin{aligned}
 \|PS-X\|_F^2
 &=\|PE\|_F^2+\|RXQ\|_F^2+\|RX(I-Q)\|_F^2\\[0pt]
 &\le\|PE\|_F^2+(\|REQ\|_F+b)^2+s^2\\[0pt]
 &\le(e+b)^2+s^2 .
 \end{aligned}
```

In the middle line use $`RXQ=RSQ-REQ`$ with $`\|RSQ\|_F\le b`$ by rank. The last line uses $`\|PE\|_F^2+\|REQ\|_F^2\le e^2`$. Choosing the best right projector gives the stated true tail. No matrix used to apply the projection requires this choice.

Index the operations in execution order by $h$. At each projection use this bound. At any step costing additive vector error $`b_h`$, including the last-site rounding, set $`s_h=0`$. An exact unitary has both charges zero. If $`e_{h+1}^2\le(e_h+b_h)^2+s_h^2`$, then for $`B_h=e_0+\sum_{u\lt h} b_u`$ we have

```math
 (e_{h+1}-B_{h+1})_+^2
 \le(e_h-B_h)_+^2+s_h^2,\qquad
 e_M\le e_0+\sum_{h\lt M}b_h+\sqrt{\sum_{h\lt M}s_h^2}.
```

Indeed the positive excess can only increase when the new error is larger than the prior error plus its charge. In that case subtracting the same nonnegative allowance from the two quantities before squaring their positive parts can only reduce the increase. The [Lean proof](../lean/TrueSchmidtTailAccumulation.lean) `TrueSchmidtTailAccumulation.step` and `total` verifies the scalar recurrence and its accumulation for arbitrary lengths. Lean 4.19 at trust zero reports `propext`, `Classical.choice` and `Quot.sound`. The matrix and bit estimates are separate arguments.

## Why the actual threshold suffices

Keep $`\tau=\alpha/\lceil\sqrt r\rceil`$. In particular $`b\le\alpha`$ at each cut. I checked the following features of [the original sweep](../experiments/compressing_many_dense_sign_phases_under_a_true_state_tail_bound.py) against the residual required above.

* The coordinate search uses the physical Gram matrix $`G=W^*W`$. With eigenvalues in the interval from one half to three halves, the squared overlaps of the $d$ seed columns with a normalized top residual direction sum to at least one half. For top covariance eigenvalue $`\lambda\gt\tau^2`$, a seed with squared overlap at least $`1/(2d)`$ has low-to-top mass ratio at most $`3d/4^h`$ after $h$ powers, counting as low only eigenvalues below $`\lambda/2`$. The tested power count exceeds or equals $`\lceil\log_2(16d)\rceil`$. Hence some seed passes the quarter-threshold Rayleigh test. Early stopping on residual trace at most $`\tau^2`$ is safe, including equality.
* The physical perturbation of a rounded column is at most $`\tau^2/(256d)`$. Orthogonalizing it for the analysis and using the norm-two input guard costs at most $`16\tau^2/(256d)`$ in Rayleigh quotient. Thus the captured mass still increases by at least $`\tau^2/8`$, bounding the width by $`32/\tau^2`$. The exact projector onto the rounded columns uses their actual Gram inverse. Its carry is computed after rounding. The unrounded powered vectors never enter the next inverse.
* At every cut the dyadic grid, the number of powers and the Gram dimension are the original ones. In particular, each successive Gram uses only earlier rounded core columns. Clearing a common denominator per transfer in one sweep adds polynomially many bits, and the final core rounding resets the stored size. This uses the [original rational cost argument](compressing-many-dense-sign-phases-under-a-true-state-tail-bound.md#rational-transfer-and-length-control). No extra precision depending on spectral ties or true singular vectors is used.

On good panel draws the original initial, gate, projection and final rounding allowances now sum to at most $`\alpha+m(2\alpha+(n-1)\alpha+\alpha)\le 4mn\alpha=\epsilon/32`$. With the squared-tail condition the vector distance through every partial sweep is at most $`\epsilon/16`$. All norm guards therefore hold, and an empty span meeting the required residual bound would contradict the same estimate for its zero output. Final normalization costs at most twice the vector distance in total variation. The two original allowances of $`\epsilon/8`$ for panel failure and finite-bit coupling still fit. Off the promise the original polynomial stops and fallback word remain in force.

## Sharpness of the squared-tail coefficient

Already at a single projection, set $`\tau=1/k`$, $`z=\tau/6`$ and $`u=kz^2`$ for an integer $`k\ge16`$. Take $`X=S`$ diagonal with leading entry $`(1-u)/(1+u)`$ and $k$ further entries $`2z/(1+u)`$. This is a rational unit vector in Frobenius norm. With the identity basis the search takes the leading coordinate and stops. Every other squared singular value is below the quarter threshold. The resulting squared error is precisely the squared rank-one tail $`s^2=4kz^2/(1+u)^2`$. Since $`\tau^2/s^2\to0`$, a coefficient strictly below one on $`s^2`$ in the single-cut recurrence cannot work with the stated rank-one charge. This is a projection example, independent of any promise about a whole circuit.

## Exact controls

The [independent checker](../experiments/checking_schmidt_residuals_on_noncommuting_sign_sweeps.py) calls the original real rational `span` and `sweep`, reconstructs physical projectors and certifies the residual operator bound by exact Schur complements. It computes the gates explicitly for the small control. The learner's probability guarantee is granted.

* At threshold $`1/16`$ take one unit singular value and seven equal to half the threshold plus an offset. Offsets $`-2^{-80},0,2^{-80}`$ give retained dimensions one, four and five. At equality the residual trace stop leaves exactly four discarded directions. Nearly collinear incoming coefficient rows through 128 bits also pass with the physical Gram at its lower endpoint and a separate shear.
* Use four qubits and eight phases. Flip a word's sign when its number of pairs of ones reaches the cyclic threshold one, two or three. Then rotate the first qubit by the rational orthogonal matrix with first row $`(3/5,4/5)`$ and flip one of the other three. The seven consecutive pairs of middle projectors all fail to commute.
* At $`\epsilon=1/2`$ and $`r=1`$ the common thresholds are $`\alpha=\tau=1/8192`$. Positive two-column Gram minors certify a first-cut tail above $`\alpha`$ after each phase, and tails above $`11\alpha`$ at every other cut. The latter sixteen alone cost more than $`\epsilon/32`$ if added linearly. Explicit rank-one right projectors certify a total squared tail below .000051514, less than $`(\epsilon/32)^2`$. All 24 projected errors obey the accumulated bound and the stored bond reaches two. Direct comparison of all sixteen normalized word probabilities gives total variation below $`6.73\cdot10^{-8}`$.

The new comparison relaxes the promise at the same rank parameter. It does not rule out meeting the former promise by increasing the rank. Adaptive measurement histories and changing site orders are separate questions.
