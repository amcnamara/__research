# A frozen boundary preserves the exponential score through walk releases

The [moment comparison for growing numbers of released partners](growing-numbers-of-released-partners-in-a-signed-sat-walk.md) survives shared exterior spins. It is two-sided, and the coefficient 32 there can be replaced by $`2\sinh(15\lambda/2)/15`$. This is sharp for the instantaneous estimate given only a commutator norm and the range of one score. It does not require integer score levels.

For the single-site heat baths one can also allow a deleted interaction to touch several disjoint balls. The reason is that all the sites it reads inside other balls are frozen by the cut. This observation concerns the boundary step. The other parts of the [spectral comparison](a-spectral-cutoff-for-the-public-walk-without-isolated-rows.md), packing and the signed input law retain their original hypotheses.

## Which terms can change a score

Work after fixing the comparison terms, including the signs of all continuous times. Let $`U(s),U_0(s)`$ be the original and cut unitaries to time $s$ with identical instantaneous operations, and let $S$ be the total absolute duration. Include all ancillas and defer discards. For a score $`F_p`$ supported on ball $p$ write

```math
 V_s=U_0(S)U_0(s)^\dagger,\qquad
 A_p=U_0(S)^\dagger F_p U_0(S),\qquad A=\sum_p A_p .
```

Consider a skew term $K$ deleted from the instantaneous generator. In the interaction picture its term is $`B=U_0(s)^\dagger K U_0(s)`$. The commutator norm with $`A_p`$ is exactly that of $K$ with $`V_s^\dagger F_p V_s`$. Under the original separation, each remaining ball evolves independently of every other region in the cut dynamics. A deleted term meeting only one ball commutes with all the other pulled scores. There is no condition on its commutator with a second deleted term. In particular two terms can depend on the same exterior spin.

Here is a second sufficient condition. Use disjoint balls, the same retained incidence relation throughout and one diagonal score per ball. Include a site and all its co-members of retained rows in the scope of its single-site update, even if some controls are numerically redundant. Drop each update whose scope crosses a region boundary, with the exterior one more region. An update at $j$ acts only on $j$ and is controlled in the computational basis on the other sites of its scope. The retained incidence relation is symmetric. Thus if it reads $k$ in a different ball, the update at $k$ was also deleted. The same holds when $j$ is exterior.

In each ball label a basis state by its bits at sites with deleted updates. All internal generators preserve this label. Product sign pulses preserve it as well. An exterior intervention can be arbitrary on exterior sites and work, with additional controls on the frozen labels. These controls must leave the labels unchanged and act as identity on the remaining degrees of freedom inside the balls. This includes a freshly dilated conditional redraw targeted outside which uses frozen bits as controls.

Propagate one score backwards under the cut suffix. It starts diagonal, supported on its own ball and block diagonal by the label. Conjugation by internal evolution or on-site signs preserves both properties. On every other operation the score commutes with the operation. Indeed, if $C$ is the ball observable, $`p(x)`$ the label of its basis state $x$ and $`b(p(x))`$ the controlled operation on the complement, the two product blocks between $x$ and $y$ are

```math
 C_{xy} b(p(y)) \qquad\text{and}\qquad b(p(x)) C_{xy}.
```

They agree because $`C_{xy}=0`$ unless the labels match. This proves the backward claim, including for time-dependent evolution by composition or a norm limit. Now the same calculation applies to every deleted term targeted outside this ball. Thus only the ball containing the target can incur any commutator cost. A term targeted in the exterior contributes zero.

The [Lean check](../lean/FrozenBoundaryScore.lean) proves the finite matrix steps `FrozenBoundaryScore.pullback` and `FrozenBoundaryScore.commutes` for arbitrary finite basis sets, complex matrices preserving labels, diagonal scores and arbitrary controlled matrices. Lean 4.19 at trust zero reports only `propext`, `Classical.choice` and `Quot.sound`. The geometric and analytic arguments here are separate.

## An operator estimate in both directions

Write $`y(s)=U_0(s)^\dagger U(s)y(0)`$. This vector is continuous through all common pulses, and between them its derivative is the sum of the deleted skew terms in the interaction picture acting on it. Take $`D=\exp(-\lambda A/2)`$ with $`\lambda\ge0`$ and set $`v=Dy`$. The contribution of a single $B$ to the derivative of $`\|v\|^2`$ is the quadratic form on $v$ of the Hermitian matrix

```math
 DBD^{-1}-D^{-1}BD .
```

Suppose $B$ commutes with every score except possibly $`A_p`$. The scores commute pairwise, so all other conjugations cancel. Center $`A_p`$ at the midpoint of its spectral interval of diameter $d$. Commuting with $`A_p`$ defines a linear map $`\mathcal L(X)=[A_p,X]`$ of operator norm at most $d$ on matrices with the operator norm. The odd part of the absolutely convergent exponential series gives

```math
 \begin{aligned}
 \|DBD^{-1}-D^{-1}BD\|
 &\le 2\sum_{m\ge0}\frac{(\lambda/2)^{2m+1}}{(2m+1)!}
                  d^{2m}\|[A_p,B]\| \\[0pt]
 &=c_\lambda(d)\|[A_p,B]\|,\qquad
 c_\lambda(d)=\frac{2\sinh(\lambda d/2)}d .
 \end{aligned}
```

Use the limit $`c_\lambda(0)=\lambda`$. The coefficient increases with the diameter. With two levels zero and $d$ and $B$ equal to the imaginary unit times the bit flip, the commutator norm is $d$ and the two Hermitian eigenvalues are $`\pm2\sinh(\lambda d/2)`$. Either extreme is realized by choosing the corresponding $v$ and normalizing $`D^{-1}v`$.

For scores in the interval from zero through fifteen put

```math
 R=c_\lambda(15)\int_0^S\sum_B\|[A,B(s)]\|\,ds,\qquad F=\sum_p F_p.
```

Bounding the absolute logarithmic derivative and integrating gives the operator inequalities

```math
 e^{-R}U_0(S)^\dagger e^{-\lambda F}U_0(S)
 \preceq U(S)^\dagger e^{-\lambda F}U(S)
 \preceq e^R U_0(S)^\dagger e^{-\lambda F}U_0(S).
```

They hold on every input, including a mixed or entangled one. In the original packed regime there are at most $N$ deleted terms at a time, each commutator is $`N^{-\omega(1)}`$ by the short-time propagation bound, and $`S=o(\log N)`$. Thus $`R=o(1)`$. There is no product of losses indexed by the number of pulse times. If a more general interaction genuinely changes several scores, the same series works with their sum and its full spectral diameter. Disjoint interiors alone do not justify using one diameter in that case.

## How the comparison enters a released history

For a fixed schedule the [partner domination argument](a-second-long-walk-after-releasing-the-signed-sat-arc.md#the-original-partner-permits-a-measured-comparison) bounds the total event by its dephased comparison times $`(N+1)^k`$ through $k$ releases. When grouping adaptive histories, first fix the complete schedule including the stopping point. Work selections act only on past work, so commute with future site operations of this fixed schedule. Their combined effect for the group is at most identity. Dropping it gives an upper bound on the unnormalized hit mass. The schedule count and the positive domination in the frequency expansion still cost $`\exp(O(k\log N))`$ as in the original proof.

At a fixed frequency term dephase by averaging all local character pulses. For the swapped load the extra classical redraw can be dilated by keeping the old bit, rotating a fresh bit conditional on the neighbors, and copying the new bit into further work. Its diagonal-channel meaning is required on the mixture, although every pulse choice admits the same unitary dilation. Sum over all outcomes. With a uniform upper bound on $R$ both operator inequalities pass through the positive averaging of those comparison terms. Only the upper bound passes back through the domination steps. Nothing here controls a normalized postselected history or replaces a raw partner by its direction.

## Ordered products on two paths

Run the [dense comparison](../experiments/checking_a_signed_walk_across_two_interacting_boundaries.py) with NumPy. These are small local signed edge tests of the continuous comparison. They do not reproduce the sixty-site geometry. On a path of five or seven sites take the outer two sites at each end as the two balls. Use adjacent signed parity errors, the dyadic weights in cells 2777 and 2778, durations .57 and −.89, and a sign pulse on sites zero, three and four in between. The scores are two plus the left endpoint bit and five minus the right endpoint bit.

The replay computes both effect matrices by ordered multiplication. For $`D_F=\exp(-\lambda F/2)`$, their generalized eigenvalues agree within $`10^{-11}`$ with the squared singular values of $`D_F U(S)U_0(S)^\dagger D_F^{-1}`$. At $`\lambda=.01`$ the two extreme log ratios are approximately $`\pm.00102830`$ on five sites and $`\pm.00037135`$ on seven. The simple analytic bound is .014601 in either direction since only two deleted projectors can contribute, each with commutator norm at most one half by centering both operators.

* On seven sites the deleted updates at two and four both read exterior site three. Every opposite-score commutator checked is below $`10^{-12}`$.
* On five sites the exterior update at two reads both balls. Both commutators vanish within that tolerance. Inserting Hadamards on frozen sites one and three instead of the sign pulse gives both norms above .03639. Those rotations violate the label hypothesis.
* All 32 sign choices on five sites, with and without the exterior redraw dilation, reproduce the dephased operator within $`10^{-12}`$. The test then checks two and 31 alternating continuous stages at both path sizes and at both .01 and $`10^{-5}`$. It propagates the observable backwards and checks it against forward probabilities on the phased hot state. The absolute log ratios through 31 stages at .01 are below .000317 for **all** input states by the computed extremal eigenvalues, up to numerical precision.
