# Coherent readout of a certified full-support syndrome state

One cannot replace a coherent full-support fiber by independent diagonal qudits, even on two sites. A different, efficiently prepared reference works. Sample one public-row-space phase uniformly and apply its sitewise phases to the uniform allowed product. For a ternary matrix of rank $r$ satisfying the original fine bound, any circuit that touches the solution memory at most $r/5$ times, even at addresses in superposition and with arbitrary single-site writes, has almost the same probability for **every** work-register event on this reference as on the ideal fiber. The error is multiplicative and exponentially small in $r$. The actual postcomparison solution has a further exponentially small infidelity. This includes polynomially many copies when the rank dominates the logarithm of their number and the stated touch bounds hold.

## The local density matrix

Fix the full-rank supplied matrix $B$, $`q>2`$, $`r=\mathop{\mathrm{rank}}\nolimits B`$, one forbidden letter per site, allowed product $A$ and a feasible target $b$. Write $`\omega=q-1`$ and $`W=\mathop{\mathrm{row}}\nolimits B`$. Let $`\lvert F_b\rangle`$ be the normalized uniform state on $`A\cap\{By=b\}`$. Fix a nontrivial field-trace additive character $`\chi`$. For $`u\in\mathbb F_q^r`$ write
```math
 \lvert \phi_u\rangle=\bigotimes_i \frac1{\sqrt\omega}\sum_{x\in A_i}
                  \chi((u^\top B)_i x)\lvert x\rangle,\qquad
 \sigma=q^{-r}\sum_u\lvert \phi_u\rangle\!\langle \phi_u\rvert.
```
The random phase is shared across sites. Sampling its label and preparing these single-site states requires polynomial time. Put $`H=\sum_{w\in W\setminus0}\omega^{-|w|}`$ and $`\lambda_b=q^rN_b/|A|`$. The Fourier count gives $`|\lambda_b-1|\le H`$. The original fine quantum coefficient $Q$ satisfies $`H\le Q/(2q^{r+1})`$, since the square of each nonzero row word belongs to the square shortening on its own support. [Classical adaptive literal readouts and this count](short-readouts-of-certified-full-support-witnesses.md) · [Ragavan–Shutty, version 3](https://arxiv.org/abs/2610.00502v3)

For a fixed physical set $I$, let $`\lvert v_s\rangle`$ sum the allowed basis words on $I$ of partial syndrome $s$, without normalization. Let $`n_{\bar I}(z)`$ be the number of allowed exterior words of syndrome $z$ under the original rows. Taking a partial trace and averaging a character give, respectively,
```math
 \rho_I^{(b)}=\sum_s \frac{n_{\bar I}(b-s)}{N_b}\lvert v_s\rangle\!\langle v_s\rvert,
 \qquad
 \sigma_I=\omega^{-|I|}\sum_s\lvert v_s\rangle\!\langle v_s\rvert.
```
Thus these two local states commute and have the same pure direction inside each occupied partial-syndrome block with nonzero exterior count. The optimal fixed-set distinguishing measurement can measure the partial syndrome alone. The trace distance is exactly the classical total variation of those partial-syndrome labels. This is a statement about all POVMs on $I$, including ones with off-diagonal entries. With $`H_{\bar I}=\sum_{w\ne0}\omega^{-|w|_{\bar I}}`$, where $`|w|_{\bar I}`$ counts nonzeros off $I$, Fourier inversion also gives the operator inequalities
```math
 (1-H_{\bar I})\sigma_I\preceq \lambda_b\rho_I^{(b)}\preceq(1+H_{\bar I})\sigma_I,\qquad
 H_{\bar I}\le\omega^{|I|}H .
```
They remain valid if the exterior matrix loses rank, because the count still sums over all the original dual coefficients. Effects supported on the sites touched by a fixed adaptive *classical-address* branch inherit the same likelihood bound.

For eight identical ternary columns and target zero, the two-site off-diagonal entry for $`\lvert 12\rangle,\lvert 21\rangle`$ is $11/43$. The event projecting onto $`(\lvert 12\rangle+\lvert 21\rangle)/\sqrt2`$ has probability $22/43$ on the fiber, $1/2$ on the phase mixture, and $1/4$ on independent diagonal allowed letters. On one nonzero column the phase mixture is diagonal while the unphased state is pure.

## Coherently addressed reads and writes

A charged operation is a unitary on workspace and one physical qudit selected by an address register, permitting an arbitrary coherent superposition of addresses. The target qudit can be changed or swapped into work. Between charged operations any workspace unitary is free. All gates may use the supplied matrix and target. The final effect acts on work; bringing more memory into work counts as further access. Intermediate measurements and classical control may be purified. This model includes coherent value queries to a measured solution word as a special case. Those diagonal, read-only interactions give exactly the law of a classical mixture of stored words. Their comparator is independent uniform allowed letters.

Write $`\Gamma_b=q^{-r/2}\sum_u\overline{\chi(u\cdot b)}\,\phi_u=\sqrt{\lambda_b}F_b`$. For $`a=1/\omega`$, choose $`a\lt k<1`$ and put
```math
       \theta=\frac{k(k-a)}{1-ak},\qquad
       D_t=\sum_{w\in W\setminus0}\min(1,\theta^{-t}k^{|w|}).
```
For every work event $M$ of a $t$-access circuit,
```math
 \boxed{\quad |\lambda_b\Pr_{F_b}(M)-\Pr_\sigma(M)|\ \le\space
                            D_t\Pr_\sigma(M).\quad}
```
This also applies to events of arbitrarily small reference probability.

*Proof.* Run the same circuit on each product component. Absorb the square root of the final effect into its last operation and denote the resulting unnormalized joint vector by $`z_u`$, so $`\|z_u\|^2=p_u`$. It lies in the memory subspace $`P_{u,t}`$ with at most $t$ sites excited away from the local factors of $`\phi_u`$, tensored with workspace. Indeed a charged operation is a sum of operators acting on only one memory factor in each summand. It raises the maximum excitation count by at most one, regardless of the address superposition.

Let $`G_u`$ be the product of single-site operators equal to one on the local phase state and $`\sqrt\theta`$ on its orthogonal complement. On $`P_{u,t}`$ its inverse has norm at most $`\theta^{-t/2}`$. At a site where two row phases differ, the unit states have overlap of absolute value $a$, also with nonzero forbidden letters. If $P,Q'$ are their one-dimensional projectors, the two largest singular values on their span of
```math
 [P+\sqrt\theta(I-P)][Q'+\sqrt\theta(I-Q')]
```
have product $`\theta`$ and difference $`a(1-\theta)`$. This follows from the trace of the squared singular values, $`a^2(1+\theta^2)+2(1-a^2)\theta`$. The larger singular value is $k$ by the definition of $`\theta`$. The other directions contribute singular value $`\theta\le k`$. Unchanged sites contribute norm one. Inserting $`G_u^{-1}G_uG_vG_v^{-1}`$ between the two low-excitation projections therefore yields
```math
 |\langle z_u,z_v\rangle|\le \sqrt{p_up_v}
              \min(1,\theta^{-t}k^{|(u-v)^\top B|}).
```
Expand the work probability on $`\Gamma_b`$. The diagonal average is $`\Pr_\sigma(M)`$. For each fixed nonzero coefficient difference the average of $`\sqrt{p_up_{u+w'}}`$ is at most the average of $`p_u`$ by Cauchy–Schwarz. Summing the bounds with the target phases of modulus one proves the claim. $`\square`$

For $`k=\omega^{-\alpha}`$, $`1/2<\alpha<1`$, Hölder gives
```math
 D_t\le\theta^{-t}(q^r-1)^{1-\alpha}H^\alpha
 \le \theta^{-t}(Q/2)^\alpha q^{-(2\alpha-1)r}.
```
Every fixed field therefore allows a positive linear budget in the rank with exponentially small relative discrepancy when $`Q<1`$. At $q=3$ take $k=3/5$, $`\theta=3/35`$. Then $`\alpha>11/15`$ since $`5^{15}>2^{11}3^{15}`$. For $`t\le r/5`$ one has $`D_t\le(35^3/3^{10})^{r/15}`$, with base strictly below one. Normalizing the event changes its relative discrepancy by at most $`(D_t+H)/(1-H)`$.

For $`\ell`$ independent copies with fixed hard per-copy budgets $`t_j`$, the excitation argument bounds the overlap by the product of the corresponding factors on the copies whose phases differ. Summing gives $`\prod_j(1+D_{t_j})-1`$ with normalization $`\lambda_b^\ell`$. Joint work registers and final joint effects are allowed. If only a total budget $t$ is supplied, the same scalar filter on all memory sites costs $`\theta^{-t}`$ once and gives $`\theta^{-t}[(1+\sum_{w\ne0}k^{|w|})^\ell-1]`$. These variants impose the access bound on the circuit itself, including each coherent branch.

## Relation to the implemented search

The earlier erasure calculation gives squared overlap $`f=p/\lambda_b`$ of the actual accepted state, including work, with $`F_b`$ and clean work. For the specified circuit under $`Q<1`$, $`1-f\le Q/q^r`$. For any event the norm triangle inequality gives
```math
 \sqrt{\Pr_{\rm actual}(M)}
 \le \sqrt f\,\sqrt{\Pr_{F_b}(M)}+\sqrt{1-f}.
```
An implementation with a prescribed cap and trace error adds its chosen error to event probabilities, treating a timeout as failure. If a single accepted output has inverse-polynomial verified success $`\gamma`$ and $`Q/q^r\ll\gamma`$, the product-phase reference retains inverse-polynomial success for the bounded readout whenever $`D_t`$ is polynomially bounded and $`H<1`$ stays bounded away from one. For $`\ell`$ independent accepted preparations the squared overlap is $`f^\ell`$ and the error debit is at most $`\ell Q/q^r`$. This improves the generic high-success debit in the previous literal analysis by using the common erasure projector. The reference is a quantum product-state preparation. A computational-basis oracle on it is classically samplable; an arbitrary coherent workspace can still require quantum computation. [Exact conditional fidelity](the-erasure-projector-and-a-decision-test-for-quantum-syndrome-search.md) · [Earlier literal decoder and scope](short-readouts-of-certified-full-support-witnesses.md)

For a matching order-of-growth test, take $r$ ternary coordinate directions each repeated $L=6r$ times and target zero. Here $`Q=2\cdot3^r[(1+6/2^L)^r-1]`$ is exponentially small. Reading one complete block and checking its ternary sum accepts with certainty under the ideal fiber. The reference accepts at $(1+2(-1/2)^L)/3$. This needs only $O(r)$ ordinary charged accesses. The locality theorem specifically uses the original fine coefficient or its displayed weight-enumerator substitute. The logarithmic-repetition systems admitted by the sharper preparation theorem can already be distinguished by reading one logarithmic-size block.

The checker evaluates 1,684 reduced states with 936,256 matrix entries and 3,926 nonzero strictly upper-triangular entries. It tests 84 excitation projections, 684 postselected overlaps and 84 actual coherent-memory outcome comparisons using address mixing and single-site writes. Twenty-four resulting relative ceilings are below one. It checks three exact filter parameters, ten linear-radius controls and the two-site Bell event. [Circuit and density-matrix replay](../experiments/check_coherent_readout_on_certified_syndrome_states.py)
