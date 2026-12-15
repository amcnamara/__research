# The entropy of the messages after a cubic challenge

[Rare joint quantum memory](charging-wire-entropy-with-rare-joint-quantum-advice.md) can be charged by combining the true-state triangular cutoff with two orientations of an ordered product. This extension uses a separate comparison law only for those products.

[Conditional information with a reference](information-received-after-a-late-cubic-parity-challenge.md) has the same order on independent uniform flags of full rank. The two directions of the coherent return have equal marginal entropy and can differ in conditional information.

For the [late parity test](one-late-parity-of-the-cube-with-only-local-answers.md), allow any finite number of quantum messages **after** the challenge. Charge the marginal von Neumann entropy of each actual wire at each cut crossed. With spread $h$, bias $`\beta`$ and small input tails, this costs $`\Omega(\beta^2 h^2)`$ bits on retained runs. On independent uniform input flags a coherent return attains this order even for inverse-polynomial bias. The square is necessary. With messages allowed only **before** retention, the corresponding order on attempted runs is $`p\beta h^2`$ in the same polynomial regime.

These prices use base-two entropy. They do not assert a protocol transmitting that many qubits. [Touchette, v1 Definition 8 and Theorem 2](https://arxiv.org/pdf/1404.3733v1#page=15) use conditional mutual information with a reference and amortized channel simulation. [Anshu, Garg, Harrow and Yao, v3 Theorem 5.3](https://arxiv.org/pdf/1605.04601v3#page=35) lower-bound expected communication for state redistribution. Grant both comparisons. Here the approximation is a sum of product maps on a single execution, with a prescribed input for the error bound. It need not give a distributed implementation. The [earlier wire projections](what-the-quantum-messages-actually-carry-before-a-cubic-filter.md) can price discarded marginal mass individually. Giving every wire its own dimension allowance can spend that allowance once per round.

## A single cutoff across all messages

Across one cut, consider a finite protocol of local isometries and wire transmissions on a fixed schedule. Keep all work and purify the prescribed input as $`\psi`$, including any inaccessible reference. The unmodified protocol is an isometry $W$. Let $S$ be the sum of the entropies of all transmitted registers at their respective send times on this input.

For any real $`L\gt0`$ there is a contraction $`W_L`$, expressible as a sum of fewer than $`2^L`$ products of left and right contractions, with

```math
 \|(W-W_L)\psi\|^2\le S/L .
 \qquad (1)
```

All maps act trivially on the reference. The contraction bound is on **every input**. The squared error uses the one specified input. There is no round factor.

For each transmitted register use the eigenbasis of its true density matrix $`\rho`$. Assign eigenvector $i$ the nonnegative cost $`c_i=-\log_2\lambda_i`$ for positive eigenvalue $`\lambda_i`$. Assign cost $L$ to a zero eigenvalue. Insert phases $`\exp(itc_i)`$ at transmission, using the same real parameter $t$ throughout. This does not measure the wires. The resulting isometry is a finite sum

```math
 W(t)=\sum_\omega e^{it\omega}W_\omega,\qquad W(0)=W .
```

Here $`\omega`$ is the sum of the costs for one sequence of wire indices. Each sequence gives a product of local contractions by specifying the output bra at every sender and the input ket at every receiver. Group equal frequencies. For any input $z$, put $`v_\omega=W_\omega z`$. Constancy of the squared norm in $t$ implies

```math
 \sum_{\omega-\nu=d}\langle v_\nu,v_\omega\rangle=0
 \quad\text{for every } d\ne0 .
 \qquad (2)
```

Indeed one may multiply by the opposite phase and average over intervals tending to infinite length. No lattice assumption is needed. For $`z=\psi`$, differentiating at zero gives

```math
 {\rm Re}\left\langle W\psi,\sum_\omega\omega W_\omega\psi\right\rangle
 = \sum_{\rm sends}\sum_i\lambda_i c_i=S .
```

In each derivative term, the later unmodified isometries cancel against their adjoints, leaving the actual state just before that send. The two frequencies of a pair can differ even when their paths use some of the same wire indices.

Use the identity $`\min(\omega,\nu)=(\omega+\nu-|\omega-\nu|)/2`$. Equation (2) kills the absolute difference term, giving the exact integral

```math
 \int_0^\infty\left\|\sum_{\omega\gt u} W_\omega\psi\right\|^2du
 =\sum_{\omega,\nu}\min(\omega,\nu)
 {\rm Re}\langle v_\nu,v_\omega\rangle=S .
 \qquad (3)
```

Averaging the corresponding low-frequency sums through $L$ gives

```math
 W_L=\sum_\omega(1-\omega/L)_+W_\omega .
```

Equation (1) follows by Cauchy–Schwarz. This triangular multiplier is a continuous Fejér cutoff. For the contraction proof on arbitrary $z$, put $`F(u)=\sum_\omega {\bf1}_{[\omega,\omega+L]}(u)v_\omega`$. The average of $F$ over $`[0,L]`$ is $`W_L z`$. Moreover

```math
 L^{-1}\int_{\mathbb R}\|F(u)\|^2du
 =\sum_{\omega,\nu}(1-|\omega-\nu|/L)_+
 \langle v_\nu,v_\omega\rangle
 =\|z\|^2
```

by (2). This proves contraction by another Cauchy–Schwarz inequality. Simply retaining terms below the threshold can violate contraction.

Only sequences of cost less than $L$ remain. Each has product of its corresponding eigenvalues greater than $`2^{-L}`$. Over all index sequences these products sum to one, purely by multiplying the separate trace identities. No independence of physical outcomes is assumed. This proves the count and the product form, absorbing the triangular coefficients into the factors.

[MessageEntropyKernel.bill, positive and cutoff](../lean/MessageEntropyKernel.lean) check the min-kernel identity given the weighted cancellation, positivity at arbitrary real costs, and (1) from the min-kernel sum on the underlying real space. For the error lemma one can adjoin the negative error vector at frequency $L$ and apply positivity. This checks the finite inequalities. Isometric dilation, (2) and the operator applications remain mathematical arguments.

## Charging answers given after the question

Use the open flags in [the late test](one-late-parity-of-the-cube-with-only-local-answers.md#what-happens-before-and-after-the-challenge). Thus $m$ sites output bits, the verifier forms an affine $`x\in\mathbb F_{2^b}`$, and the diagonal herald has rate $`p\gt0`$. Its conditional input law has min entropy $h$. Use an initial pure state with squared Schmidt tails summing to $`\Delta`$ beyond rank $R$. Allow local processing before the flags, with no messages yet. Keep the flags as classical data. The work can be entangled.

After the uniform classical linear mask $a$ arrives, allow a schedule determined by $a$ with any finite number of sends in either direction. Local gates may use private data and adapt coherently. Classical signals beyond the public question also have to use the schedule. A conditional send can include a vacuum symbol. Unpriced routing or timing controlled by private data is excluded. Charge every crossing, counting a long send once at each separating cut. At each cut $j$ define

```math
 S_j=\mathbb E_a\sum_{\text{crossing sends}} H(\rho_{j,a,\rm send}),
 \qquad S_{\rm late}=\sum_{j=1}^{m-1} S_j .
```

The transmitted density is on the **retained ensemble**, given the mask, before any answer is tested. All reply histories count. There is no new acceptance test for choosing which answers to score. The product of the final local signed answers is compared to $`(-1)^{a(x^3)}`$, with mean correlation $`\beta\gt0`$ under retention. On attempted runs where rejected inputs send nothing the conditional price weighted by the herald is $`pS_{\rm late}`$.

For $`1\le g\le m-1`$, $`0\lt\zeta\lt1`$, $`L\gt0`$, set

```math
 \epsilon=\frac{\zeta^4}{3(R\,2^{4L})^4},\qquad
 \eta=\binom{m+1}2\,2^{g-h}/\epsilon^2 .
```

Then

```math
 g(\beta-\eta)\le
 \frac{\Delta}{p}+(m-1)(2\sqrt{\zeta/p}+\zeta/p)
       +2\sqrt{g S_{\rm late}/L}.
 \qquad (4)
```

**Which cuts count.** Apply the [two lists and common weights](one-late-parity-of-the-cube-with-only-local-answers.md#a-cut-with-light-partial-totals) to each prechallenge rank truncation, using threshold $`\epsilon`$. These are chosen independently of the arrival of the mask. If a flag history has fewer than $g$ misses, the two listed endpoints have gap at most $g$. At fixed endpoints there are at most $`2^g/\epsilon^2`$ possible inputs by the [gap count](one-late-parity-of-the-cube-with-only-local-answers.md#counting-across-the-gap). Hence these histories have retained probability at most $`\eta`$. On every other history count exactly its first $g$ misses. Write $`p_j`$ for the unnormalized mass counted at cut $j$. Then $`\sum p_j\le pg`$, and the sum of signed correlation masses on counted histories is at least $`pg(\beta-\eta)`$.

**Approximate the actual interaction.** At a fixed cut and mask, apply (1) to the complete answering procedure up to the final local measurements. Preserve copies of the classical records as a reference. Use the prescribed retained input, purifying the classical mixture. The application is legitimate even if retention correlates the parties. The spectral bases are chosen on the whole retained ensemble for that mask, uniformly over private records. After averaging over the mask, the squared output error on all unnormalized retained histories is at most $`pS_j/L`$. Each comparison of an answer observable on true and approximate outputs costs at most twice the input norm times the vector error. This uses contraction on every history. Cauchy–Schwarz over counted histories, questions and cuts bounds the total change by

```math
 2\sum_j\sqrt{p_j pS_j/L}\le2p\sqrt{gS_{\rm late}/L}.
```

**Use the squared challenge.** Pull the final product observable back by the approximate contraction on both sides. For each mask this gives a Hermitian contraction, a sum of at most $`2^{2L}`$ products of local contractions. In the square of the averaged signed challenge there are at most $`2^{4L}`$ such terms for each mask pair. The two masks still sum to uniform. Apply the [weighted fourth moment and vector comparison](one-late-parity-of-the-cube-with-only-local-answers.md#why-only-the-double-error-pays) term by term. Equivalently first take the pointwise spectral norm bound for a mask pair, multiply by the maximum number of terms, then average. This costs at most $`R2^{4L}(3\epsilon)^{1/4}=\zeta`$ for either moment. Both the herald and counted-cut indicator are fixed before the mask. Each cut can have its own approximation.

Consequently the sum for the approximate answers is bounded by $`\Delta+(m-1)(2\sqrt{p\zeta}+\zeta)`$, using the double-error expansion with the actual prechallenge vector. This proves (4). In particular, if $`\log_2(mR/(p\beta))=o(h)`$, $`\Delta/p\le\beta h/16`$, take

```math
 g=\lfloor h/2\rfloor,\qquad L=h/128,\qquad
 \zeta=p\beta^2/(1024m^2).
```

Here $`h\le m`$, $`\eta=o(\beta)`$, and the additive moment fee is at most $`\beta/8`$. Rearranging gives $`S_{\rm late}=\Omega(\beta^2 h^2)`$ uniformly in the finite round count.

## A coherent return attains the order

Take $`m=b=h`$ independent uniform input bits, open flags and $`R=1`$, with no initial tail cost. One may retain independently with any prescribed rate. Given the mask, prepare at the first site a local control with probabilities $`1-r,r`$, for $`0\lt r\le1/2`$. The traveling register starts in a coherent copy of the control, with a vacuum word on branch zero and an empty active word on branch one. On the active branch collect the input prefix while moving right. At the last site compute the required sign $`(-1)^{a(x^3)}`$, apply it as a phase on the active branch and uncompute the temporary work. Return along the same path, erasing the prefix one bit at a time. At the first site clear the traveling register using the original control. A Pauli $X$ measurement of that control gives the answer. All other replies are zero.

The bias and total entropy in bits are

```math
 \beta=2\sqrt{r(1-r)},\qquad
 S_{\rm late}=2\sum_{j=1}^{b-1}(h_2(r)+rj)
             =(b-1)(2h_2(r)+br),
```

where $`h_2`$ is binary entropy. The local control makes the two branches orthogonal in each transmitted marginal. Each active prefix is uniform, with the same marginal in either direction even after the sign. The input flags remain classical. Dephasing the two branches before return gives zero bias for the indicated final measurement. The actual wire dimensions suffice for a vacuum and each prefix, costing $`O(b^2)`$ qubits over the route, with polynomial local field arithmetic. Taking $`r=(1-\sqrt{1-\beta^2})/2`$ gives $`S_{\rm late}=\Theta(\beta^2 b^2)`$ if $`\log(1/\beta)=o(b)`$.

## If all messages precede the question

Suppose there is only local processing after the question. Apply (1) instead to all prechallenge sends before retention, using their true unconditional marginal entropy sum $`S_{\rm early}`$ across cuts. Keep all classical records locally, transmit their information on actual wires, and use fixed schedules with no extra classical traffic. For each cut use the approximating contraction on the original rank truncation. Rank is at most $`R2^L`$, total squared norm at most one and the summed squared error is at most

```math
 \left(\sqrt{\Delta}+\sqrt{S_{\rm early}/L}\right)^2 .
```

This is the triangle inequality over the cuts, using contraction on the discarded input and (1) on the true input. In (4) replace $`\Delta`$ by this bound, remove the last term and replace $`2^{4L}`$ by $`2^L`$ in the threshold. For a product start and the same parameters this forces $`S_{\rm early}=\Omega(p\beta h^2)`$.

For uniform independent flags, add a first-site private choice that activates with probability $`p\beta`$, accepts without activation with probability $`p(1-\beta)`$, and otherwise rejects. Retain by an extra first-site flag of zero input coefficient. Coherently send a vacuum or the active prefix toward the last site before measuring the flags. On an active arrival the last site has the whole input and can answer every mask. On an inactive arrival it answers fairly. The choice is retained locally, so each transmitted entropy is at most $`h_2(p\beta)+p\beta b`$. There are $b$ crossings. This attains the order for $`\log(1/(p\beta))=o(b)`$.

## Numerical and formal checks

[The replay](../experiments/true_entropy_of_alternating_wires_after_a_cubic_mask.py) reconstructs the outgoing spectral maps of alternating wires, checks the ordered phase product and integrates the actual squared tails. For two sends the true cost and (3) give $`1.228892869`$ bits, whereas weighting paths by their individual squared norms gives $`1.951193077`$. With twelve sends those prices are $`8.330036212`$ and $`15.722578665`$. A sharp deletion of terms gave operator norm $`1.281935`$. The triangular cutoff passes contraction, operator Schmidt rank and error tests. A register with an unchanged maximally mixed qubit sent $`2^{20}`$ times attains equality in (1) for $`L=2^{20}`$.

Both tested rates at widths three, five, seven and nine match the predicted bias, dephasing and returning entropy over all inputs and questions. At $`m=b=h=4097`$, $`p=R=1`$, $`\beta=2b/(1+b^2)`$, use $`g=2048`$, $`L=32`$, $`\zeta=2^{-40}`$. A threshold of $`2^{-674}`$ suffices, with $`\eta\le2^{-677}`$. Taking $`L=64`$ would lose this comparison. The integer bounds give $`S_{\rm late}\ge Lg\beta^2/16\gt0.00097608`$ bits, while the explicit return costs $`1.012174`$ bits rounded up. These are estimates for that width, with no circuit simulation at that scale.

The [independent mixed-term check](adding-the-misses-of-one-late-parity-challenge.md) sharpens the prechallenge estimate at very small bias. The present proof keeps the original moment fee, choosing a sufficiently small threshold. Lean 4.19 verifies the three stated real-frequency lemmas with the standard axioms at trust zero. The result is an information bound on distributed replies. No general witness procedure is required to provide this access.
