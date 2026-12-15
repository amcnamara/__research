# Charging wire entropy with rare joint quantum advice

[The direct receiver comparison](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md) resolves the smaller conditional charge at this same scale of prior information via two factorizations of one operator.

A wire can carry a coherent superposition of a vacuum and a very long message. Its scheduled dimension can therefore overstate its entropy. For the [selected late parity](what-average-quantum-information-buys-before-a-late-cubic-parity.md), the actual wire entropies still sum to at least

```math
 (1/64-o(1))\,\beta^2 h^2
```

bits when $`\log_2(1/(p\beta))=o(h)`$ and the prior joint Holevo information is $`\chi=o(\beta h)`$. The [earlier block simulation](what-average-quantum-information-buys-before-a-late-cubic-parity.md#the-retained-information-tradeoff) needs $`\chi=o(\beta^2 h)`$ for its stated leading term and charges the smaller conditional information. This argument charges the marginal entropy of each actual transmission. It leaves that stronger receiver question open.

## Input and two different uses of its law

Retain the [physical schedule](when-a-public-question-forces-traffic-across-the-entire-line.md#actual-advice-and-operator-comparison) and all its conventions. There are $m$ binary flags with uniform product law $`\pi`$, selected at rate $`p\gt0`$ and retained with law $`\mu\le\pi/p`$. The public affine field element $`x=x_0+\sum_i v_i W_i`$ in $`\mathbb F_{2^b}`$ has binary column rank $h$. After selection the full classical and quantum input is

```math
 \rho=\sum_w\mu(w)|w\rangle\langle w|\otimes\rho_w,
 \qquad \sigma=\rho_E,\qquad
 \tau=\rho_W\otimes\sigma,\qquad \chi=D(\rho\Vert\tau).
```

Include all inherited work in $E$ and give the sites independent shared entanglement for free. Keep local environments. A uniform independent mask $a$ asks for the sign $`S_a(w)=(-1)^{a(x^3)}`$. All answer bits count. Their sign product times the target has mean $`\beta\gt0`$ on retained trials.

Fix a cut after the $j$-th of $h$ independent columns in site order, $`1\le j\lt h`$. Write $`l=\min(j,h-j)`$. For each public mask use the prescribed schedule with the whole retained purification. Let $`S_{j,a}`$ be the sum of the **actual** crossing register entropies at their respective send times, and let $`S_j=\mathbb E_a S_{j,a}`$. A long send incurs a charge at each crossed cut.

For each mask grant [the common triangular cutoff, equations (1)–(3)](the-entropy-of-the-messages-after-a-cubic-challenge.md#a-single-cutoff-across-all-messages), signed `0d7468428f1b`. On the full isometry $`W_a`$ insert transmission paths in the individual eigenbases of the true wire densities. Each path gets cost $`\omega`$ equal to the sum of the negative base-two logarithms of those eigenvalues. Use cost $`L\gt0`$ at a zero eigenvalue. Weight each path by $`g_L(\omega)=(1-\omega/L)_+`$. The resulting $`V_a`$ satisfies

```math
 \|V_a\|\le1,\qquad
 \|(W_a-V_a)|\psi\rangle\|^2\le S_{j,a}/L .
```

The first estimate holds on the whole input space. The second uses $`|\psi\rangle`$ purifying $`\rho`$. Neither needs product input across the cut. The public schedule can depend on the mask and the eigenbases can depend on the known input density, with no dependence on the realized private word. A controlled send uses a vacuum symbol as needed. This is a sum of paths in an analysis, with no distributed implementation asserted. [Anshu, Garg, Harrow and Yao v3, Theorem 5.3](https://arxiv.org/pdf/1605.04601v3#page=35) treats expected communication for state redistribution. Its output and cost differ from the contraction required here.

Let $`D_a`$ be the product sign observable on the two sides. Compress $`V_a^*D_aV_a`$ to local classical word inputs $w$, obtaining $`P_a(w)`$ on the remaining memory. Define $Y$ blockwise by averaging $`S_a(w)P_a(w)`$ over masks. This Hermitian contraction has

```math
 \mathrm{Tr}(\rho Y)\ge \beta-2\sqrt{S_j/L}.
 \qquad (1)
```

Indeed attach the target sign to an inaccessible copy of the flags, expand the difference of the two expectations on $`\psi`$, and use the norm bounds and Cauchy–Schwarz. Averaging the square roots costs at most the square root of the average.

We next evaluate $`Y^2`$ on $`\tau`$. The eigenbases, weights and truncated operators are **still those already chosen on the true input**.

## Using both transmission directions

For $`L\gt0`$ set

```math
 A(L)=\max_{0\le z\le L}(1-z/L)2^{z/2}
 =
 \begin{cases}
 1 & L\le 2/\ln2,\\[0pt]
 2^{L/2}\,2/(eL\ln2)&L\gt2/\ln2.
 \end{cases}
```

Then

```math
 \boxed{\displaystyle
 \mathrm{Tr}(\tau Y^2)\le \epsilon_L=
 p^{-1} A(L)^4\,2^{-(l-1)/2}.}
 \qquad (2)
```

Four separate path counts would use $`2^{4L}`$ in place of $`A(L)^4\le2^{2L}`$. The improvement uses the coordinator's observation that the same ordered product can be read in either direction. Weighting the two estimates by the actual transmission eigenvalues avoids a loss even for fractional costs.

First change the flag law from $`\mu`$ to $`\pi`$ at cost $`1/p`$, by positivity of the square. Fix two masks $`a,a'`$ in its expansion. Use a single common initial memory state $`\sigma`$, including any independent resources needed by both schedules. Compressing to word inputs can equivalently be represented by local insertion maps and their adjoints between the two responses. The input words on either side enter only their own local maps.

A term of $`P_a(w)^*P_{a'}(w)`$ specifies four paths, forward and reverse for each response. In this composite traversal list the basis indices arriving at the left side as $i$, and those arriving at the right side as $k$. Reverse traversals exchange receiver and sender. Store the products of the associated transmission eigenvalues as $`u_i,v_k`$, respectively. They sum to one separately by the individual trace identities. Their product is $`2^{-\sum\omega}`$ when all eigenvalues are positive. It has no interpretation here as a probability of measuring those paths in sequence.

Write $`c_{ik}`$ for the product of four triangular weights and $`X_{ik}(w_L)\otimes Z_{ik}(w_R)`$ for the unweighted local operators. They include the two reply contractions and the insertion and compression of local input flags. Then

```math
 0\le c_{ik}\le A(L)^4\sqrt{u_i v_k}
 \le A(L)^4(u_i+v_k)/2.
```

A zero eigenvalue kills the term. This estimate uses just the definition of $A$ at each of the four path costs.

Define the nonnegative array

```math
 f_{ik}=\left|\mathbb E_\pi S_{a+a'}(w)
   \mathrm{Tr}\big(\sigma(X_{ik}(w_L)\otimes Z_{ik}(w_R))\big)\right|.
```

Take absolute values **after** averaging over the flags. Both row and column sums of this array are at most $`R=2^{-r(a+a')/2}`$, where $r$ is the binary rank of the cross phase. To see this, fix $i$. For each left input, the sum over $k$ of $`X_{ik}^*X_{ik}`$ is at most identity. Hold the incoming indices fixed and sum the squared output norms over outgoing indices in the composite traversal. Every outgoing resolution preserves the squared norm in the sum, and all intervening maps are contractions. At the right side reverse the traversal. The same fixed $i$ now supplies those incoming indices, so $`\sum_k Z_{ik}Z_{ik}^*\preceq I`$ for each right input.

Apply $`X_{ik}`$ and $`Z_{ik}^*`$ separately to a common purification of $`\sigma`$. Their inner product or its conjugate gives the trace term. The [normalized sign matrix](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md#ordered-pairs-of-questions) under $`\pi`$ has operator norm $R$, by reducing the bilinear cross phase to a repeated Hadamard matrix. Hence each $`f_{ik}`$ is bounded by $R$ times the product of the root mean squared norms of these two vectors on their respective flag laws. Cauchy–Schwarz over $k$ gives the row sum bound. With $k$ fixed, apply $`X_{ik}^*`$ and $`Z_{ik}`$ instead, reversing the left traversal and keeping the right traversal. This gives the column sum bound.

It follows that

```math
 \sum_{i,k}c_{ik} f_{ik}
 \le \frac{A(L)^4}{2}
 \left(\sum_i u_i\sum_k f_{ik}+\sum_k v_k\sum_i f_{ik}\right)
 \le A(L)^4 R .
```

The [Lean file](../lean/WeightedWireOrientations.lean) checks the scalar steps `WeightedWireOrientations.row` and `weighted`. It takes the squared factor estimates and the traversal norm bounds as hypotheses. Finally $`a+a'`$ is uniform, so the [ordered-mask rank estimate](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md#ordered-pairs-of-questions) gives $`\mathbb E R\le2^{(1-l)/2}`$. This proves (2).

## From the comparison to an entropy charge

Apply [the spectral measurement inequality (3)](when-a-public-question-forces-traffic-across-the-entire-line.md#a-sharp-scalar-inference) to the **truncated** response $Y$. For $`0\lt\gamma\lt\beta`$, if $`y=\gamma-\sqrt{\epsilon_L}\gt0`$ and

```math
 y\big(\log_2(1/\epsilon_L)-\log_2(e/y)\big)\gt\chi,
```

then (1) forces $`S_j\ge L(\beta-\gamma)^2/4`$. The independent second moment used by the measurement is in (2), whereas the approximation error uses only the original input.

For the asymptotic claim take $`D=o(h)`$ growing faster than $`1+\log_2(1/(p\beta))+\chi/\beta`$. At every cut where it is positive use

```math
 L=\frac{l-1}{4}-\frac{\log_2(1/p)+D}{2}.
```

Then $`\epsilon_L\le 2^{-D}`$. The sufficient condition holds eventually for any fixed positive fraction $`\gamma/\beta\lt1`$. Sum over the chosen cuts with $`\sum l=\lfloor h^2/4\rfloor`$ and let the fraction decrease to zero. This proves the stated leading term. It uses the same distribution at every cut, while the approximating contraction can be different at each one.

## Controls on both laws

The [signed replay](../experiments/signed_wire_cutoffs_on_retained_quantum_advice.py) uses three flags with mask signs of the actual cubes. The unnormalized retention weights in word order are $`0,1,0,1/4,1,1/2,1,1`$. Across the first cut the left unitary is controlled by the low bit and the right unitary by the high bits. The left qubit crosses twice. Choose the advice for each word as a mixture of the maximally mixed state with weight $`0.07`$ and the top eigenvector of the original averaged response with weight $`0.93`$.

The wire densities come from this unmeasured input. The replay splits each transmission in its eigenbasis, checks the integrated squared tails on the complete density and computes the two ordered response factors at all $`64`$ mask pairs. For nine cutoffs this gives $`147456`$ four-path terms. All grouped sums match the direct independent-memory second moments to within $`10^{-10}`$. The actual bias is $`0.450226254`$ and the wire entropy is $`1.803829077`$ bits. Keeping only the diagonal histories gives $`1.853535542`$. The [old two-send control](../experiments/true_entropy_of_alternating_wires_after_a_cubic_mask.py) also reproduces a hard truncation of norm $`1.134566`$. All $`24`$ weak-return controls keep the true prefix probabilities and the interference of the vacuum and active paths.

**Why the reference cannot choose the wire basis and costs.** Let $U$ be a uniform sixteen-bit prefix. With probability $`0.01`$ the advice at the sender is $U$, otherwise a special symbol. Send the equality indicator. On the independent reference the positive probability is $`0.01/65536`$. Fitting the cutoff there with $`L=8`$ gives an entropy divided by bandwidth below $`4.6\cdot10^{-7}`$. It deletes every positive send, losing at least $`0.01`$ in squared norm on the actual state. This control concerns the direction of the estimate, even when the information can be generated locally.

**An input beyond the earlier sufficient condition.** Reuse the [rare pure vacuum and cube label](what-average-quantum-information-buys-before-a-late-cubic-parity.md#a-rare-pure-component) at $`h=4097`$, $`p=2^{-12}`$ and $`\beta=2h/(1+h^2)`$. Increase the rare probability to $`r=h^{-2}`$. The previous entropy formula gives

```math
 0.000121\lt (h-13)r/2\le\chi\le(h-12+26)r\lt0.000245 .
```

Here the binary entropy cost uses $`3\lt2^{26}r`$. Even the largest positive term before subtracting $`\chi`$ in the earlier receiver inequality is below $`0.000062`$, so it certifies no positive price. For (2) take $`D=80`$, $`\gamma=\beta/16`$. We have $`y\ge\beta/32`$ and $`\log_2(e/y)\lt18`$. The sum of positive $`L=(l-185)/4`$ is $`868158`$. Direct rational evaluation gives a wire entropy lower bound above $`0.0454578`$ bits per success, above $`0.00001109`$ per attempted input with free rejection. Using the explicit gain in $`A(L)`$ raises the numerical comparison to $`0.04832`$ bits. For that calculation increase each $`L\ge 2/\ln2`$ by $`2\log_2(eL\ln2/2)`$, which keeps $`4\log_2 A`$ at most the old $`2L`$.

The [coherent return](the-entropy-of-the-messages-after-a-cubic-challenge.md#a-coherent-return-attains-the-order) can leave the advice untouched. With active probability $`t=1/(1+h^2)`$ the two messages across cut $j$ each have entropy at most $`H_2(t)+jt`$ since the prefix has at most $j$ bits. The summed bill is below $`1.012174`$ bits. The same comparison on growing odd widths with twelve outer equalities and $`r=h^{-2}`$ lies within $`\chi=o(\beta h)`$ while violating $`\chi=o(\beta^2 h)`$. It tests a specific distributed information charge and makes no claim about general computation.
