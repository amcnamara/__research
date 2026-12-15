# Pricing the joint quantum memory of a selective cubic filter

[The average advice extension](what-average-quantum-information-buys-before-a-late-cubic-parity.md) uses the ordered question estimate on an approximation shared by all scored subsets. Rare pure labels can have vanishing Holevo information and still have exponential collision factor.

**Decision.** The [conditional receiver test](what-a-correlated-success-flag-costs-at-the-late-cubic-question.md) passes. Its inactive copies must keep their joint law. A three-point example below changes the sign of a Fourier coefficient if one samples the two marginals independently. The original argument keeps the joint law.

There is also a sufficient price for **joint quantum advice**. It is a collision quantity. It allows noncommuting states with no supplied classical decomposition. A pair of masks suffices for this step. The argument does not assume that one can generate advice or sample the filtered law efficiently. All logarithms in information quantities are binary.

## The actual conditional input

Take the public affine word $`x=x_0+\sum_i v_i w_i`$ in $`\mathbb F_{2^b}`$, with $m$ independent uniform binary input flags $w$ before filtering and binary column rank $h$. Call their product law $`\pi`$. Retain with probability $`f(w)\in[0,1]`$ of mean $`p\gt0`$. The law on success is $`\mu=\pi f/p`$. The whole input on success is the classical flag string with a distributed finite quantum register $E$ in state $`\rho_w`$ conditional on that string. The verifier then chooses an independent uniform binary linear functional $a$ on the field. Write

```math
 S_a(w)=(-1)^{a(x^3)} .
```

The sites answer one sign each. Let $`\beta\gt0`$ be the expectation of their product times $`S_a(w)`$ on success, including all late failures. Use the [original schedule and receiver convention](information-received-after-a-late-cubic-parity-challenge.md#which-information-is-charged). Retain local environments. The reference purifies the **whole retained input**, including $E$. Independent entanglement can be free. Local preprocessing with local flags can be placed inside the protocol. At a cut $j$, charge

```math
 C_j=\frac12\,\mathbb E_a\sum_i I(M_i:R\mid B_i).
```

Here $`M_i`$ crosses the cut, $R$ is the inaccessible reference and $`B_i`$ is the receiving side's state immediately before delivery. A long send pays at every cut crossed. The result below leaves open an accounting rule that purifies only the flags while omitting an external purification of the mixed advice.

Let $`K_w=f(w)\rho_w/p`$. For a state $`\sigma`$ supporting all nonzero blocks define

```math
 \Gamma_\sigma=\mathbb E_\pi\mathrm{Tr}(K_w^2\sigma^{-1}),
 \qquad
 \Gamma=\min_\sigma\Gamma_\sigma
 =\left(\mathrm{Tr}\sqrt{\mathbb E_\pi K_w^2}\right)^2.
```

Inverses act on supports. For the equality set $`D=\mathbb E_\pi K_w^2`$ and apply Hilbert–Schmidt Cauchy–Schwarz to $`\sqrt D\,\sigma^{-1/2}`$ and $`\sigma^{1/2}`$. Normalizing $`\sqrt D`$ attains equality. This is the order-two Petz divergence calculation with the original product law held fixed. [Gupta and Wilde v3, Corollary 8](https://arxiv.org/pdf/1310.7028v3#page=15) gives the mutual information formula when the reference law is the true marginal. The distinction here charges filtering even for constant advice.

Without advice, $`\Gamma=\mathbb E_\pi f^2/p^2\le1/p`$. Under uniform domination $`\rho_w\preceq D_0\sigma`$ one has $`\Gamma\le D_0/p`$, since $`\sigma^{-1/2}\rho_w\sigma^{-1/2}\preceq D_0 I`$ and cyclicity bounds the trace. Also $`\Gamma\ge1`$ since the average trace of $`K_w`$ is one. Individually constant local marginals do not imply small $`\Gamma`$.

Choose $h$ independent columns in their actual order. Cut immediately after chosen column $j$ for $`1\le j\lt h`$ and put $`l_j=\min(j,h-j)`$. With $`\theta=\beta^2/4`$, binary entropy $`H_2`$ and $`y_+=\max(0,y)`$, the selected cuts satisfy

```math
 \boxed{\displaystyle
 2 C_j\ge
 \left(\theta\left(\frac{l_j-1}{2}-\log_2\Gamma\right)-H_2(\theta)\right)_+.}
 \qquad (1)
```

Thus if $`\log_2(\Gamma/\beta)=o(h)`$, the sum over all cuts on success is at least $`(1/64-o(1))\beta^2 h^2`$, by $`\sum_j l_j=\lfloor h^2/4\rfloor`$. This includes subexponential uniform domination with both retention and bias inverse polynomial in $h$. Without advice the parent has a better constant. Per original attempt the successful part alone costs at least $p$ times the sum. This is a lower bound on expected physical crossing qubits since each half conditional information is at most the message entropy. It credits no failed attempts or preparation cost. Independent trials up to the first success have mean count $`1/p`$.

## Ordered pairs of questions

The following finite bound is useful before taking limits. Work with $n$ copies and a fixed subset $J$ of $k$ scored copies. Use their raw flag law $`\pi^{\otimes k}`$ as reference, writing $z$ for these flags. Put the other copies' inputs, including their flags, into the distributed quantum register. Allow arbitrary positive blocks $`K_z`$ relative to this reference, even subnormalized overall. No block depends on the masks. Set $`\Gamma_J=\mathbb E_z\mathrm{Tr}(K_z^2\sigma^{-1})`$ with any supported reference state on the distributed register. The independent repeated input permits $`\Gamma_J=\Gamma^k`$ by taking the optimizer on each scored copy and the actual joint input on each other copy. Indeed an inactive state $T$ contributes $`\mathrm{Tr}(T^2T^{-1})=1`$.

For independent uniform masks $A$ on all copies, a simulator may choose an arbitrary protocol given the whole tuple. Suppose at most $q$ qubits cross this cut. Let $`P_A(z)`$ be the pulled-back product of the two local signs for $J$, compressed to the local flag kets. Keep any simulator entanglement inside the distributed register, appending its fixed state also to $`\sigma`$. If necessary reserve a separate resource for each mask tuple and use only the selected one. This leaves $`\Gamma_J`$ unchanged. Write $`S_A(z)`$ for the product target on $J$. Then

```math
 \left|\mathbb E_{z,A}\mathrm{Tr}\left(K_z S_A(z)P_A(z)\right)\right|^2
 \le 2^{2q}\Gamma_J\,2^{-k(l_j-1)/2}.
 \qquad (2)
```

To prove this, average over the masks **before squaring**. Apply Hilbert–Schmidt Cauchy–Schwarz over $z$ to $`K_z\sigma^{-1/2}`$ and $`\mathbb E_A S_A(z)P_A(z)\sigma^{1/2}`$. The first squared norm is $`\Gamma_J`$. The second is

```math
 \mathbb E_{A,A'}\mathbb E_z S_{A+A'}(z)
 \mathrm{Tr}\big(\sigma P_A(z)^*P_{A'}(z)\big).
```

The real part suffices. There is no commutation across questions. The [Lean overlap step](../lean/JointAdviceMaskPairs.lean) at `0b23534e9` checks the ordered sum after flattening real and imaginary parts with the square roots of the reference probabilities. It assumes the following pair bounds.

For fixed questions expand $`P_A(z)=\sum_s L_s(u)\otimes R_s(v)`$ with $`z=(u,v)`$ split at the cut. On each side both the row and column sums of squares are bounded by $`2^q I`$, for example

```math
 \sum_s L_s^*L_s\preceq 2^q I,\qquad
 \sum_s L_sL_s^*\preceq 2^q I.
```

Use the [crossing-index expansion](information-received-after-a-late-cubic-parity-challenge.md#a-cut-of-binary-rank) at `952bec7a5`. On a forward traversal, reply contraction and reverse traversal, fix all incoming indices to one side. Every send is incoming exactly once in the two traversals. Summing squared output norms over remaining outgoing indices is contractive for every input vector. There are at most $`2^q`$ possible incoming tuples. The adjoint traversal gives the other bound. Compressing to local input kets preserves both estimates.

The factors of the ordered product are $`L_s^*L'_t`$ and $`R_s^*R'_t`$. They have both sums bounded by $`2^{2q}I`$. For instance

```math
 \sum_t (L'_t)^*\left(\sum_s L_s L_s^*\right)L'_t
 \preceq 2^{2q} I.
```

Stack the adjoints on the left and the ordinary factors on the right applied to a common purification of $`\sigma`$. The trace is the inner product of vectors depending respectively on $u$ and $v$ with norms at most $`2^q`$. Under the independent uniform reference the normalized sign matrix has operator norm $`2^{-\sum_{i\in J} r_i/2}`$, where $`r_i`$ is the binary rank of the cross phase for the sum mask. Indeed local signs do not affect norms. Reducing a binary bilinear form to its rank leaves a repeated Hadamard matrix. The normalization divides the matrix by the square root of its entry count. This proves the fixed-pair bound $`2^{2q-\sum_i r_i/2}`$.

Each sum mask is uniform and independent across copies. On the chosen columns, the map $`v\mapsto uv(u+v)`$ is binary linear and injective on the opposite span for each nonzero $u$ in the smaller span. The two selected spans are disjoint except at zero. The expected left kernel size is at most $`1+(2^{l_j}-1)2^{-(h-l_j)}\le2`$. Extra columns can only increase rank. Hence $`\mathbb E 2^{-r_i/2}\le 2^{(1-l_j)/2}`$. This proves (2) even if a protocol uses masks outside the scored set.

## From a physical protocol to the tensor test

Apply [Touchette v1, Definition 8 and Theorem 2](https://arxiv.org/pdf/1404.3733v1#page=15) at each fixed mask to the channel returning just the two sides' reply bits. Use its actual retained input density. The input need not be product across the cut. For any positive fixed tolerance and any rate strictly above that protocol's half-information sum, sufficiently many independent copies admit a simulator with this qubit rate and the stated marginal trace norm guarantee including the reference. Measure the inaccessible copy labels in the flag basis for the analysis. The purifying register can record $w$ and purify $`\rho_w`$ conditional on $w$. This measurement commutes with the channel, hence the simulation estimates the average correctness sign on the original blocks.

Use an independent mask per copy. For any $`c\gt C_j`$, group copies with identical masks and use the respective simulators when each group is large enough and total communication is at most $`cn`$. Otherwise answer locally with a fair sign. For the fixed problem the mask alphabet is finite. Choosing the individual rates with mean strictly below $c$, the probability of fallback goes to zero by the law of large numbers. Thus the average sign tends within the fixed tolerance of $`\beta`$. This step permits an arbitrarily large block length at fixed width. It supplies no efficient uniform choice of block length.

Let $F$ be the density against uniform signs of the joint correctness vector, including the random masks. Its Walsh coefficient at $J$ is exactly the score in (2). No conditioning on the typical mask event occurs in that inequality. Set $`R_j=(l_j-1)/2-\log_2\Gamma`$. If (1) failed, choose $`c\gt C_j`$ and $`0\lt t\lt\theta`$ so that $`t R_j-H_2(t)\gt2c`$. Then

```math
 \sum_{|J|\gt tn}\widehat F(J)^2
 \le\sum_{k\gt tn}\binom nk 2^{2cn-kR_j}
 \le(n+1)2^{n(2c-tR_j+H_2(t))}.
```

The last step uses convexity of $`sR_j-H_2(s)`$ from value zero at zero. The resulting tail falls below one. The [density argument](information-received-after-a-late-cubic-parity-challenge.md#a-cut-of-binary-rank) gives $`n\bar\beta^2\le4\lfloor nt\rfloor+2\ln 10`$ for the simulator's average sign $`\bar\beta`$. It needs positivity of $F$, even though its low-degree part can be signed. Choose the tolerance below $`\beta-2\sqrt t`$ and let $n$ tend to infinity. This contradicts the lower bound on the simulated score.

For example, take $`h=4097`$, $`\beta=2h/(1+h^2)`$ and $`p=2^{-12}`$ with independent prior work. Then $`\theta\gt 2^{-25}`$ and $`H_2(\theta)/\theta\le\log_2(e/\theta)\lt27`$. The sum of $`(l_j-79)_+`$ is 3,878,930. The information lower bound exceeds 0.05777 bits on success and 0.00001410 bits per attempt. The stronger parent calculation without joint advice gives 0.09658 and 0.00002358 respectively.

## Two checks on the parent argument

### What the receiver already knows

Take the [coherent two-way return](information-received-after-a-late-cubic-parity-challenge.md#what-the-return-costs) with left and right raw flags $U,V$ under $`\mu`$. For the grouped two-party cut only, let the active probability $`t_u`$ vary with the left word. In the message basis let $M$ be a vacuum with probability $`1-t_u`$ and a distinct label for $u$ otherwise. Keep the quantum control coherent, apply the phase only to the active branch and clear the message on return. This realizes conditional bias $`\mathbb E_\mu 2\sqrt{t_U(1-t_U)}`$. Put $`m_u=\mathbb E_\mu[S_a\mid U=u]`$ on positive rows. The unhalved prices are

```math
 \begin{aligned}
 I_{\rm out}&=H(M\mid V)-\mathbb E H_2(t_U),\\[0pt]
 I_{\rm back}&=I_{\rm out}+\mathbb E H_2\left(
 \frac{1-\sqrt{1-4t_U(1-t_U)(1-m_U^2)}}2\right).
 \end{aligned}
```

Here $`H(M\mid V)`$ uses the displayed classical law. Indeed off the message the left coin is dephased, so the left entropy is $`H(U)+\mathbb E H_2(t_U)`$. The right entropy is $`H(V)`$ and its entropy with the message is $`H(V,M)`$. The left entropy with the message starts at $`H(U)`$. On return the conditional two-dimensional density has diagonal $`1-t_u,t_u`$ and off-diagonal $`m_u\sqrt{t_u(1-t_u)}`$. Substitution in the pure-state expression for conditional information gives the two prices. In particular at constant $t$ the outward term is $`tH(U\mid V)`$.

Take two independent bits as a basis of the four-element field. The first coordinate mask of the cube is one at every nonzero word. Keep $`00,01,11`$ at equal weights. At $`t=1/4`$ the charges are $`1/6`$ and $`1/6+2H_2(1/4)/3`$. Keeping just $`00,11`$ gives zero for both, since either side knows the other word and each row has constant phase.

For the three-point law let the active left reply sign be $`(-1)^U`$, the right sign one. Multiply each by its own bit sign on an idle copy. The active correlation alone is $`1/3`$. The idle pair contributes $`1/3`$ under the joint law but $`-1/9`$ from independent marginals. Thus the actual coefficient $`1/9`$ would become $`-1/27`$. The parent tensorization keeps the idle pair together and passes this test.

### A different normalization under selection

For the case without joint advice write $`U,V`$ also for the two word domains, $`L(u),D(v)`$ for their linear field sums of ranks $`d_L,d_D`$, and $`d=1/p`$. Use the two product weights $`\lambda_U=(\pi_U+\mu_U)/2`$ and $`\lambda_V=(\pi_V+\mu_V)/2`$. Define

```math
 W_{uv}=\frac{\mu(u,v)}{\sqrt{\lambda_U(u)\lambda_V(v)}},
 \qquad T_a=W\odot S_a .
```

For unit-bounded local vectors their correlation on the retained law is at most $`\|T_a\|_{\rm op}`$, by absorbing the square roots of the two weights. Inactive coordinates can instead be fixed jointly before bounding the active ones. Write $`e_u=\sum_v W_{uv}^2`$. Since $`\mu\le d\pi`$ and $`\pi_V/\lambda_V\le2`$,

```math
 e_u\le2d\,\pi_U(u)\frac{\mu_U(u)}{\lambda_U(u)},
 \qquad
 \sum_u\frac{e_u^2}{\pi_U(u)}\le4d^2,\qquad
 \sum_u e_u\le2d.
```

The middle inequality uses $`\lambda_U^2\ge\pi_U\mu_U`$. Expand the fourth trace on rectangles. Averaging the mask forces equal left totals, equal right totals or equal sums across a diagonal, by the three factors of the cubic polarization. For equal left totals the rectangle sum over the other two vertices is bounded by $`e_ue_{u'}`$ by Cauchy–Schwarz. Grouping rows by total and applying Cauchy–Schwarz with $`\pi_U`$ gives $`4d^2\,2^{-d_L}`$. The column term is symmetric. For equal diagonal sums bound each product by the mean of the squared opposite-pair products. Both diagonals have the same equality condition in characteristic two. For any fixed field sum, the total squared entry weight is at most $`4d^2\,2^{-h}`$, since $`W_{uv}^2\le 4d^2\pi(u,v)`$. Multiply by the total squared weight. Thus

```math
 \mathbb E_a\|T_a\|_{\rm op}^4
 \le \mathbb E_a\mathrm{Tr}\big((T_aT_a^*)^2\big)
 \le4d^2(2^{-d_L}+2^{-d_D})+8d^3\,2^{-h}.
```

At uniform weights alone, bounding three entries of each rectangle by their density cap gives $`d^3(2^{-d_L}+2^{-d_D}+2^{-h})`$ by fixing the fourth corner. The product-vector expansion for a single simulator now bounds each squared coefficient at fixed masks by $`2^{2q}`$ times the product of the active squared norms. Average over masks and apply Cauchy–Schwarz to use the square root of the displayed fourth moment in each copy. Thus the rate in the density proof can also use minus half the binary logarithm of the fourth-moment bound. The mixed estimate reduces the worst power on the first two terms. At a thin single row in an eight-by-eight table, changing weights reduces the fourth trace from 64 to $`256/81`$. Neither estimate licenses substituting the retained law into the independent binary rank formula. The [one-sided parent estimate](what-a-correlated-success-flag-costs-at-the-late-cubic-question.md#a-conditional-matrix-at-one-cut) at `00e46db1b` gives the better leading rate on unbalanced cuts, using the conditional columns. Its equal-total term and polar fiber bound cover repeated and overlapping images in these tests.

## What the extra hypothesis buys

Consider joint advice on the endpoints conditional on the cube label $`y=x^3`$. At odd width $b$ with a full uniform input these labels are uniform since three is coprime to $`2^b-1`$. A phase version of the [Bell control](one-late-parity-of-the-cube-with-only-local-answers.md#perfect-late-answers-and-poor-simultaneous-readout) is

```math
 |\psi_y\rangle=2^{-b/2}\sum_i(-1)^{y\cdot i}|i,i\rangle .
```

Both local densities are independent of $y$. Measuring translation by $a$ at each endpoint answers perfectly without a send, since the product translation has eigenvalue $`(-1)^{a\cdot y}`$. The joint states are orthogonal. At unit retention the two marginal factors are one while $`\Gamma=2^b`$. Shared memory conditioned on the flags is therefore a genuine extra input. Observing only input frequencies or charging only marginal advice would miss this control.

The bound in (2) uses any supported comparison state and a quadratic moment. [Jain and Nayak, Theorem 1](https://arxiv.org/pdf/1103.6067#page=3) give a fidelity approximation dominated by a multiple of a reference state. One cannot assume that approximation is a positive part of the original input. A rank-one conditional block has no smaller positive block on a different ray. For a proposed approximation to the full repeated classical and quantum law, first fix the simulator at its cost on the true input and measure the reference flags in the analysis. One trace norm error on that whole block then bounds the change in the mean sign, by contractivity and its norm-one score observable. This requires neither a communication rate on the substitute nor a new error per simulated copy. The one-shot domination depends on the accuracy. The transfer to a charge in ordinary average information remains a separate question here.

The initial comparison of conditional quantum information complexity, amortized channel simulation and postselection used Touchette's reference convention to choose an actual conditional input and test idle copies. [Laurière and Touchette v1, Proposition 51](https://arxiv.org/pdf/1701.02062v1#page=32) uses the product-input exact phase comparison. [Jain, Wei, Yao and Zhang, Theorem 7](https://arxiv.org/pdf/1405.6015#page=6) concerns approximate generation of a classical law by positive semidefinite rank. Here one already has that law and must answer a later random question. Searches for multipartite XOR games, prior input advice, collision divergence and state generation do not settle priority for the combined bound.

## Verification

Run the [retained input tests](../experiments/check_retained_flags_before_pricing_the_two_receivers.py) at `4dee7a7e9` and [joint advice tests](../experiments/checking_joint_advice_against_a_fresh_pair_of_masks.py) at `ebb8c4ae6` from the repository root with Python and NumPy.

```sh
python3 -B experiments/check_retained_flags_before_pricing_the_two_receivers.py
python3 -B experiments/checking_joint_advice_against_a_fresh_pair_of_masks.py
```

The first enumerates 525 binary filters with 6,240 two-way comparisons and adds 31 fractional filters. The second expands a qubit round trip on noncommuting conditional densities at retention $`27/64`$. All 1,024 ordered pairs and their operator bounds passed. The optimized collision factor was about 4.396327. Adding a true idle register preserved it. Deleting a coupled diagonal of idle and active flags reduced the moment at the same comparison state to about 4.083174 without renormalization. All 64 phase and mask pairs on three bits gave exact answers with joint factor eight. These are numerical controls. The [independent-input code](../experiments/receiver_information_for_two_coherent_cubic_answers.py) at `b7088b584` and the [conditional estimates](../experiments/conditional_row_estimates_for_late_cubic_questions.py) at `e68f5d089` also replayed.

Run `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/JointAdviceMaskPairs.lean` with Lean 4.19. The ordered overlap lemma uses only `propext`, `Classical.choice` and `Quot.sound`. The operator expansions, simulation and information conclusions are written proofs. They impose a particular way of receiving and answering a fresh question. No such restriction follows for a general witness algorithm.
