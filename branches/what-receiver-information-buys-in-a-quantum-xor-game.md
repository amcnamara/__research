# What receiver information buys in a quantum XOR game

[The signed exchange with partner memory](what-one-site-knows-about-the-partner-in-a-signed-exchange.md) gives a local prior charge that still applies when entangled bias alone leaves the cost open.

December 15, 2026. Corollary of [the two rotations](approximating-an-interactive-protocol-by-rotating-the-two-directions.md), `2309efa08`, for `charging-receiver-information-by-two-modular-rotations-of-the-sent-registers`. Family 885.

## One execution with quantum questions

A referee chooses $i$ with probability $p_i$, sends the two parts of a density matrix $`\rho_i`$ to the players and wants the product of their two answer signs to be $`s_i\in\{-1,1\}`$. Denote by $`\omega^*`$ the supremum bias without communication, allowing arbitrary independent finite shared entanglement. Bias means expected signed product times the target, twice the success probability minus one. Set

```math
 \rho=\sum_i p_i \rho_i,\qquad G=\sum_i p_i s_i\rho_i .
```

Let a finite isometric interactive protocol of fixed schedule obtain bias $`\beta\gt0`$, keeping its local environments. Write $C$ for half the sum in bits of the conditional mutual information of each message with a **full purification** of the initial state, given the receiving registers before that delivery. The initial state is $`\rho`$ together with any independent pure entangled resource. An ensemble label alone can be a strictly weaker reference.

For $`L\ge4`$ and $`0\lt y\lt1/2`$, take $`B_L,A_{L,y}`$ from [the approximation lemma](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#statement) and put $`m_{L,y}=4(\ln2)A_{L,y}^2\tan(\pi y)/\pi`$. Then

```math
 \boxed{\displaystyle
 \beta\le 2B_L^2\omega^*+2\sqrt{m_{L,y}C}.}
 \qquad (1)
```

Thus, as $`D=\ln(\beta/\omega^*)`$ tends to infinity, set $`L=(D-\sqrt D)/2`$ and $`y=1/(\sqrt3 L)`$. Since $`B_L\le e^L`$ and $`m_{L,y}\sim 64\ln2/(3\sqrt3 L)`$,

```math
 C\ge \left(\frac{3\sqrt3}{512}-o(1)\right)
 \beta^2\log_2(\beta/\omega^*).
 \qquad (2)
```

No restriction on the number of messages enters the bound. In particular it applies at decreasing bias. The case $`\omega^*=0`$ cannot give positive bias, since products of Hermitian contractions span the real space of Hermitian matrices and then $G=0$.

## Why two factorizations suffice

For a Hermitian two-party input operator $H$, let $`b(H)`$ be the supremum of its pairing with a product of local Hermitian contractions using an extra independent shared state. That is, tensor $H$ with the state and take the trace against the product. Flipping one outcome allows the absolute value. Thus $`b(G)=\omega^*`$. Tensoring $G$ with another fixed pure entangled state preserves this supremum exactly, since the players can prepare that resource in advance or ignore it.

The required published estimate is [Regev and Vidick, Theorem 6.3, (35)–(36)](https://arxiv.org/pdf/1207.4939#page=38), the matrix form of the operator space Grothendieck inequality. See also [Haagerup and Musat, Theorem 1.1, Lemma 3.1 and Remark 3.2](https://arxiv.org/pdf/0711.1851#page=10). For a square operator $K$,

```math
 |\mathrm{Tr}(HK)|\le
 \big(g_{rc}(K)+g_{cr}(K)\big)b(H).
 \qquad (3)
```

Indeed use a row-column decomposition and a column-row decomposition of $K$ with costs arbitrarily close to the respective infima. Pad with zero terms to equal lengths and scale the common tensor so the two costs sum to two. This is precisely their constraint (36). The right side of their (35) is twice $`b(H)`$ by the observation immediately below (36), with homogeneity for unnormalized $H$. Different question dimensions can be padded with zeros, since strategies restrict by compression and extend by zero. Equivalently, decompose the bilinear payoff by Haagerup and Musat (3.5) and (3.6). Apply Cauchy–Schwarz to the two forms on their respective decompositions. A single common list of tensor factors is unnecessary.

Let $W$ be the protocol, $O$ its product answer observable, $T$ the contraction from the approximation lemma, and $`\eta`$ the initial independent resource density. The same operator $`K=T^*OT`$ has both oriented norms at most $`B_L^2`$. So (3) on $`H=G\otimes\eta`$ bounds the approximate signed score by $`2B_L^2\omega^*`$. This step keeps the independent resource inside the input until after using both factorizations.

The change in the true signed score is bounded by

```math
 2\sum_i p_i \left\|(W-T)(\rho_i\otimes\eta)^{1/2}\right\|_2
 \le 2\left\|(W-T)(\rho\otimes\eta)^{1/2}\right\|_2
 \le 2\sqrt{m_{L,y}C},
```

where the matrix norm is Hilbert–Schmidt. Expand the two terms of the difference using $`\|O\|,\|W\|,\|T\|\le1`$, then apply Cauchy–Schwarz and the lemma at a purification. This proves (1) for the **given ensemble**, even when the two signed mixtures overlap.

There is a uniform interpretation. Take the closed convex set of Hermitian observables on the two input systems induced by no-communication strategies with independent shared entanglement. Its support function is $b$. Mixing uses shared classical randomness, which the players may also obtain from shared entanglement. By (3) and finite-dimensional separation, $`K/(2B_L^2)`$ lies in this set. For each positive precision one strategy therefore approximates that scaled observable in operator norm, simultaneously on all inputs. Only the comparison of $T$ with $W$ uses the specified density. This says nothing about implementing the protocol channel, finding the strategy efficiently or bounding the size of its shared state.

## The power of the bias on a swap question

Let the local question dimension be $`d\ge2`$. Write $F$ for the swap on the two question registers and $`P_\pm=(I\pm F)/2`$. Send the normalized projections with probabilities $`\mathrm{Tr}(P_\pm)/d^2`$ and ask for their respective signs. This is the familiar pair of [symmetric and antisymmetric hiding states](https://arxiv.org/pdf/0810.2327#page=14), here with probabilities proportional to ranks and a product answer from the two sites. Then $`\rho=I/d^2`$ and $`G=F/d^2`$.

The entangled bias without communication is exactly $`1/d`$. Constant answers suffice. For the upper bound, expand the local Hermitian contractions in blocks $`X_{ij},Y_{ij}`$ on their ancillary registers. Contracting with $F$ gives $`\sum_{i,j} X_{ij}\otimes Y_{ji}`$, whose norm is at most $d$. Indeed $`\sum_{i,j} X_{ij}X_{ij}^*\le d I`$ by summing the diagonal blocks of $`XX^*`$, and $`\sum_{i,j} Y_{ji}^*Y_{ji}\le d I`$ by the analogous column sum.

For $`0\le r\le1/2`$ share two flags in the state

```math
 \sqrt{1-r}|00\rangle+\sqrt r|11\rangle.
```

Use a blank local message register on each side. Controlled on each local flag, move the local question into that blank when the flag is one. Exchange the two message registers, left first, then right. The second register is the one prepared in advance. The right player leaves the first received register untouched while sending. Each party then exchanges the newly received register with its own question position when its flag is one. Both leftover message registers are now blank. The two branches on the questions act as $I$ and $F$. Measure the two flags in the $X$ basis. For a question with sign $s$, the mean product is $`2s\sqrt{r(1-r)}`$. Hence

```math
 \beta=2\sqrt{r(1-r)},\qquad
 C=2r\log_2 d=\big(1-\sqrt{1-\beta^2}\big)\log_2 d .
 \qquad (4)
```

For the price, purify each maximally mixed input half independently by a maximally entangled pair. At **each** send, tracing out the rest of the sender removes the coherence between the flags because the sender keeps its flag. The receiver knows the branch from its own flag. On the zero branch the message is constant. On the one branch the message is maximally entangled with its own reference half, independently of the other registers including the previously delivered message on the return turn. Conditional mutual information is thus $`2r\log_2 d`$ per send before the half factor. The receiver does not measure the flag during the procedure. Actually dephasing it would give zero final bias.

Combining (2) and (4) gives minimum charge of order $`\beta^2\log d`$ when $`\ln(1/\beta)=o(\ln d)`$. For example $`\beta=1/\log_2 d`$ rules out a uniform lower of order $`\beta\log d`$. The scheduled volume of this particular protocol is still two full registers. The example does not establish the best constant.

The [direct test](../experiments/swapping_the_two_halves_of_a_quantum_xor_question.py) keeps both purifying registers. It computes each conditional mutual information by four Schmidt decompositions and checks each sign separately by projecting the reference. All 24 cases at dimensions two through five have errors below $`10^{-11}`$. Run `python3 -B experiments/swapping_the_two_halves_of_a_quantum_xor_question.py` with NumPy.

## Scope of the comparison

[Braverman, Garg, Ko, Mao and Touchette, Theorem 5.7](https://arxiv.org/pdf/1505.03110#page=29) already give a prior-free lower bound from generalized discrepancy for Boolean functions at small constant error. We grant that result. Here we use one specified density, an ensemble of possibly entangled questions and a variable bias, all on the same execution. The matrix inequality (3) and the hiding states are also prior tools. The useful step is the control of the **same** operator in both directions by receiver information. No priority or complexity-class claim follows.
