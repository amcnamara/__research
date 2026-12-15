# Correcting a fully supported noisy cubic answer

[A cap on actual deliveries](too-few-messages-to-correct-a-rare-cubic-error-cheaply.md) changes the price of correcting a rare error. An embedding into orthogonal pairs gives the capped lower bound, and stopping the repeated returns at a shorter even length gives the corresponding upper.

[Two arbitrary states at the first site](correcting-a-padded-cubic-sign-from-a-local-quantum-state.md) give a matching root fidelity law for exact correction, using one shared clock with private activity lengths.

A silent answer flipped with probability $q$ can be substantially more expensive to correct than a different record that uses exactly the same amount of advance information. For the noisy record specified below the optimal summed receiver information for **exact** correction is

```math
 \Theta(\sqrt q\,h^2)
```

as $h$ grows with $`0\lt q\le1/2`$ and $`\log(1/q)=O(h)`$. The lower bound holds for arbitrarily small positive $q$. The protocol attaining the upper order may send many physical qubits. The comparison concerns their information on the actual prior.

We also give a lower bound for arbitrary initial quantum records with no rejection. It has a separate additive cost. In particular the classical mixing order $`\delta h^2`$ is optimal when the joint information budget is $`1-\delta`$ bits, the averaged private input is a product and $`\delta h\to\infty`$. The case of general rejection after interaction remains separate.

## Registers and protocol

Take $h$ fair independent bits and an affine label $x$ with these as its variable coordinates in $`\mathbb F_{2^{h+1}}`$, highest coordinate one. The public mask $a$ is an independent uniform binary linear functional and the required sign is $`S=(-1)^{a(x^3)}`$. At the left end place an extra independent pad $U$ uniform on the signs and a tag $`U S Z`$, with independent noise sign $Z$ negative with probability $q$. The site can locally compute $`Y=S Z`$. The pad and tag are both retained as input. The tag has full support at every mask, pad and word. Its marginal after averaging out the mask is independent of the flags, including the pad, because $`x^3\ne0`$.

In bits, the mask's mutual information with **all** private inputs is $`1-H_2(q)`$, where $`H_2`$ is binary entropy. In the [fitted-state obstruction](when-the-cubic-reply-must-be-perfect-whenever-it-is-kept.md#a-comparison-with-a-vacant-answer-direction), a unitary that moves the wrong direction costs only $`2q`$ in squared error when every trial is active. We must price the actual exchange needed to correct the answer.

At each cut and fixed mask group the two sides into Alice and Bob. Use the full purification of the actual conditional input. A message $M$ contributes $`I(M:R\mid B)/2`$ bits with $R$ the reference and $B$ the receiving side before delivery. Count both directions of the original protocol. A message across several cuts is counted at each. Write $`C_j(a)`$ for the sum at cut $j$ and $`C_j=\mathbb E_a C_j(a)`$. Retain all local environments. Prior entanglement independent of the input is allowed. A mask may determine the schedule.

Each site emits a sign, and the product must equal $S$ with probability one on the source. There is no other output referee. Processing of auxiliary classical modes is specified below. Entropies and relative entropies throughout this note are in bits.

## Reverse charges on a correlated input

Grant the [clean return of Cleve, van Dam, Nielsen and Tapp, v3 Sections 2.1–2.2](https://arxiv.org/pdf/quant-ph/9708019v3#page=4) and [Laurière and Touchette v1, Lemma 3, Proposition 51 and Section 9.4](https://arxiv.org/pdf/1701.02062v1#page=32). In their derivation of Proposition 51 equality (9.6) uses product inputs. Here the initial information can almost equal the final information. We need its subtraction, and the [earlier warning about the reverse run](information-received-after-a-late-cubic-parity-challenge.md) still applies to imperfect answers.

Fix the actual mask. Purify the classical flags with orthogonal copies on the reference. Purify any additional input memory conditionally, and keep the full purifying system. Dilate all local signs isometrically. After the protocol, apply a minus phase locally at every negative output. On the true pure state this operation is exactly the external phase $S$ controlled by the reference copies of the flags. Indeed on each word only the required sign product has nonzero norm. This equality on the state suffices. No player needs the entire product or access to the reference.

Now reverse the actual protocol. Local dilations can be completed to unitaries. At every inverse send the state is exactly the corresponding forward state up to that **same reference unitary**, since the latter commutes with all operations on the players. In particular it is unnecessary to assume independence under coherent conditioning on a register. The mask was fixed before purifying. The full conditional information is invariant under this change of the reference. At a send the two unhalved costs for opposite assignments of the receiving party agree by purity, both equal to

```math
 H(MA)+H(MB)-H(A)-H(B),
```

where $`A,B`$ exclude the transferred system. The reverse of every send therefore costs exactly its own forward price.

Split $`R=R_A R_B`$ in any fixed manner for this mask and cut. Monitor $`I(R_A:B R_B)`$ on Bob's current holdings $B$. Sending to Bob increases it by $`I(R_A:M\mid B R_B)\le I(R:M\mid B)`$. Sending away from Bob cannot increase it. In the complete forward and reverse process exactly one direction for each original wire sends to Bob. Hence

```math
 2 C_j(a)\ge I_{\rm final}(R_A:B R_B)-I_{\rm initial}(R_A:B R_B).
 \qquad (1)
```

The final state has the original registers back with phase $S$. No extra wire to convert the product into a single sign was used.

## Opposite mixtures for the noisy answer

Cut the variable word as $`u,v`$, $j$ bits on the left. Put $`l=\min(j,h-j)`$. In the matrix $`S_{uv}`$ of target signs at the fixed mask, the only cross term in the exponent is the binary bilinear form $`a(u v(u+v))`$, with the coordinates embedded in the field. Denote its binary rank by $r$. The normalized matrix has $`2^r`$ equal nonzero singular values by orthogonality of the distinct binary characters, including arbitrary row and column signs. Thus

```math
 S^* S/2^h=P/2^r,\qquad Q=|+\rangle\langle+|
```

with $P$ a rank $`2^r`$ projector and $Q$ the uniform pure state on the right word. We identify $`|v,v\rangle`$ with $`|v\rangle`$ in Bob's system and its reference copy. The [rank calculation](charging-the-attempt-when-a-cubic-answer-can-abort.md#a-verifier-price-on-the-original-product-input) gives $`\mathbb E_a 2^{-r}\le2^{1-l}`$, hence $`\mathbb E_a r\ge l-1`$.

Use on $`R_A`$ the copies of $u$, pad and tag, and on $`R_B`$ the copy of $v$. The independent shared resource cancels in (1). At both endpoints, conditioning on the left copy after tracing Alice leaves a pure state on the right data and reference. Thus (1) compares the two right entropies.

Relabel the tag together with the pad as $`Y,U`$ on the left. Drop the independent pad factor in this calculation. For

```math
 c=(\sqrt{1-q}+\sqrt q)/\sqrt2,\qquad
 s=(\sqrt{1-q}-\sqrt q)/\sqrt2,
```

the normalized coefficient matrix, indexed by $`(u,y)`$ and $v$, has entries $`(c+s y S_{uv})/\sqrt{2^{h+1}}`$. After applying the target phase these are $`(c S_{uv}+s y)/\sqrt{2^{h+1}}`$. Summing over both orthogonal $y$ rows kills the cross terms. The initial and final right states are therefore

```math
 \sigma_b,\quad \sigma_d,\qquad
 \sigma_t=(1-t)Q+tP/2^r,\quad
 b=s^2,\quad d=c^2=1-b .
```

Crucially this leaves the noisy guesses in the initial coherent state. There is no conditioning that reveals the wrong trials.

Define $`g(t)=H_2(t)+t\,r-H(\sigma_t)`$. This is the conditional entropy of the binary mixture label given the quantum system. It is concave by strong subadditivity and lies in $`[0,1]`$. Since $`g(0)=0`$ and $`b\le d`$, we have $`d\,g(b)\ge b\,g(d)`$. Therefore

```math
 H(\sigma_d)-H(\sigma_b)
 =(d-b)r+g(b)-g(d)
 \ge(d-b)(r-2).
```

This removes a constant additive loss even at tiny $`d-b=2\sqrt{q(1-q)}`$. No orthogonality between $Q$ and $P$ is required. Summing the averaged (1) now gives

```math
 \sum_j C_j\ \ge\ \sqrt{q(1-q)}
 \left(\left\lfloor h^2/4\right\rfloor-3(h-1)\right).
 \qquad (2)
```

## Exact correction by repeated returns

Grant [Braverman, Garg, Ko, Mao and Touchette v1, Section 8, Protocol 5](https://arxiv.org/pdf/1505.03110v1#page=35), which credits the low-information AND reflections to Jain, Radhakrishnan and Sen. That section also examines positive mass on the exceptional input. The [recombined query comparison](a-weak-late-answer-after-skipped-queries-recombine.md) already has the precise cancellation and accumulation schedule at perfect accuracy for a controlled sign. Its active amplitude does not by itself price the information in an actual prefix message.

Choose the even integer $`k=2\lceil1/(2\sqrt q)\rceil`$. Alice starts with a zero coin. Repeat the following $k$ times.

1. Rotate the coin by $`\theta=\pi/(2k)`$.
2. Use the [coherent prefix return](information-received-after-a-late-cubic-parity-challenge.md#what-the-return-costs) to apply $S$ only on component one. A blank travels when the coin is zero. Otherwise a copy of the accumulated prefix travels. At the last site phase the nonblank message according to the actual mask and word. Return and erase each prefix extension.
3. On component one apply $`-Y`$ locally. The combined phase is $`-YS`$.

For a correct guess the reflection reverses the rotation, so each pair of steps cancels. For a wrong guess all rotations accumulate to $`\pi/2`$. Alice flips her guess exactly when the final coin is one. All other sites answer positively. The conclusion is exact at the given real rotations and needs no measurement during the procedure.

Immediately after the $t$-th rotation the probability of a nonblank is

```math
 \epsilon_t=(1-q)\mathbf1_{\{t\ {\rm odd}\}}\sin^2\theta
                +q\sin^2(t\theta).
```

This applies to the actual input for every mask. During both passes of that step this probability is preserved. At cut $j$ the nonblank space has dimension $`2^j`$. By pinching blank versus nonblank and bounding the two block entropies, each crossing costs at most $`H_2(\epsilon_t)+j\epsilon_t`$ bits of message entropy, which bounds its half information. This needs neither a fresh input on the return nor independence between the messages.

Each $`\epsilon_t\le (1+\pi^2/4)q`$ and $`k\le3/\sqrt q`$. It follows that

```math
 \sum_j C_j\le (h-1)\sum_{t=1}^k\big(2H_2(\epsilon_t)+h\epsilon_t\big)
 =O\big(\sqrt q\,(h^2+h\log(1/q))\big).
 \qquad (3)
```

The communication volume is $`O(k h^2)`$ qubits irrespective of occupancy. This can be exponential. These are communication statements in the exact local operation model, without a uniform circuit compilation guarantee.

By contrast a [different record at the same budget](when-a-uniform-cubic-question-is-correlated-with-the-private-input.md#a-silent-source-at-the-threshold) can announce whether to give a perfect padded answer or use the ordinary coherent return. Choose the latter with probability $`\delta=H_2(q)`$. Its total charge is at most $`\delta(h-1)(h+2)/4`$. In particular $`\delta=o(\sqrt q)`$ as $`q\to0`$. Concentrating the unknown answers in a recognizable mode can be strictly cheaper.

## General quantum memory with no rejection

Here the mask is uniform, the flag word is classical and quantum memory may be distributed arbitrarily. Write $`\rho^a_{WE}`$ for the conditional private input and $`\pi_0`$ for fair product flags. Put

```math
 D_a=D_{\rm bits}(\rho^a_{WE}\Vert\pi_0\otimes\rho_E),\qquad
 \Lambda=\mathbb E_a D_a=I(A:WE)+D_{\rm bits}(\rho_{WE}\Vert\pi_0\otimes\rho_E),
```

where $`D_{\rm bits}`$ in this display denotes ordinary relative entropy **in bits**, and $`\rho_E`$ is the actual unconditional marginal. For the product marginal this leaves just the joint mask information. A mask alone can be independent even if a right-hand register already stores every input bit. That latter source admits a silent perfect answer and pays in the second term.

For a given cut choose binary coordinates so the cross phase is $`(-1)^{X\cdot Y}`$ on $r$ bits of each side. The other phases are local signs and can be removed at the endpoint. Use the canonical square-root purifications of the true conditional input and the reference product, with the same basis, and put

```math
 f_a=\mathrm{tr}\big(\sqrt{\rho^a_{WE}}\sqrt{\pi_0\otimes\rho_E}\big).
```

By [Carlen and Lieb, v2 (2.9)](https://arxiv.org/pdf/1402.3840v2#page=4), $`f_a^2\ge2^{-D_a}`$. This is an overlap on a fixed mask. No independent purifications of correlated input halves are assumed.

Use on $`R_A`$ only the reference copy of the selected $X$ and on $`R_B`$ **all remaining reference registers**. Tracing Alice makes this $`R_A`$ classical since Alice also holds $X$. Write $`p_x`$ for its probabilities. For the initial term in (1), extend Bob's ensemble by all the remaining systems except the two copies of $X$. Each conditional vector $`\phi_x`$ is now pure. The similarly extended reference vector $`\phi_*`$ is independent of $x$ after removing these copies. The mean occupied weight of its direction satisfies

```math
 \sum_x p_x|\langle\phi_*|\phi_x\rangle|^2
 \ge\left|\sum_x\sqrt{p_x/2^r}\langle\phi_*|\phi_x\rangle\right|^2=f_a^2 .
```

Projection onto that direction and its complement increases the entropy of the average state. The complementary part has rank at most $`2^r`$, by the number of original vectors. Hence the extended Holevo information, and therefore the original initial term, is at most $`1+(1-f_a^2)r`$.

After the phase, Bob together with $`R_B`$ can test the Fourier basis on the duplicated $Y$ register. On the phased reference product the test recovers $X$ with certainty. Its correct projector therefore has probability at least $`f_a^2`$ on the phased true state. This comparison is internal to (1), without giving a reference to any player in the protocol. Fano's inequality and $`H(X)\ge r-D_a`$ lower bound the final information by $`f_a^2r-1-D_a`$.

Using (1) gives $`2C_j(a)\ge(2f_a^2-1)r-2-D_a`$. To average with a mask-dependent rank use $`(2f_a^2-1)r\ge(2f_a^2-1)l-(l-r)`$. The rank deficiency has mean at most one. Jensen now yields

```math
 2 C_j\ge (2^{1-\Lambda}-1)l-3-\Lambda.
```

For $`\Lambda\le1-\delta`$ the total is at least

```math
 \frac{2^\delta-1}{2}\left\lfloor h^2/4\right\rfloor-2(h-1).
 \qquad (4)
```

The additive term matters. This comparison can be vacuous for shrinking $`\delta`$ with bounded $`\delta h`$. The specific noisy tag admits (2) without this issue. [Lean](../lean/NoisyCubicReturn.lean) checks the conditional-entropy chord subtraction and the rank-loss inequality in `NoisyCubicReturn.opposite` and `selected`.

## Activation and controls

On a common exogenous activation with probability $p$ and persistent orthogonal copies at both ends, take the stipulated input on the active mode and a fixed dummy execution on the other mode. The [conditional cost split](charging-the-attempt-when-a-cubic-answer-can-abort.md#when-a-measured-announcement-can-be-used) multiplies the active costs by $p$. If the inactive private input carries no mask dependence, the joint information budget also scales by $p$. This grants no free shared announcement generated during the protocol. An endogenous abort can leave part of the output outside the prescribed sign subspace. In that case the local phase need not equal the target phase on the initial reference.

The [four-send calculation](../experiments/reversing_the_exact_cubic_answer_with_a_noisy_pad.py) has Alice emit her unpadded guess and send the prefix and guess. Bob stores the correction and returns the message. Both apply their local signs after unloading. Running back gives the following averages over eight masks. The four wire entries are unhalved.

| Crossover | Out | Return | Undo return | Undo out | Initial information | Final information |
|---|---|---|---|---|---|---|
| $`1/16`$ | $`1.337290`$ | $`1`$ | $`1`$ | $`1.337290`$ | $`0.483207`$ | $`0.681635`$ |
| $`2^{-14}`$ | $`1.000943`$ | $`1`$ | $`1`$ | $`1.000943`$ | $`0.652470`$ | $`0.658661`$ |
| $`1/2`$ | $`2`$ | $`1`$ | $`1`$ | $`2`$ | $`0`$ | $`0.5`$ |

The code checks $`4328`$ mask and cut pairs through dimension $`9`$, comparing the two density formulas on representatives of every rank and projector overlap. It also embeds a noncommuting qubit by $`|i\rangle\mapsto|i,i\rangle`$. On the $`160`$ full-rank masks in dimension $`9`$, the product control has mean $`f_a^2=0.85495`$, Fourier success $`0.86468`$ and initial and final information $`1.05704,3.75840`$ bits. With a biased first bit and an extra longitudinal memory term, these values become $`0.75032,0.85458,1.06983,3.48193`$. The per-mask relative entropy uses the logarithm of the **fixed unconditional** memory. Subtracting the two entropies directly before averaging need not give $`D_a`$.

The [repeated prefix test](../experiments/sending_only_the_active_prefix_to_correct_a_noisy_cubic_answer.py) uses the same two variable bits. For $`q=2^{-14}`$ and $`k=128`$, direct half information totals $`0.03535664`$ outbound and $`0.03559228`$ on return, below a combined message entropy of $`0.41194914`$. Every label succeeds exactly by the rotation identity. Dephasing the coin after each step removes the phase. The flip probability becomes $`(1-\cos(2\theta)^k)/2`$ independently of correctness, giving error $`0.01897030`$.

As a separate sum of bounds at $`h=4097`$ and $`q=2^{-20}`$, (2) and (3) give between $`4085.998`$ and $`28699.704`$ receiver bits. The recognizable mode costs at most $`85.834`$ bits on the same information budget. At $`q=1/64`$ even (4) gives more than $`167661`$ bits for general memory within that budget. No large state simulation, general computational separation or witness algorithm is asserted.
