# Information received after a late cubic parity challenge

[Conditioning on an earlier success](what-a-correlated-success-flag-costs-at-the-late-cubic-question.md) retains the order of this bound even though the two input halves can become dependent. It uses a conditional Gram matrix in place of unmodified rank and charges any classical record separately.

On independent fair input flags, the [coherent return](the-entropy-of-the-messages-after-a-cubic-challenge.md#a-coherent-return-attains-the-order) has the right order even when charged only the conditional information in each message. At bias $`\beta`$ and input rank $h$, the lower bound is

```math
 C_{\rm total}\ge
 \frac{\beta^2}{8}\sum_{j=1}^{h-1}
 \left(\min(j,h-j)-\log_2\frac{8e}{\beta^4}\right)_+ .
 \qquad (1)
```

In particular it is at least $`(1/32-o(1))\beta^2 h^2`$ bits as $h$ grows with $`\log(1/\beta)=o(h)`$. This includes inverse-polynomial bias. There is a matching order upper bound with one independent bit per site and all columns independent. The argument works with average signed correlation, two separate answer bits at each cut, and arbitrarily many rounds. Here $`y_+=\max(0,y)`$ and $e$ is the natural exponential base.

## Which information is charged

Use the [fresh parity test](one-late-parity-of-the-cube-with-only-local-answers.md#what-happens-before-and-after-the-challenge). In the present comparison there are $m$ independent uniform bits $`w_i`$, one at each ordered site, and

```math
 x=x_0+\sum_i v_i w_i \in K=\mathbb F_{2^b},\qquad
 h=\dim_{\mathbb F_2}\mathrm{span}\{v_i\}.
```

The coefficients are public. The verifier broadcasts a fresh uniform binary linear functional $a$ on $K$. Every site answers one bit. The product of their signs times $`(-1)^{a(x^3)}`$ has expectation $`\beta\gt0`$, counting all replies, including internal failures. Equivalently the probability of a correct exclusive-or is $`(1+\beta)/2`$. The comparison is on the independent input law. An independent earlier herald is harmless. A filter correlating the flags, or prior shared work depending jointly on them, would require a new analysis.

The parties can share any finite entangled resource independent of the inputs. Local operations can depend on the local flags. Keep purifications, including the environments of measurements. Before the question there is no communication of input data. After it use any finite schedule fixed given the public question. Private branches can use vacuum symbols on those wires. Timing and destinations carrying private information must be encoded. Group the sites on either side of each cut into a two-party protocol. All processing within either side is local for this cut. Charge a long send at every cut crossed.

For a fixed cut and question let $R$ purify the uniform input density, by pairing each flag in the computational basis with a reference bit. With $`M_i`$ the message and $`B_i`$ the whole receiving side just before its arrival, charge

```math
 C=\frac12\sum_i I(M_i:R\mid B_i),\qquad
 C_{\rm total}=\sum_{\rm cuts}\mathbb E_a C .
```

Use the actual marginal at each transmission, before measuring any answer for credit. Entropies and information are in bits. This is [Touchette v1, Definition 8](https://arxiv.org/pdf/1404.3733v1#page=15). An initial pure shared resource can be part of the protocol. Always $`I(M_i:R\mid B_i)/2\le H(M_i)`$, by subadditivity and the entropy triangle inequality. The [wire entropy lower bound](the-entropy-of-the-messages-after-a-cubic-challenge.md#charging-answers-given-after-the-question) therefore leaves this question open.

[Laurière and Touchette v1, Proposition 51 and Section 9.4](https://arxiv.org/pdf/1701.02062v1#page=32) give the exact inner product comparison on product inputs using a phase and a reverse computation. Here the reverse may see a changed state. The calculation below exhibits this cost. [Braverman et al. v1, Theorem 5.7](https://arxiv.org/pdf/1505.03110v1#page=29) use generalized discrepancy and a direct product theorem for a maximum over input distributions and sufficiently small error. [Sherstov v1, Theorem 1.1](https://arxiv.org/pdf/1011.4935v1#page=4) includes a threshold requiring most copies correct. We need the given distribution and possibly only a vanishing excess over half. The step used here is to truncate the density of the joint correctness signs, controlling its first moment without ever requiring simultaneous correct answers.

## A cut of binary rank

At a fixed cut and mask let $`\alpha`$ be the signed correlation. Consider any test which, after local signs, is the sign of a binary bilinear form of rank $r$ in the two independent uniform input strings. Write $`H_2`$ for binary entropy. We show

```math
 2C\ \ge\ r\frac{\alpha^2}{4}-H_2(\alpha^2/4).
 \qquad (2)
```

**Simulate the answers.** Within each side form one exclusive-or of that side's answers. This is local. Use as the target channel precisely the two output bits of this procedure, with all other systems discarded at the end. Its zero simulation error is attained by the given protocol regardless of the error in solving the test. Empty dummy messages can implement alternation. By [Touchette v1, equation (3.21), Definitions 4–5](https://arxiv.org/pdf/1404.3733v1#page=11) and [Theorem 2](https://arxiv.org/pdf/1404.3733v1#page=16), for each $`c\gt C`$ and each fixed positive simulation tolerance $`\epsilon\lt1`$, all sufficiently large $n$ admit a simulator with at most $`cn`$ qubits for $n$ copies and trace norm error at most $`\epsilon`$ on each answer pair with its reference. Indeed the channel's information complexity at this tolerance is at most $C$. The original protocol and mask are held fixed as $n$ increases.

Measure the references in the computational basis. Equivalently feed independent uniform classical input pairs into the simulator. The reference measurement commutes with the protocol and selects exactly those input kets. Let $`Z_i`$ be the correctness sign of copy $i$, the product of its two answer signs and the target sign on its input pair. Their average mean $`\mu`$ differs from $`\alpha`$ by at most $`\epsilon`$. The signs can be correlated.

**Control all high degrees.** Set $`F(z)=2^n\Pr[Z=z]`$ on the uniform sign cube $`\{-1,1\}^n`$. Use normalized Fourier coefficients. For a subset $J$ of size $`\ell`$, its coefficient is the expectation of $`\prod_{i\in J} Z_i`$. A simulator sending $q$ qubits gives

```math
 |\widehat F(J)|\le 2^{q-r\ell/2}.
 \qquad (3)
```

The target sign matrix with uniform row and column weights has operator norm $`2^{-r/2}`$ after division by the square root of the number of entries. Invertible coordinates give a Hadamard matrix of order $`2^r`$, with duplicated rows and columns and local sign changes. Across the selected copies the norms multiply. Unselected inputs give normalized all-ones matrices of norm one.

For the answer matrix, grant [Linial and Shraibman, conference Lemma 10](https://www2.mta.ac.il/~adish/Pubs/Papers/ccfn.pdf#page=3), also [Sherstov v1, Theorem 2.6](https://arxiv.org/pdf/1011.4935v1#page=14). For each chosen $J$, sending the aggregate parity of the left replies on $J$ would cost one extra bit. Bounding the resulting acceptance matrix and converting probability to sign gives a factor at most $`2^{q+2}+1`$ in place of $`2^q`$, already sufficient for the limit. This is one aggregate in the analysis of a single coefficient. We never give a party all opposite replies.

For clarity, the same factorization argument directly gives (3). Expand the simulator isometry $W$ over all transmitted basis indices $s$, writing $`W=\sum_s A_s\otimes B_s`$. Keep all local work. For the two local sign observables $`D,E`$ of the selected answers the pullback has product factors $`A_s^*D A_t,B_s^*E B_t`$. For each side the sum of squared output norms over $`s,t`$ on a unit input is at most $`2^q`$, and likewise for adjoints. To see this, follow the forward local maps, the sign contraction and the adjoint local maps in reverse order. Fix all incoming basis indices during this traversal. There are at most $`2^q`$ choices because each crossing is incoming exactly once during the two traversals. With these fixed, the sum over outgoing indices of squared norms is at most the initial squared norm. At a send this follows by resolving a register in an orthonormal basis, and the other maps are contractions. This calculation uses the simulator's worst-case dimensions. It incurs no assumption on the information of reversing a modified state.

Compress the factors to the fixed local input kets on both sides of each matrix element. These norm bounds still hold. Apply the adjoint of the left compressed factor and the right compressed factor separately to the common prior entangled vector and stack over $`s,t`$. The resulting vectors depend on their own inputs only, have norms at most $`2^{q/2}`$, and their inner product gives the expected product of the two answer signs. Applying the normalized target matrix to these vectors gives (3) by Cauchy–Schwarz.

**Use the true density.** If (2) fails, take $`c\gt C`$ and $`0\lt\theta\lt\alpha^2/4`$ with $`r\theta-H_2(\theta)\gt2c`$. For $`u\ge\theta`$ through one, $`ru-H_2(u)\ge r\theta-H_2(\theta)`$ by convexity and the zero value at zero. Take the low-degree part $g$ of $F$ through $`d=\lfloor\theta n\rfloor`$. By Parseval, (3) and the binomial entropy bound,

```math
 \|F-g\|_2^2
 \le\sum_{\ell\gt d}\binom n\ell 2^{2cn-r\ell}
 \le(n+1)2^{-n(r\theta-H_2(\theta)-2c)} .
```

Here norms are against the uniform measure on signs. For large $n$ this gives $`\|F-g\|_2\le1`$. Hence $`\|g\|_1\le2`$ because $F$ is a probability density. The approximation $g$ itself can have negative values. Grant [O'Donnell, corrected text, Theorem 9.22](https://arxiv.org/pdf/2105.10386v1#page=262), $`\|g\|_2\le e^d\|g\|_1`$ for real degree at most $d$. An [external formal version for bit strings](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/BooleanAnalysis/LowDegreeMoments.html) gives the same estimate. This yields $`\|F\|_2^2\le2\|g\|_2^2+2\le10e^{2d}`$.

Write $`S=\sum_i z_i`$. Under the uniform law, $`\mathbb E\exp(\mu S)=(\cosh\mu)^n\le e^{n\mu^2/2}`$, by the power series. Since $`\mathbb E[FS]=n\mu`$, apply Jensen under the actual law to $`\exp(\mu S/2)`$, then Cauchy–Schwarz under the uniform law.

```math
 e^{n\mu^2}\le
 \big(\mathbb E[F e^{\mu S/2}]\big)^2
 \le\mathbb E[F^2]\,\mathbb E[e^{\mu S}]
 \le10e^{2d+n\mu^2/2}.
```

Thus $`n\mu^2\le4d+2\ln 10`$. Choose the fixed tolerance smaller than $`|\alpha|-2\sqrt{\theta}`$. Sending $n$ to infinity contradicts the bound. This proves (2).

[LateParityJointScore.density and score](../lean/LateParityJointScore.lean) verify the finite step from the squared tail, the low-degree norm comparison and the one uniform exponential moment. The Walsh theorem, channel simulation, factorization, rank and asymptotic applications are mathematical inputs. Lean 4.19 checked both statements at trust zero with only the standard axioms.

## Rank across the actual cuts

Select $h$ independent columns of the given affine map in their existing order. Use the cut just after selected column $j$ for $`1\le j\lt h`$. Write $`u,v`$ for the two field sums from the two sides. In the expansion of $`(x_0+u+v)^3`$, the cross term is $`u^2v+uv^2`$, binary bilinear. The rest contributes local signs.

At the selected cut restrict to the selected columns. Their two spans $`U,V`$, with the smaller called $U$, have zero intersection. Put $`l=\dim U=\min(j,h-j)`$. For each nonzero $`u\in U`$, the map $`v\mapsto uv(u+v)`$ is injective on $V$. Its only possible zeros in the field are zero and $u$. Thus a uniform mask annihilates its image with probability $`2^{-(h-l)}`$. Counting the nonzero vectors in the left kernel for the restricted rank $`r_a`$ gives

```math
 \mathbb E_a(2^{l-r_a}-1)=(2^l-1)2^{-(h-l)}\le1.
 \qquad (4)
```

Adding the other columns can only increase rank, so (2) holds with this restricted rank. No input bits were conditioned away in the channel simulation.

The bias might concentrate on masks of low rank. Write $`\alpha_a`$ for the original correlation given the mask and $`s=\mathbb E_a\alpha_a^2\ge\beta^2`$. Every cut uses this same correlation. Weighting masks by $`\alpha_a^2/s`$ relative to uniform and using Jensen for the logarithm gives

```math
 \mathbb E_a[(l-r_a)\alpha_a^2]
 \le s\log_2\frac{\mathbb E_a[\alpha_a^2\,2^{l-r_a}]}s
 \le s\log_2(2/s).
```

Average (2) and apply concavity of binary entropy and $`H_2(t)\le t\log_2(e/t)`$. At this cut

```math
 \mathbb E_a C
 \ge\frac{s}{8}(l-\log_2(2/s))-\frac12H_2(s/4)
 \ge\frac{s}{8}\left(l-\log_2\frac{8e}{s^2}\right).
```

Information is nonnegative. Taking the positive part gives an increasing bound in $s$. Substitute $`\beta^2`$ and add over the distinct cuts to get (1), using $`\sum_{j=1}^{h-1}\min(j,h-j)=\lfloor h^2/4\rfloor`$ for the asymptotic form. At exponentially small bias a fee is necessary. On $`h=b`$ uniform field bits, answering zero everywhere costs zero and has correlation $`2^{-b}`$, since only $`x=0`$ survives averaging over all masks.

## What the return costs

Take $`m=b=h`$ and the [earlier two-way protocol](the-entropy-of-the-messages-after-a-cubic-challenge.md#a-coherent-return-attains-the-order). Retain the first site's control in a coherent superposition with probabilities $`1-t,t`$. The message contains a vacuum or the active input prefix. At the far end impose the target sign on the active branch, uncompute the sign work, and erase the prefix in reverse on return. Clear the message at home. Measuring the control in the Pauli $X$ basis gives $`\beta=2\sqrt{t(1-t)}`$. The other replies are zero. Dephasing the branches would give zero correlation for this readout.

For a cut at $j$ write the input as prefix $u$ and suffix $v$. Put $`D_{uv}=(-1)^{a(x^3)}`$, $`m_u=\mathbb E_v D_{uv}`$, and

```math
 \lambda_u=\frac{1-\sqrt{1-4t(1-t)(1-m_u^2)}}2 .
```

At a send write $A$ for the left side, including its coin, $B$ for the right side, and $M$ for the traveling register. The joint state with reference is pure. Either receiving direction has unhalved conditional information $`H(MA)+H(MB)-H(A)-H(B)`$, evaluated on that send's actual state. In either direction $`H(A)=j+H_2(t)`$, $`H(B)=b-j`$, and $`H(MB)=b-j+H_2(t)+tj`$. The reference distinguishes the input words and the home coin distinguishes message branches. For $`MA`$ the two branches retain coherence. On the outward trip $`H(MA)=j`$. On return, for each prefix the remaining two-dimensional density has diagonal $`1-t,t`$ and off-diagonal $`\sqrt{t(1-t)}m_u`$, so $`H(MA)=j+\mathbb E_u H_2(\lambda_u)`$. In particular

```math
 I_{\rm out}=tj,\qquad I_{\rm back}=tj+\mathbb E_u H_2(\lambda_u).
```

Pricing the return at the outgoing rate can undercount. For $`0\le t\le1/2`$, one has $`0\le\lambda_u\le t`$. Including both sends and the normalization gives

```math
 C_{\rm total}
 \le\frac{b-1}{2}\big(bt+H_2(t)\big),
 \qquad t=\frac{1-\sqrt{1-\beta^2}}2 .
```

Thus in the stated regime the upper cost is $`O(\beta^2 b^2)`$. This protocol still uses $`O(b^2)`$ physical qubits across the line. Amortized simulation is used only to prove a lower bound.

## Checks

[The replay](../experiments/receiver_information_for_two_coherent_cubic_answers.py) counts every mask at widths three, five, seven and nine, checks (4) at every cut and calls the original answer and dephasing code. At widths three and five, $`576`$ direct pure-register calculations of conditional mutual information agree with the formulas. At width nine and $`t=1/82`$, the two sums from the formulas before halving are $`0.439024`$ and $`1.109643`$ bits. Marginal wire entropy over both directions is $`2.398325`$ bits.

Two rank-four copies with one shared Bell pair and two transmitted qubits give $`1{,}048{,}576`$ input and subset comparisons between explicit amplitudes and the stacked product vectors of (3). A different rank-two question has a zero-communication local strategy of bias $`1/2`$. On repeated copies the left party negates all replies when a single coin with success probability $`1/4`$ succeeds. The individual means are $`1/4`$, while the pair moments are also $`1/4`$. At twelve copies the first truncation with squared tail at most one has minimum $`3/16`$. At fourteen copies it has minimum $`-1/4`$ and squared tail $`0.834236`$ rounded. The density argument permits this change.

At $`b=4097`$, $`t=1/(1+b^2)`$, the integer fee $`50`$ suffices in (1). The lower bound exceeds $`0.1189724`$ bits and the return costs at most $`0.5029823`$ bits. These last values are bounds, with no simulation of a register of that size. The result concerns independent flags with no joint input-dependent resource before the question. It imposes no such communication model on arbitrary polynomial-time computation.
