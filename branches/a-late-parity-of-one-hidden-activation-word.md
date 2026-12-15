# A late parity of one hidden activation word

The question is whether a file of correlated answers can still cost as much to remember as its underlying message. A [repeated public pattern](a-late-answer-from-a-fixed-population-of-forced-signs.md#actual-signs-and-the-failure-of-a-repeated-pattern) needed just one coin. Here the answers are all the nonconstant parities of a uniform hidden word. At weak bias, access with zero query weight on **one** sign can save a factor growing as the reciprocal bias compared with no queries.

## Input and statements

For a positive integer $k$, let $x$ be uniform on $`\mathbb F_2^k`$, $`s=2^k`$ and $`r=s-1`$. For each nonzero vector $j$ put $`y_j(x)=(-1)^{j\cdot x}`$. Draw one private payload for this position from its law of sign $`y_j(x)`$, independently given $x$. The two sign laws have disjoint support. Use the [normalized cross witness](the-information-price-of-a-weak-late-answer-at-expected-cost.md#inputs-and-comparisons) of scale $A$. The original signed activations below give one realization.

A preprocessor sees all payloads $X$ and retains $M$ including all accessible records and any usable part of prior entanglement. Charge $`I=I(X:M)`$ in bits. The uniform nonzero $j$ arrives afterwards. One consumption of this state and ordinary coherent bit probes anywhere in $X$ are allowed. Write $`\beta=\mathbb E[y_j(x)\,\mathrm{answer}]\gt0`$. Each sign is fair at every requested position. The answer takes values $`\{-1,1\}`$. Use finite protocols. The comparison charges mutual information. A register of $b$ qubits retains at most $b$ bits without other accessible records, and sending $b$ qubits to a holder of independent entanglement can convey at most $`2b`$ bits.

For binary relative entropy in bits write

```math
d(p\|q)=p\log_2(p/q)+(1-p)\log_2((1-p)/(1-q)).
```

* With **no fresh queries** the exact minimum information is

```math
J_k(\beta)=d\left(\beta+\frac{1-\beta}{s}\,\middle\|\,\frac1s\right).
\qquad (1)
```

* For a worst-case cap $T$ on slots, let $`\eta=4T/A`$. Put

```math
u=\frac{1/\sqrt r+\eta}{1+\eta},\qquad
q=\frac{u^2}{1+u^2},\qquad
B_k(\beta,\eta)=d\left(q+(1-q)\frac{(\beta-\eta)_+}{1+\eta}\,\middle\|\,q\right).
```

Then $`I\ge B_k(\beta,\eta)`$. At $`\eta=0`$ this gives (1).

* Allow any number of slots. As in [the coherent weight model](a-weak-late-answer-after-skipped-queries-recombine.md), sum the squared norms of the active parts and use the geometric mean $`G=\sqrt{L_+L_-}`$ of the two conditional mean sums. Then

```math
I\ge \frac1t B_k(7/8,2048tG/A),\qquad
t=\left\lceil 12/\beta^2\right\rceil .
\qquad (2)
```

In particular $`G=o(\beta^2 A)`$ forces $`\Omega(\beta^2\min\{k,\log(\beta^2 A/G)\})`$ bits. Use infinity in the minimum at zero.

* With $`G=0`$ the **minimum** information in the regime $`\beta\to0`$, $`\log(1/\beta)=o(k)`$ is $`(1+o(1))\beta^2 k`$. In the same regime (1) is $`(1+o(1))\beta k`$. Both orientations of the zero weight give the same price. The upper bound can use a growing number of slots.

## Comparison with inner product communication

[Cleve, van Dam, Nielsen and Tapp, version three, Section 3](https://arxiv.org/pdf/quant-ph/9708019v3#page=7) convert a coherent inner product response to a whole-word measurement. Their overlap and Fano calculation gives a term quadratic in the bias times $k$, less at most one bit. One may supply the omitted zero question exactly. In this experiment a measurement using fresh input queries can learn more than was in the original state. Even with no fresh queries, the quadratic dependence misses (1). [Tomamichel, Schaffner, Smith and Renner, Theorem 6](https://arxiv.org/pdf/1002.2436#page=6) give the two-universal hashing bound against quantum side information with smooth min-entropy. Uniform nonzero binary linear forms satisfy its collision requirement since a nonzero difference is in exactly $`s/2-1`$ of their kernels. Our price is mutual information. A channel that reveals the whole word on a small fraction of inputs can have low min-entropy and still have small average information.

We use [Hoeffding 1963, Lemma 2, page 23](https://userpages.cs.umbc.edu/lomonaco/f08/643/hwk643/Hoeffding.pdf#page=11) for a scalar random variable of mean zero and bounded variance with an upper bound on its value. Grant all these comparisons. The residual step is to create **one signed observable** with controlled first two moments in an experiment independent of the retained state, even with the full address oracle. Then we test where the charge disappears if the active weights can differ.

## A frame for the individual signed scores

Keep $X$ as a formal basis label. The word $x$ is a function of $X$. On each fixed file let $`V_j`$ be the Hermitian contraction given by the reader's signed output observable pulled back through its isometry. Ancilla initialization and any control on the request are independent of the file. Let $`S_j`$ multiply by $`y_j(x)`$, and define

```math
H=\frac1r\sum_{j\ne0}S_jV_j .
```

This contraction is block diagonal in $X$. On the actual state its mean is $`\beta`$. Use the reference state with the same classical input law and independent unconditional mean memory.

Let $P$ be the [categorical matrix](the-cutoff-rate-for-two-unequal-quantum-query-weights.md#a-late-label-with-many-possible-values) on the $s$ possible words. For a pair of words take the tensor product of the cross witness or its adjoint at differing parities, and identity at other parities. Divide every block by $s$. The matrix is a positive contraction fixing the vector $w$ of square roots of the input probabilities. A bit difference mask filters it to norm at most $`1/A`$. Each query commutes with $P$ up to norm $`2/A`$, since at any address the phase version of the bit oracle gives this difference. Commuting through the reader and its adjoint gives

```math
\|[P,V_j]\|\le4T/A=\eta .
```

The same holds with many independently drawn files conditional on the word, even at known affine relabelings, since the cross product then uses more factors. This only requires the joint list of readings to identify the word.

Include $`S_0=I`$ for one identity. Orthogonality of characters and the diagonal blocks $`I/s`$ imply

```math
\sum_{j} S_j P S_j=I,\qquad
\sum_{j\ne0}S_jP^2S_j\preceq I-P .
\qquad (3)
```

For an independent unit memory vector $`\xi`$ write $`v=w\otimes\xi`$. Each $`V_jv`$ is within $`\eta`$ of $`PV_jv`$. The block row with entries $`S_jP`$ over nonzero $j$ has norm at most one and its range is orthogonal to $v$, by (3). Thus

```math
\left\|\frac1r\sum_{j\ne0}S_jPV_jv\right\|\le1/\sqrt r,
\qquad
|\langle v,Hv\rangle|\le\eta,\qquad
\|Hv\|\le1/\sqrt r+\eta .
```

Since $H$ is file diagonal, taking these moments on $w$ gives the classical file average. Mixing over independent memory vectors proves that the reference spectral distribution of $H$ has mean $`\mu`$ of magnitude at most $`\eta`$ and second moment at most $`(1/\sqrt r+\eta)^2`$.

## Convert moments to bits

The scalar spectral outcome of $`(H-\mu I)/(1+\eta)`$ under the reference has upper endpoint at most one, mean zero and variance at most $`u^2`$. Hoeffding's lemma bounds its exponential moment for $`\lambda\ge0`$ by

```math
q e^\lambda+(1-q)e^{-\lambda u^2}.
```

For clarity, the quadratic interpolating the exponential at one and tangent at $`-u^2`$ majorizes it to the left of one, by the sign of the third-order remainder. Its quadratic coefficient is nonnegative. Hence the law on the two interpolation points with mean zero and variance $`u^2`$ suffices. The actual mean is at least $`(\beta-\eta)/(1+\eta)`$. The relative entropy of the two input states is $I$ bits. Measuring the same observable in both and optimizing the exponential test over nonnegative $`\lambda`$ yields exactly the stated lower bound $`B_k`$, by rescaling the two interpolation points to zero and one. This measurement of the file label and memory is used only in the lower-bound proof.

With no queries, retain a word $z$ equal to $x$ with probability $`\beta`$ and otherwise independently uniform. Read its requested parity. The word is uniform and the conditional channel puts probability $`\beta+(1-\beta)/s`$ on the correct word and equal masses elsewhere. This attains (1). The information is about the entire file because the state depends on it only through $x$.

## Arbitrary coherent imbalance

Take $t$ fresh comparisons on the same word $x$. On each copy choose independently a uniform invertible binary matrix $U$ and a uniform translation $b$. Use the word $`Ux+b`$ and draw its complete physical file with fresh conditional randomness. Prepare one original state on each copy. At fixed choices of these public transformations every individual word is uniform. The total retained information in the product preparation is at most $`tI`$, by subadditivity on the averaged state and additivity on the conditional states. This comparison changes the data and pays for all preparations. It requires no cloning of a supplied state.

For target $j$ use physical request $`a=U^{-\mathsf T}j`$ and multiply the returned sign by $`(-1)^{a\cdot b}`$. For each fixed $x$ and $j$ the physical word and request are independent and uniform after averaging the transformation. This gives independent symmetric binary channels with correlation $`\beta`$ on the true target parity. Translation alone could miss the whole correlation on some $j$.

At **fixed transformations** and fixed $j$, compare the two possible target signs. In each copy a pair of files with opposite target signs has opposite physical requested signs. Run the readers on distinct registers, keeping their outputs coherent. Use the [two-sign Gram construction](the-geometric-mean-of-two-late-query-weights-with-advice.md#cancel-the-within-sign-changes-before-rescaling). Explicitly, for each starting label $z$ consisting of a file and a pure component of its prepared state, use the following vectors.

1. Stack the histories of active queries, each scaled by $`(L_-/L_+)^{1/4}`$ on physical plus and the reciprocal on physical minus. Add the same scaled histories after their oracle calls with the **target sign** as an orthogonal tag. Call this stack $`b_z`$. Across opposite signs the untagged products of scales are one, while tagged terms vanish. Within a target sign the tagged inverse histories exactly cancel the change in inner products. Averaging the squared norms over all data and transformations costs $`2tG`$, by the independent uniform physical requests. Take finite limiting scales if a weight is zero.
2. Use the [terminal correction](the-cutoff-rate-for-two-unequal-quantum-query-weights.md#balancing-the-code-comparisons) on the string of $t$ corrected outputs. Multiply each terminal output component by the fourth root of its likelihood ratio under the opposite versus the true target sign, for the **averaged** product channels. Write the resulting vector as $`a_z`$. The reciprocal multipliers preserve each opposite-sign terminal overlap. A zero under either channel means that output is absent on one side and can be dropped. On average $`\|a_z\|^2`$ costs $`(1-\beta^2)^{t/2}\le e^{-6}\lt1/256`$.

For starting state $`\xi_z`$, target sign $`\sigma_z`$ and oracle $O$ acting on the direct sum of all query addresses, the equal Gram matrices therefore give one isometry

```math
\xi_z\oplus(a_z\otimes|\sigma_z\rangle)\oplus O_z b_z
\longmapsto
(\xi_z\otimes|\sigma_z\rangle)\oplus a_z\oplus b_z .
```

This acts for all files at those fixed transformations and request. Run the [blank-start comparison](the-geometric-mean-of-two-late-query-weights-with-advice.md#use-neither-auxiliary-input) with $`K=1+\lfloor512tG\rfloor`$ external positions. The actual start has only the first summand, spread equally. In the ideal run spread the second too, and start the common auxiliary space with $`b_z/\sqrt K`$. Apply the oracle on that space and the isometry at each successive position. The first oracle call on the actual start can be omitted. The comparison reader thus has cap $`T=K-1\le512tG`$. It gives each position its own copy of the external **space**, sharing the amplitude of one input.

For a direct error estimate write the ideal final vector as $`v+h`$ with $v$ the target-tagged unit component and $h$ the remaining orthogonal component. The actual unit vector $u$ satisfies

```math
\|v+h-u\|^2=\|h\|^2=\|a_z\|^2+\|b_z\|^2/K .
```

Consequently $`\|u-v\|^2=2\,\mathrm{Re}\langle h,u-v\rangle\le 2\|h\|\|u-v\|`$. The probability outside the correct-tag subspace is at most $`4\|h\|^2`$, including all untagged outputs. The mean is at most $`4(1/256+1/256)`$. Some fixed transformations therefore attain gap at least $`7/8`$ over the files and late requests. For **every** fixed list the information was bounded by $`tI`$ and the cap by $`512tG`$. Apply the moment argument at the successful list, using $`2048tG/A`$ as the commutator upper bound. This proves (2).

For the order claim, when $`G=o(\beta^2 A)`$ the commutator bound vanishes. The reference Bernoulli probability in (2) is $`O(2^{-k}+(G/(\beta^2 A))^2)`$ and the alternative stays bounded below by a positive constant. Binary relative entropy is therefore at least a constant times the stated minimum for growing $k$. For bounded $k$ use continuity at zero commutator.

## Zero weight on one sign

Suppose the mean negative weight is zero. The other case reverses the convention. For each request $j$, let $`S`$ now denote the span of all initial memory supports on the negative files and let $`R=S^\perp`$. Write the same letters for projections. On every vector in $S$ the reader has exactly the evolution with every oracle omitted, regardless of which file is used. Indeed all active parts must be zero on each pure component in the negative ensemble, by nonnegativity. At each step its state is consequently the one from the fixed oracle-free circuit. These vanishing linear conditions persist on the span.

Let $`p_j`$ be the average squared norm on $R$ conditional on the positive sign, and put $`p=\mathbb E_j p_j`$. Let $b$ be the largest gap obtained from this memory with no queries. Reading $R$ as plus and $S$ as minus gives $`p\le b`$. Another free strategy first measures these two projections, reports plus on $R$, and runs the oracle-free reader on $S$. It reproduces the negative probability. On a pure positive input with squared norm $u$ in $R$, dropping interference can lose at most $`\sqrt{u(1-u)}`$ in the probability of plus. In fact the signed observable is a contraction, so its off-diagonal terms cost at most twice this in signed expectation. Reporting plus on $R$ cannot hurt the diagonal term. By averaging,

```math
\beta\le b+\sqrt p,\qquad
b\ge\frac{\beta^2}{(1+\beta)^2},\qquad
I\ge J_k\left(\frac{\beta^2}{(1+\beta)^2}\right).
\qquad (5)
```

For the second inequality, if $`b\lt\beta`$ use $`(\beta-b)^2\le b`$. The last claim uses (1). If $`\beta\to0`$ and $`\log(1/\beta)=o(k)`$, (5) is at least $`(1-o(1))\beta^2 k`$, by expanding the binary divergence. In the same regime (1) is asymptotic to $`\beta k`$.

### Erasing the word on just one branch

Choose $`0\lt p\lt1`$. Prepare the pure advice

```math
|\psi_x\rangle=\sqrt{1-p}\,|\bot\rangle+\sqrt p\,|x\rangle .
```

After seeing $j$, coherently move each word basis state having positive requested sign into an enabled register. Leave the blank and all negative labels untouched. Only in the enabled sector compute $x$ from the original file, XOR it into the label and uncompute all work. Reading the signs of the $k$ coordinate questions suffices. There is always a finite reversible implementation by scanning the corresponding payloads. The positive input now has amplitudes $`\sqrt{1-p},\sqrt p`$ on blank and enabled zero. The negative input has the same blank amplitude with its other component in the inactive sector.

Test for the normalized equal superposition of blank and enabled zero, reporting plus exactly upon success. The signed gap and information are

```math
\beta=\sqrt{p(1-p)}+p/2,\qquad
I=H_2(\lambda)+\lambda\log_2(s-1),\qquad
\lambda=p(1-1/s).
```

The nonzero eigenvalues of the mean state are those of the matrix of inner products divided by $s$, namely $`1-\lambda`$ and $`p/s`$ with multiplicity $`s-1`$. Thus for the small solution $`p=(1+o(1))\beta^2`$ the information is $`(1+o(1))\beta^2 k`$ in the stated regime. Every call has active weight $p$ on plus and zero on minus. This does not give a zero-slot algorithm. At faster vanishing biases the entropy of the small component can be significant and (5) alone need not match it.

## Physical entry and checks

Use the [tripartite signed activation pair](the-quantum-adversary-cost-of-a-late-public-choice.md#return-to-numbered-activations) with $k$ history names and one marker. Fill the zero history with a known fixed choice. At all nonzero histories use the requested signs of one word. Plus means arm zero is feasible. There is a genuine logical extension on that arm and none on the other. The two trials have the same body. One absolute position of either signed trial is public or exposes one bit of one payload up to complement. The reader may address the body of any history. There is no access in one call to the list of active positions or a parity of multiple rows. For lists of length $m$, width $`O(\log m)`$ and the earlier offsets, the number of variable positions is $`O(2^k m\log m)`$. Scanning even the entire body is polynomial in its explicit size. The preprocessor may do that before preparing its message. Memory dimension, charged information, oracle slots and active weights are different quantities.

The [numerical test](../experiments/check_a_late_parity_on_signed_positions.py) uses the [price and affine maps](../experiments/the_price_of_hidden_word_parities.py). The true payload laws are products conditional on the word. The following simulations of selected files rotate nuisance choices and check the full verifier on the indicated files.

* On the $343$-name example two hidden bits determine three active parities. For the full product of conditional choices, (3) passed on a test vector over $131072$ entries, contracting the tensors without storing the full matrix. A one-query circuit probed other histories. The projected and residual norms were about $`0.49207`$ and $`0.16688`$. A separate one-qubit example using three Pauli observables has correlation $`1/\sqrt3`$ and retains one bit, above the exact minimum of about $`0.59651`$.
* On $768$ verified words the arithmetic test answered one parity perfectly and always returned plus elsewhere. Its two weights were $22$ and about $`0.05136`$. Translation alone left gaps $1$, $0$, $0$. Over all $24$ invertible affine maps, every fixed word and target saw all twelve physical word and question pairs twice each. The gap became $`1/3`$ for each, preserving the two mean weights.
* On $442$ names with $9216$ private rows, the second test used every one of the $32$ words and every nonzero history, with $1984$ verified logical lifts. Each coordinate sign equals a parity of four absolute positions on this small family. The enabled branch XORs the four ternary readings directly into each bit of its label. The other sign has zero active weight. This uses $20$ physical slots in either orientation. The following rates are in bits.

| Enabled mass | Gap | Enabled cost | Advice | Minimum with no queries |
|---|---|---|---|---|
| $`1/64`$ | 0.131832 | 0.3125 | 0.188175 | 0.201513 |
| $`1/256`$ | 0.064331 | 0.078125 | 0.054643 | 0.061094 |

The scalar calculators also give $`J_{24}(1/4)=5.18872\ldots`$ bits and a bound of $`5.17743\ldots`$ at $`T/A=2^{-20}`$. This is a rate calculation. The small absolute-position pilot has $`A=\sqrt{392}/9`$, so its positive invocation counts do not operate at that small ratio.

[Lean 4.19](../lean/WholeParityWord.lean) checks the scalar distance, converted gap and zero-weight support calculations with trust zero using `propext`, `Classical.choice` and `Quot.sound`. The operator, information and asymptotic arguments are mathematical. The physical comparisons test a promised source. They supply no lower bound for unrestricted SAT or a consequence under $`\mathrm{P}=\mathrm{BQP}`$.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_a_late_parity_on_signed_positions.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/WholeParityWord.lean
```
