# The cutoff rate for two unequal quantum query weights

Consider [one late question with a retained state](the-geometric-mean-of-two-late-query-weights-with-advice.md#statement). There are $r$ independent inputs with a common balanced sign law, the reader has correlation $`\beta\gt0`$ on a uniform late index, and the geometric mean of its two conditional total active weights is $`G=\sqrt{L_+L_-}`$. Calls and skips can interfere. The preprocessor sees the whole file $X$, retaining state $M$ including all accessible records and any share of prior entanglement. The reader may use it once and probe any individual bit of the file. Let $`I=I(X:M)`$ in bits. Use the [normalized cross witness](the-information-price-of-a-weak-late-answer-at-expected-cost.md#inputs-and-comparisons) of scale $A$ for the prescribed two laws.

For arbitrary $`0\lt\beta\le1`$, including vanishing bias and unbounded weight ratios, we have

```math
G=o(\beta^2 A)\quad\Longrightarrow\quad
\frac Ir\ge (1-o(1))\,R_0(\beta),\qquad
R_0(\beta)=-\log_2\frac{1+\sqrt{1-\beta^2}}2 .
\qquad (1)
```

This improves [the binary amplification estimate](the-geometric-mean-of-two-late-query-weights-with-advice.md) from $`\beta^2/132`$ to a leading $`\beta^2/(4\ln 2)`$ for weak answers. The [sharp entropy price](a-weak-late-answer-after-skipped-queries-recombine.md) with small **arithmetic** mean has twice that weak-bias coefficient. Equation (1) alone leaves the gap open. The last section exhibits actual signed files on which the specific pairwise correction used here cannot close it.

## What the coding comparison supplies

[Arıkan, On the Origin of Polar Coding, version one, equation (10)](https://arxiv.org/pdf/1511.04838v1#page=3) defines the cutoff rate with a fixed input law. Substituting a uniform binary input and crossover $`(1-\beta)/2`$ gives (1)'s rate. His equation (9) concerns pairwise decoding errors. Section IV discusses how other architectures get beyond this rate. We grant the coding facts. The test here is the cost of maintaining **all inner products** in a query transformation. A small probability that a channel decoder chooses any rival does not supply that transformation.

[Chung, Liao and Qian, ITC 2020, Theorem 13](https://drops.dagstuhl.de/storage/00lipics/lipics-vol163-itc2020/LIPIcs.ITC.2020.8/LIPIcs.ITC.2020.8.pdf#page=8) bound a variable-length quantum random access encoding using entropy and the decoding probability on a random location. Their decoder for the encoding has no fresh access to positions of the truth table. Here it may query even other packages of data. Applying a binary information bound separately after conditioning on earlier message bits could count information about extra input fields repeatedly. We first give a direct estimate for recovery of one whole label.

## A late label with many possible values

Let each of $N$ positions have an independent uniform label in $`[s]`$. Its private payload consists of $k$ independent bit strings given the label. The distribution of each is one of the original two input laws as specified by the corresponding digit of a public binary codeword for the label. Distinct labels have distinct codewords. Write $J$ for the retained information about this entire new file, and $p$ for the mean probability of recovering the requested label. With $s$ fixed and a worst-case cap $`T=o(A)`$ on the number of physical queries, we claim

```math
\frac{J\ln2}{N}\ge p\ln s-\frac{2\ln s}{\sqrt s}-4-o(1).
\qquad (2)
```

The limit is uniform in $k$ and $N$. For each label $m$ take the conditional input space with its basis of possible payloads. Between two labels $m,n$ use the tensor product of identity on equal digits and the appropriate cross witness or its adjoint on differing digits. Divide each block by $s$, including the diagonal, to obtain a matrix $P$ for this one position.

The matrix is positive. The two single-digit spaces can be embedded isometrically into a common space with their cross block $B$ as mutual overlap, for example by the maps $`x\mapsto(x,0)`$ and $`y\mapsto(By,\sqrt{I-B^*B}\,y)`$. Tensor those embeddings. Each block of $P$ has norm at most $`1/s`$, so the full matrix is a contraction by the row and column bounds on block norms. It fixes the vector of square roots of the payload probabilities since each cross witness maps one conditional vector onto the other. A bit difference mask kills the block or filters just one factor. The same block norm argument bounds the filtered matrix by $`1/A`$.

Use $`D_i=I-P_i`$ on position $i$ and $`D=\sum_i D_i`$. For a given request $i$ purify the reader to an isometry $V$ preserving the formal file basis. The correct-output projection $C$ tests the output register against the label at $i$. Since different output labels are orthogonal and the diagonal blocks of $`P_i`$ are $`I/s`$,

```math
CP_i C=C/s,\qquad
\|P_i^{1/2}C\|\le1/\sqrt s,\qquad
C\preceq D_i+2I/\sqrt s .
```

For the last inequality split a unit vector into its $C$ and $`I-C`$ components of norms $a,b$. The expectation of $`P_i`$ is at most $`(b+a/\sqrt s)^2`$. Adding $`a^2`$ gives at most $`1+2/\sqrt s`$. The commutator of $`D_i`$ with one query has norm at most $`2/A`$, by using bit phases on the target. The same holds for $D$ because each query block has just one address. Thus the initial correct effect $`H_i=V^*CV`$ satisfies

```math
H_i\preceq D_i+(2/\sqrt s+2T/A)I .
```

For $`0\le t\le\ln s`$ write $`Y_t=e^{tD/2}Ye^{-tD/2}`$. On the output projection only the requested position matters, so $`C_t=e^{-tP_i/2}C e^{tP_i/2}`$. For $`0\le u\le1`$ we have $`|e^{\pm tu/2}-1|\le u(e^{t/2}-1)`$. Use functional calculus and the bound on $`\|P_i^{1/2}C\|`$, expanding on the right first while the left exponential is contractive. This gives

```math
\|C_t-C\|\le2(e^{t/2}-1)/\sqrt s .
```

For either sign of $t$ a transformed query differs from the original in norm by at most $`2(e^{|t|/2}-1)/A`$. To see this differentiate the similarity on each address block, where all but one term of $D$ commute. Each local $`D_i`$ lies between zero and the identity. Thus $`\|V_{\pm t}-V\|=o(1)`$ uniformly by a product telescope at fixed $s$. Since $`H_{i,t}=V_{-t}^*C_t V_t`$, for every unit vector

```math
\mathrm{Re}\langle H_{i,t}\rangle\le
\langle D_i\rangle+(2+2e^{t/2})/\sqrt s+o(1).
```

The two extra constant units in the numerator are harmless slack. Put $`H=\sum_i H_i`$. Follow the [decreasing similarity argument](the-information-price-of-a-weak-late-answer-at-expected-cost.md#a-decreasing-similarity) on

```math
e^{(\ln s-u)D/2}e^{uH/2}(w\otimes\xi),\qquad 0\le u\le\ln s ,
```

where $w$ is the square-root file vector, $`Dw=0`$ and $`\xi`$ is any independent unit memory state. The derivative of the log squared norm is the expectation of the Hermitian part of $`H_{\ln s-u}-D`$ on the normalized vector. Integrate the upper bound and mix over the eigenvectors of the average memory $`\omega`$. The logarithm of the resulting moment $`\mathbb E\,\mathrm{Tr}(\omega e^{(\ln s)H_X})`$ is at most $`N(2\ln s/\sqrt s+4+o(1))`$. Here $`H_X`$ denotes the effect sum at each enlarged file. The [spectral information test](what-quantum-memory-saves-before-a-public-history-is-chosen.md#from-one-spectral-test-to-the-amount-of-memory) with actual mean score $`Np`$ proves (2).

## Balancing the code comparisons

Let $`s=2^d`$ and let the public binary code of length $k$ have each column balanced over its $s$ messages. Work on the grid $`[r]^k`$ with $`N=r^k`$ points. Each point gets an independent uniform message and the $k$ payloads specified for (2). Prepare an original reader memory on each axis line using its direction's payloads. By the [intersecting-lines argument](the-geometric-mean-of-two-late-query-weights-with-advice.md#independent-trials-from-intersecting-lines),

```math
J\le NkI/r .
```

On a uniform requested point, conditional on its message, the separate reader outcomes are independent. They follow the binary channel $W$ given by the original two conditional output laws averaged over uniform requests. This includes the case of asymmetric conditional success. The total variation between the rows of $W$ is $`\beta`$. Its Bhattacharyya coefficient satisfies

```math
Z=\sum_y\sqrt{W(y|0)W(y|1)}\le \zeta=\sqrt{1-\beta^2}.
```

For two messages $`m,n`$ let $`D_{mn}`$ be the subset of digits on which they differ and set $`h_{mn}=|D_{mn}|`$. We construct one unitary comparison that handles **all** messages. Fix a requested point and use labels $z$ for the possible files and their pure memory components, with only positive-probability components included. Use product decompositions of the independent line states conditional on the file. Write $`m(z)`$ for the true message and $`\xi_z`$ for the full starting vector.

For each unordered pair $`\{m,n\}`$, do the following in its own orthogonal summand, zero on all other messages.

1. Consider the run of just the original readers in $`D_{mn}`$, leaving all other registers alone. Keep a coherent record of the binary outcomes. Denote its terminal state by $`\eta_z^{mn}`$. Stack its active query vectors. On each direction scale by the reciprocal pair of multipliers of the [binary Gram construction](the-geometric-mean-of-two-late-query-weights-with-advice.md#cancel-the-within-sign-changes-before-rescaling), using its true digit. Append the once-queried history with a true-message tag and the same multipliers. On two labels with the same message the change in inner product cancels. For the cross pair only the untagged histories interact. The multiplier product on every used direction is one. Hence the Gram difference on the pair is precisely the starting overlap minus the overlap of the two terminal vectors. Running the equal directions with these multipliers would lack that reciprocal identity.

2. Let $`P_m(y)`$ be the product channel probability of outcome string $y$ on the used directions given message $m$, and let $`\Pi_y`$ be its output projection. On label $z$ of message $m$ set

```math
t_z^{mn}=\sum_{y:P_m(y)P_n(y)\gt0}
      (P_n(y)/P_m(y))^{1/4}\,\Pi_y\eta_z^{mn}.
```

Use the reciprocal ratio on message $n$. Zero-probability projections give zero on at least one entire side, since these probabilities average only nonnegative terms. Thus the cross overlap is unchanged. The mean squared norm conditional on either endpoint, averaging also over the point, is $`\sum_y\sqrt{P_m(y)P_n(y)}=Z^{h_{mn}}`$.

Stack all the corrections as $`t_z`$ and all the tagged and untagged queries as $`b_z`$. If $O$ denotes the single oracle call on this direct sum, we have equality of the Gram matrices of

```math
\xi_z\oplus t_z\otimes|m(z)\rangle\oplus O_z b_z
\quad\text{and}\quad
\xi_z\otimes|m(z)\rangle\oplus t_z\oplus b_z .
```

Equal-message entries agree by cancellation. For distinct messages only their common pair contributes a cross term from either stack. The resulting one isometry is fixed for the request. It needs no file-specific advice beyond the original memories.

The mean squared norms obey

```math
\mathbb E\|t_z\|^2\le W_C=\frac1s\sum_{m\ne n}\zeta^{h_{mn}},
\qquad
\mathbb E\|b_z\|^2\le2(s-1)kG .
```

Indeed for a pair and direction the scaled weight including the inverse copy is $`2G`$ conditional on either endpoint. Zero weights use arbitrarily close finite scales as before. Use $K$ external positions and start **both additional summands blank**, as in the [binary conversion](the-geometric-mean-of-two-late-query-weights-with-advice.md#use-neither-auxiliary-input). It makes at most $`K-1`$ actual queries, each the direct sum over all pair and slot addresses. The ideal tag has norm one and the squared distance from the comparison state has mean at most

```math
W_C+2(s-1)kG/K .
```

The probability of correct label recovery is at least one minus twice the square root of this bound, with an arbitrary answer on failure. Nothing in this lower-bound comparison makes the new unitary or the much larger file cheap to construct.

## Passing to the cutoff rate

Choose the columns independently and uniformly among nonzero linear forms on $d$ bits. Every column is balanced. A given pair differs with probability $`s/(2(s-1))`$ per column. Consequently

```math
\mathbb E W_C=(s-1)\left(1-\frac{s}{2(s-1)}(1-\zeta)\right)^k
\le(s-1)2^{-kR_0(\beta)} .
```

Fix $`\delta\gt0`$ and take $`k=\lceil (1+\delta)d/R_0(\beta)\rceil`$. Some code has $`W_C\le2^{-\delta d}`$. Such a linear code is injective since a nontrivial kernel would give every message a distinct rival at distance zero. At $`\zeta=0`$ use $`0^0=1`$.

For fixed $d$ and $`\delta`$, $`kG/A\to0`$ even for vanishing bias, since $`R_0(\beta)\ge\beta^2/(4\ln2)`$. Choose $`K=1+\lfloor A\sqrt{kG/A}\rfloor`$. Then $`(K-1)/A\to0`$ and $`kG/K\to0`$. Combining the blank-start estimate and (2) gives

```math
\frac{I}{rR_0(\beta)}
\ge \frac{
   d(1-2\cdot2^{-\delta d/2}-2/\sqrt s)-4/\ln2-o(1)
 }{(1+\delta)d+1}
```

for large enough fixed $d$ that the limiting numerator is positive. First take the limit inferior on the given sequence, then send $d$ to infinity, and finally $`\delta`$ to zero. This proves (1).

## A limitation of using only the differing directions

Fix the particular residual rule above. For two different messages it prescribes their cross overlap by running just the unequal directions. Even if the terminal correction vectors for different rivals can use **the same space**, the worst case for these prescribed overlaps costs at least $`W_C`$.

Use the [public signed history](the-quantum-adversary-cost-of-a-late-public-choice.md#return-to-numbered-activations). At any input flip the most significant bit of every entry of the first two lists in the first arm. This adds the same half-modulus twice to every affected sum. Both signs and all satisfying triples are preserved. Average the hard law with its flipped version. The most significant bit at one nominated position is now uniform conditional on either sign.

This symmetrization retains the adversary scale. First keep a hidden fair flag for the flip. The direct sum of the witness and its permuted copy works because each bit is either always flipped or unchanged within a summand. Compress back to physical inputs by isometrically mapping a basis word to its two flag copies with amplitudes given by square roots of the conditional flag probabilities. This maps each sign's square-root probability vector to its flagged counterpart. Every physical bit projection intertwines this isometry, so each filtered compression is contractive and the cross matrix element stays one. There is no extra flag oracle.

Retain a qubit for each position, with nonnegative amplitudes given by the square roots of the two output probabilities for the binary symmetric channel of correlation $`\beta`$. Measure in this basis after one phase query to the fair bit. It multiplies the entire local vector by a sign, leaving both the answer and its probability unchanged. Both conditional weights are one. Take growing inputs with $`\beta^2 A\to\infty`$ to meet the geometric premise. This test spends information on the qubits. It is not a counterexample to a larger information lower bound.

Apply the grid construction at a fixed point. Hold all other point payloads fixed in the comparison and use the stated product of qubits. For a given message $m$ the fair bits form a uniform string $u$ on $k$ bits. Let $`\chi_D(u)=(-1)^{\sum_{j\in D}u_j}`$. The cross overlap for messages $`m,n`$ and fair strings $`u,v`$ equals

```math
\zeta^{h_{mn}}\chi_{D_{mn}}(u)\chi_{D_{mn}}(v).
```

Indeed the unused directions have identical qubits on the two sides and all other memory factors coincide. Each of the used directions contributes the channel overlap and its two phases.

Given **any** terminal correction vectors with those cross entries, average away the other nuisance data at this point conditional on the message and fair string. This preserves the cross entries by bilinearity, and can only decrease mean squared norm. Write $`\widehat t_m(D)`$ for the normalized Walsh coefficients of the resulting vector as a function of $u$. For each unordered pair,

```math
2\zeta^{h_{mn}}
=2\,\mathrm{Re}\langle\widehat t_m(D_{mn}),\widehat t_n(D_{mn})\rangle
\le\|\widehat t_m(D_{mn})\|^2+\|\widehat t_n(D_{mn})\|^2.
```

For each fixed endpoint the rival sets are distinct, by injectivity of the binary code. Sum and use Parseval at each endpoint. This gives the claimed minimum $`W_C`$, also after averaging the fixed outside data. The independent pair construction attains it.

For every code the kernel $`\zeta^{h_{mn}}`$ is the product over positions of $`(1+\zeta)/2+(1-\zeta)(-1)^{c_j(m)+c_j(n)}/2`$, where $`c_j(m)`$ is the corresponding digit. Its average over all ordered pairs is at least the constant term $`((1+\zeta)/2)^k`$ since the other terms average to nonnegative multiples of squares. Thus

```math
W_C\ge s\,2^{-kR_0(\beta)}-1 .
```

A rate above cutoff with $`\log_2 s-kR_0(\beta)\to+\infty`$ precludes even a bounded correction in this rule. The conclusion concerns the stated cross entries and the blank-start estimate. One can simply omit the extra phase on this very example. A different way of handling unchanged symbols or of choosing the representative reader may avoid this cost.

## Checks and boundaries

The [coded controls](../experiments/check_coded_late_answers_on_both_signed_inputs.py) use the [pair transformation](../experiments/paired_overlaps_in_a_coded_late_answer.py) and the earlier alphabet of $`343`$ names.

* Both orientations and both flips passed on $`128`$ actual pairs with $`256`$ logical lifts. The nominated ternary position $`25314206`$ had $`32`$ samples per sign and bit. The printed response remains an individual absolute-position probe. An unrestricted scan can still solve these inputs.
* For messages $`000,011,101,110`$ use all eight phase strings per message. The code checks all $`32\times32`$ Gram entries with unit and $`1.7`$ reciprocal scales at biases $`0.8,0.96`$. The cross matrix with zero diagonal blocks and uniform probability scaling has trace norm $`1.08,0.2352`$ respectively with the phase, at rank twelve. Without it the trace norms halve and ranks fall to four. The analytic minimum with the phase is $`3(1-\beta^2)`$.
* All $`1092`$ nonzero-column linear arrays on two message bits with one through six columns passed the exact expectation and constant-term tests at $`\zeta=3/5`$, including arrays with collisions. Three categorical matrices of ranks $`23,23,8`$ passed positivity, constant-vector, correct-projection and similarity checks. At bias $`0.8`$ the cutoff and symmetric-channel information are about $`0.32193`$ and $`0.53100`$ bits. At $`10^{-8}`$ their ratio is numerically one half.
* [Lean 4.19](../lean/CodedLateAnswer.lean) verifies the scalar correct-projection estimate, the two-endpoint price and the nonzero-column comparison with trust zero using `propext`, `Classical.choice` and `Quot.sound`. The operator and coding arguments are mathematical. The computational checks address the finite controls.

The lower bound charges retained information and coherent oracle weight in a restricted access model. It makes no claim about an unrestricted SAT solver or the conditional objective under $`P=\mathrm{BQP}`$.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_coded_late_answers_on_both_signed_inputs.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CodedLateAnswer.lean
```
