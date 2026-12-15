# The quantum adversary cost of a late public choice

One may ask for any one of $r$ Boolean decisions after preprocessing all $r$ inputs. The late reader can make coherent queries anywhere in the original data. For **every nonconstant partial Boolean function** $f$ there is one balanced law on valid inputs such that the [late memory bound](what-quantum-memory-saves-before-a-public-history-is-chosen.md) holds on independent copies up to the actual quantum query scale $`Q(f)`$. At mean success $`p\gt1/2`$ and expected late cost $`o(Q(f))`$, the retained quantum information about the full file is at least

```math
r\big(1-H_2(p)-o(1)\big)\ \text{bits}.
```

There is a separation on the original signed activation matrices. For a promise with an **exact bounded** representing polynomial of degree $`O(\log m)`$, the information bound persists at expected late cost $`o(m^{1/3})`$. Either forced answer has an ordinary positive certificate. The coefficient table is public. Its existence for the degree separation is nonuniform. All the actual query reductions and certificate lifts given the table are uniform.

## What was needed from the XOR literature

Use the negative-weight adversary characterization in [Lee, Mittal, Reichardt, Špalek and Szegedy, Theorem 1.1](https://arxiv.org/pdf/1011.3020#page=2). The normalization below is also in [Ambainis and Belovs, Theorem 3](https://arxiv.org/pdf/2301.09218v2#page=4).

* [Lee and Roland, Lemma 1.2](https://arxiv.org/pdf/1104.4468v3#page=3) give a worst-case quantum XOR lemma. To achieve correlation $`\delta^{k/2}`$ with the parity of $k$ answers requires at least $`k\delta Q_{1/4}(f)/8000`$ queries. The lemma as stated does not specify a common law for all words.
* [Beame, Kornerup and Whitmeyer, Theorem 3.8](https://arxiv.org/pdf/2609.26678v3#page=26) supply a distributional multiplicative adversary for a Boolean function. Their selective and list-decoding problems ask the algorithm for many answers. Here all response tests draw on the **same** state, of which even two independent copies need not be available.
* [Ben-David and Ebtehaj, Theorem 8.11](https://arxiv.org/pdf/2610.06835v3#page=79) give a distributional quantum XOR lemma for any product of one law. Their lower bound for correlation $`(2\epsilon)^{k/2}`$ is proportional to $`k(1-2\epsilon)Q^\mu_{1/2-\epsilon}(f)/\log(1/\epsilon)`$. This directly suggests pricing each odd set by an XOR test. The remaining comparisons concern the one-copy small-bias cost, the coefficient of each order in an exponential sum, and the signed public representation.
* [Ghazi, Section 4](https://www.scottaaronson.com/showcase2/report/badih-ghazi.pdf#page=7) applies the Lee–Roland XOR bound to small-bias parity. The [quantum salting and classical data structure comparison](what-quantum-memory-saves-before-a-public-history-is-chosen.md#what-the-prior-bounds-supply) distinguishes a single question with a consumable encoding from performance on an entire sequence.

We grant these results at the indicated versions. The direct calculation below gives an explicit bound with a binomial coefficient, improving the power of the query fraction in the displayed Lee–Roland comparison. It makes no priority claim.

## A single law for all ordered products

Let $`f:\mathcal D\to\{-1,1\}`$ be defined on a subset of the Boolean cube. Let $`A=\mathrm{Adv}^{\pm}(f)`$. Fix a Hermitian matrix $`\Gamma`$ on the valid inputs of norm one, zero wherever the outputs agree, with

```math
\|\Gamma\circ\Delta_a\|\le 1/A,\qquad
\Delta_a(x,y)=\mathbf1_{x_a\ne y_a}
```

at every address $a$. The calculation works for any positive certified $A$. At optimum $`A=\Theta(Q(f))`$ for bounded-error query complexity. For $`P=\mathrm{diag}(f)`$ we have $`P\Gamma P=-\Gamma`$. Therefore there is a unit eigenvector $v$ at one, and $`Pv`$ has eigenvalue minus one. They are orthogonal, so $`\mu(x)=|v_x|^2`$ balances the answers. Use $`w=v^{\otimes r}`$. Denote local copies of the two matrices by $`\Gamma_i,P_i`$.

Consider a product $U$ of contractions that consists of input-independent operations interspersed with $L$ ordinary query calls. Lift to a formal input register, so each query is controlled by its input value. In the phase basis a call is block diagonal by address, with each block the identity or the sign of one bit of one input. For any subset $O$ of indices put $`k=|O|`$ and $`P_O=\prod_{i\in O}P_i`$. Then for unit workspace vectors $`\alpha,\beta`$,

```math
\left|\langle P_Ow\otimes\alpha,\,U(w\otimes\beta)\rangle\right|
\le \binom Lk A^{-k}. \qquad (1)
```

The left side is the modulus of the product-law mean of the workspace matrix element times the $k$ requested signs. In particular the input in any other coordinate may be queried at every stage.

**Proof.** Write $`\partial_i Z=\Gamma_i Z-Z\Gamma_i`$, acting as the identity extension of $`\Gamma_i`$ on workspace. In the matrix element of (1), replacing any whole product by its commutator for $`i\in O`$ multiplies the value by $`-2`$, using the two eigenvalues on the bra and ket. This holds for each successive commutator.

Every $`\partial_i`$ obeys the product rule and annihilates input-independent operations. For a query $R$ the block at coordinate $i$ and bit $a$ has commutator norm at most $`2/A`$. Indeed for its diagonal phase matrix $Z$ the commutator is $`2(\Gamma\circ\Delta_a)Z`$. All other coordinates give zero at this address. Consequently

```math
\partial_{i'}\partial_i R=0\quad(i'\ne i),\qquad
\left\|\sum_{i\in O}\epsilon_i\partial_i R\right\|\le 2/A
\quad (\epsilon_i\in\{-1,1\}).
```

These claims use the direct sum over addresses within a call. A single query whose value itself depends on multiple blocks need not have this property.

Apply all $k$ commutators once. A nonzero term must hit $k$ distinct query slots. Fix such a set of slots. In each selected slot replace its own $R$ by the signed sum above, using the **same** signs in all selected slots. Multiply the resulting ordered product by $`\prod_{i\in O}\epsilon_i`$ and average over independent fair signs. If a label is missing, flipping that sign cancels the term. With every label present, a map from $k$ slots to $k$ labels is a bijection and the coefficient is one. Thus the average is exactly the sum over all bijections prescribed by the product rule at these slots. Its norm is at most $`(2/A)^k`$. No factor $`k!`$ is needed. No operators were reordered.

Sum over $`\binom Lk`$ slot sets and divide by $`2^k`$. This proves (1), including zero for $`L\lt k`$. Inserting fixed isometries, projections or extra clean work registers makes no difference. One can use a shared space by zero extension. A density matrix in place of the two equal workspace vectors follows by convexity.

### A direct XOR consequence

For a $T$-query algorithm with a signed output, write its response observable by running it, applying the signed output operator, and undoing it. Purify all measurements, pad stopped branches by an invariant query target, and include ancilla embeddings. This is a contraction product with $`L\le2T`$. In particular on the same independent law for every $k$ the absolute XOR correlation obeys

```math
\left|\mathbb E\,(-1)^{\text{guess}}\prod_{i=1}^k f(X_i)\right|
\le \min\left(1,\binom{2T}k A^{-k}\right)
\le \left(\frac{2eT}{kA}\right)^k,\qquad k\ge1 .
```

It is enough that the guess is coded by one bit. Thus correlation at least $`\gamma^k`$ on this law or uniformly over inputs costs at least $`k\gamma A/(2e)`$. In the indicated Lee–Roland statement the corresponding power of $`\gamma`$ is two. This comparison is for arbitrary partial Boolean functions with a particular common law. It does not strengthen the arbitrary-law quantifier of Ben-David and Ebtehaj.

## One late question

Let $X$ be the input tuple, $`\omega_X`$ the retained state on $M$, and $`\omega=\mathbb E\omega_X`$. All input-dependent memory and accessible prior systems are included. The index is fresh and uniform. For request $i$ let $`A_i(X)`$ be the signed response observable using at most $T$ calls. Put

```math
H=\sum_{i=1}^r f(X_i)A_i(X),\qquad
g=\frac1r\mathbb E\,\mathrm{Tr}(\omega_X H).
```

For a word of length $j$ in this sum let $O$ be the indices of odd multiplicity. In its mean trace against $`\omega`$, (1) applies with **all** input signs reduced to this set and at most $`2Tj`$ calls. In fact each response is a compression of the contraction product just described. The product of the compressions keeps that form without reusing or copying an unknown quantum state in a physical experiment. The reader may measure adaptively, with the cap enforced on every execution. If processing time itself is unbounded, cut that time off too and pass to the limit in the finite-dimensional responses.

For any $`b\gt0`$, use

```math
\binom{2Tj}k A^{-k}
\le (1+b/A)^{2Tj} b^{-k}.
```

In the exponential series, sum these bounds by counting orders of each multiplicity vector. With $`\lambda\ge0`$ and $`z=\lambda(1+b/A)^{2T}`$ this gives

```math
\mathbb E\,\mathrm{Tr}(\omega e^{\lambda H})
\le \left(\cosh z + b^{-1}\sinh z\right)^r.
```

Even multiplicities give the first term and odd ones the second. The [single spectral test](what-quantum-memory-saves-before-a-public-history-is-chosen.md#from-one-spectral-test-to-the-amount-of-memory) applied separately at each file gives

```math
\frac{I(X:M)}r \ge
\frac{\lambda g-\ln(\cosh z + b^{-1}\sinh z)}{\ln 2}.
\qquad (2)
```

It is information about the **entire input**. An answer masked by a separately readable fair pad is still a counterexample to charging information about the answer alone. For $S$ retained qubits the information is at most $S$, or at most $`2S`$ for $S$ qubits sent to a receiver with independent pre-shared entanglement. No other messages after the choice are allowed.

For fixed $`p\gt1/2`$, take $`T=o(A)`$, choose $`b\to\infty`$ with $`bT/A\to0`$, and optimize at $`\lambda=\frac12\ln(p/(1-p))`$ when $`g\ge2p-1`$. At perfect success take a limit in fixed tilts. The same rate holds with expected cost $`\bar T=o(A)`$. One can choose caps with $`T/A\to0`$ and timeout probability tending to zero by Markov's inequality. If $A$ stays bounded, use cap zero. The [uniform encoding](what-quantum-memory-saves-before-a-public-history-is-chosen.md#a-matching-uniform-upper-bound) attains the rate for fixed accuracy with growing $r$, allowing unrestricted preprocessing.

**Weak advantage.** Let $`p=(1+\beta)/2`$ with $`\beta\downarrow0`$. For a cap $`T=o(\beta A)`$ take $`\lambda=\beta`$ and choose $`b^{-1}=o(\beta)`$, $`bT/A=o(1)`$ simultaneously. For example use $`b=\sqrt{A/(\beta T)}`$ when $T$ is positive and $`b=\beta^{-2}`$ otherwise. Then $`z=(1+o(1))\beta`$, the logarithm in (2) is $`\beta^2/2+o(\beta^2)`$, and for $`g\ge\beta-o(\beta)`$

```math
\frac{I(X:M)}r\ge (1-o(1))\frac{\beta^2}{2\ln 2}.
```

For an expected late budget the same argument by truncation needs $`\bar T=o(\beta^2 A)`$. Use $`T=\lfloor\sqrt{A\bar T}\rfloor`$. The chance of exceeding this cap is at most $`\bar T/(T+1)=o(\beta)`$. This proof does not give the assertion for expected $`o(\beta A)`$. With zero memory, a reader may spend $`O(A)`$ queries on a fraction $`O(\beta)`$ of requests and randomly guess otherwise. For the weak-advantage statement the displayed leading term is that of the entropy lower bound. A matching bit budget via the earlier explicit covering additionally needs block lengths large relative to the target bias.

## A public example where degree misses the cost

We use [Ambainis and Belovs, CCC 2023](https://doi.org/10.4230/LIPIcs.CCC.2023.24), with statement numbers from [version two, Sections 3 and 4](https://arxiv.org/pdf/2301.09218v2#page=4). Take a growing power of two $m$ and $`q=m^{12}=2^d`$. Each arm has three length-$m$ lists of residues in $`\mathbb Z_q`$. Fix an offset table $`R_{abc}`$ on all triples of indices. A triple is satisfied if

```math
x_a+y_b+z_c=R_{abc}\pmod q .
```

Grant Theorem 8 on the shift promise. A negative file satisfies none. A positive file satisfies precisely a cyclically shifted matching of $m$ triples. The quantum query complexity is $`\Omega(m^{1/3})`$ for every offset table. A bit query on a symbol can be simulated by reading and unreading that symbol, so the bit-access lower bound follows too.

Let $C$ count satisfied triples in one arm. For the degree comparison take a **good** table, meaning $`C\lt4m`$ everywhere, including outside the promise. Proposition 5 gives existence. Independent uniform offsets fail with probability at most $`\binom{m^3}{4m}q^{-m}`$ by a union bound over sets and assignments. Theorem 6 uses

```math
P(s)=s(s-3)^2/4,\qquad P(C/m).
```

On $`0\le s\le4`$ this cubic lies between zero and one. It equals zero and one at the intended counts. Each triple test has real degree at most $`3d`$ by expanding its binary truth table. Thus there is an exact polynomial of degree at most $`9d`$ bounded on the full data cube. This is not asserted for an arbitrary choice of offsets. For example the all-zero table at $m=4$ and all-zero data give $`P(16)=676`$. A table has $`m^3d`$ public bits. An efficient deterministic method selecting good ones is not needed or supplied.

### Both forced signs

Supply two arms per history with respective labels positive and negative, or negative and positive. Return the index of the positive one. The polynomial on just the first arm, or its complement, still gives the exact answer on this promise.

For the lower bound write an optimal normalized one-arm adversary in bipartite form with cross block $G$ from negative to positive. It has norm one. Between the two opposite types use cross block $`G\otimes G^*`$ and its adjoint in the reverse direction, with both diagonal blocks zero. This has norm one. A bit mask on the first arm filters just the first factor, a bit mask on the other just the second. Therefore the same certified $A$ works. This step avoids presuming that one can generate the opposite arm from the unknown input. The product distribution is independent **over histories**. Within a history the two signs must be opposite.

### Return to numbered activations

Use the [fixed public pair](one-uniform-pair-for-all-clause-activations.md) and the [ternary table lookup](nearly-cubic-read-cost-from-one-indexed-monotone-term.md#an-exact-ternary-lookup). The [compiler](../experiments/addressing_two_signed_arms_of_the_tripartite_shift.py) takes powers of two $`r=2^h`$ and $m$. The first $h$ variables name the history. The next bit selects the arm. Guess three indices. A fixed table lookup returns their target. Three private lookups, each addressed by one index, the same history and the same arm, return the three symbols. Impose equality of their sum to the target in the low $d$ bits. Power-of-two moduli make all these patterns legitimate.

For each private lookup, split the address among three groups of flags. Combine flags for the first group with the candidate digit of a guessed symbol, once for each bit position and each digit value. A clause forbids that combination and the two remaining active flags precisely for the **wrong** digit. Store both possible clauses at their absolute public positions, activating just one. The splits at width $d$ have first-group size of order at most $`1+(N/d^2)^{1/3}`$ on a table of $N$ entries. The remaining sizes are $`O(1+(Nd)^{1/3})`$. Thus the name count, including the fixed lookup and all Boolean gates, is

```math
n=h+O\left(d+((m^3+rm)d)^{1/3}\right).
```

These gates, with old short conditions padded to proper triples, force all flags and arithmetic. Each satisfying triple gives one word with that history and arm. Conversely the exact address values and equality gate certify such a triple from any word. All activated slot indices are in the full alphabet of $`8\binom n3`$ ordered signed triples. The positive and negative trials use the same clause positions, with the appropriate history and branch pins for each question. At an unknown position the ternary right side is the permission bit and the quinary clause offset is fixed. Every individual query on either trial is a constant or a unary bit of one history. A fixed sign or complement preserves the difference mask. The quantum reader can superpose all such addresses, including those in other histories. No extra interface discloses a pointer to an activated row.

The exact polynomial can also be written in the **printed** bits. Select one of each pair of slots to read each digit. Outside the promise these designated bits still define binary words, so the good-table polynomial stays bounded even on damaged copies. In this comparison the public target table is fixed. If a single polynomial is required to handle different requested histories as input, multiplex the $r$ polynomials with their disjoint history indicators at an extra degree cost of $h$. For example take $`r=m^2`$. Then $`h=2\log_2 m`$ and $`n=O(m(\log m)^{1/3})`$. All requests together still have a bounded representation of degree # The quantum adversary cost of a late public choice

One may ask for any one of $r$ Boolean decisions after preprocessing all $r$ inputs. The late reader can make coherent queries anywhere in the original data. For **every nonconstant partial Boolean function** $f$ there is one balanced law on valid inputs such that the [late memory bound](what-quantum-memory-saves-before-a-public-history-is-chosen.md) holds on independent copies up to the actual quantum query scale $`Q(f)`$. At mean success $`p\gt1/2`$ and expected late cost $`o(Q(f))`$, the retained quantum information about the full file is at least

```math
r\big(1-H_2(p)-o(1)\big)\ \text{bits}.
```

There is a separation on the original signed activation matrices. For a promise with an **exact bounded** representing polynomial of degree $`O(\log m)`$, the information bound persists at expected late cost $`o(m^{1/3})`$. Either forced answer has an ordinary positive certificate. The coefficient table is public. Its existence for the degree separation is nonuniform. All the actual query reductions and certificate lifts given the table are uniform.

## What was needed from the XOR literature

Use the negative-weight adversary characterization in [Lee, Mittal, Reichardt, Špalek and Szegedy, Theorem 1.1](https://arxiv.org/pdf/1011.3020#page=2). The normalization below is also in [Ambainis and Belovs, Theorem 3](https://arxiv.org/pdf/2301.09218v2#page=4).

* [Lee and Roland, Lemma 1.2](https://arxiv.org/pdf/1104.4468v3#page=3) give a worst-case quantum XOR lemma. To achieve correlation $`\delta^{k/2}`$ with the parity of $k$ answers requires at least $`k\delta Q_{1/4}(f)/8000`$ queries. The lemma as stated does not specify a common law for all words.
* [Beame, Kornerup and Whitmeyer, Theorem 3.8](https://arxiv.org/pdf/2609.26678v3#page=26) supply a distributional multiplicative adversary for a Boolean function. Their selective and list-decoding problems ask the algorithm for many answers. Here all response tests draw on the **same** state, of which even two independent copies need not be available.
* [Ben-David and Ebtehaj, Theorem 8.11](https://arxiv.org/pdf/2610.06835v3#page=79) give a distributional quantum XOR lemma for any product of one law. Their lower bound for correlation $`(2\epsilon)^{k/2}`$ is proportional to $`k(1-2\epsilon)Q^\mu_{1/2-\epsilon}(f)/\log(1/\epsilon)`$. This directly suggests pricing each odd set by an XOR test. The remaining comparisons concern the one-copy small-bias cost, the coefficient of each order in an exponential sum, and the signed public representation.
* [Ghazi, Section 4](https://www.scottaaronson.com/showcase2/report/badih-ghazi.pdf#page=7) applies the Lee–Roland XOR bound to small-bias parity. The [quantum salting and classical data structure comparison](what-quantum-memory-saves-before-a-public-history-is-chosen.md#what-the-prior-bounds-supply) distinguishes a single question with a consumable encoding from performance on an entire sequence.

We grant these results at the indicated versions. The direct calculation below gives an explicit bound with a binomial coefficient, improving the power of the query fraction in the displayed Lee–Roland comparison. It makes no priority claim.

## A single law for all ordered products

Let $`f:\mathcal D\to\{-1,1\}`$ be defined on a subset of the Boolean cube. Let $`A=\mathrm{Adv}^{\pm}(f)`$. Fix a Hermitian matrix $`\Gamma`$ on the valid inputs of norm one, zero wherever the outputs agree, with

```math
\|\Gamma\circ\Delta_a\|\le 1/A,\qquad
\Delta_a(x,y)=\mathbf1_{x_a\ne y_a}
```

at every address $a$. The calculation works for any positive certified $A$. At optimum $`A=\Theta(Q(f))`$ for bounded-error query complexity. For $`P=\mathrm{diag}(f)`$ we have $`P\Gamma P=-\Gamma`$. Therefore there is a unit eigenvector $v$ at one, and $`Pv`$ has eigenvalue minus one. They are orthogonal, so $`\mu(x)=|v_x|^2`$ balances the answers. Use $`w=v^{\otimes r}`$. Denote local copies of the two matrices by $`\Gamma_i,P_i`$.

Consider a product $U$ of contractions that consists of input-independent operations interspersed with $L$ ordinary query calls. Lift to a formal input register, so each query is controlled by its input value. In the phase basis a call is block diagonal by address, with each block the identity or the sign of one bit of one input. For any subset $O$ of indices put $`k=|O|`$ and $`P_O=\prod_{i\in O}P_i`$. Then for unit workspace vectors $`\alpha,\beta`$,

```math
\left|\langle P_Ow\otimes\alpha,\,U(w\otimes\beta)\rangle\right|
\le \binom Lk A^{-k}. \qquad (1)
```

The left side is the modulus of the product-law mean of the workspace matrix element times the $k$ requested signs. In particular the input in any other coordinate may be queried at every stage.

**Proof.** Write $`\partial_i Z=\Gamma_i Z-Z\Gamma_i`$, acting as the identity extension of $`\Gamma_i`$ on workspace. In the matrix element of (1), replacing any whole product by its commutator for $`i\in O`$ multiplies the value by $`-2`$, using the two eigenvalues on the bra and ket. This holds for each successive commutator.

Every $`\partial_i`$ obeys the product rule and annihilates input-independent operations. For a query $R$ the block at coordinate $i$ and bit $a$ has commutator norm at most $`2/A`$. Indeed for its diagonal phase matrix $Z$ the commutator is $`2(\Gamma\circ\Delta_a)Z`$. All other coordinates give zero at this address. Consequently

```math
\partial_{i'}\partial_i R=0\quad(i'\ne i),\qquad
\left\|\sum_{i\in O}\epsilon_i\partial_i R\right\|\le 2/A
\quad (\epsilon_i\in\{-1,1\}).
```

These claims use the direct sum over addresses within a call. A single query whose value itself depends on multiple blocks need not have this property.

Apply all $k$ commutators once. A nonzero term must hit $k$ distinct query slots. Fix such a set of slots. In each selected slot replace its own $R$ by the signed sum above, using the **same** signs in all selected slots. Multiply the resulting ordered product by $`\prod_{i\in O}\epsilon_i`$ and average over independent fair signs. If a label is missing, flipping that sign cancels the term. With every label present, a map from $k$ slots to $k$ labels is a bijection and the coefficient is one. Thus the average is exactly the sum over all bijections prescribed by the product rule at these slots. Its norm is at most $`(2/A)^k`$. No factor $`k!`$ is needed. No operators were reordered.

Sum over $`\binom Lk`$ slot sets and divide by $`2^k`$. This proves (1), including zero for $`L\lt k`$. Inserting fixed isometries, projections or extra clean work registers makes no difference. One can use a shared space by zero extension. A density matrix in place of the two equal workspace vectors follows by convexity.

### A direct XOR consequence

For a $T$-query algorithm with a signed output, write its response observable by running it, applying the signed output operator, and undoing it. Purify all measurements, pad stopped branches by an invariant query target, and include ancilla embeddings. This is a contraction product with $`L\le2T`$. In particular on the same independent law for every $k$ the absolute XOR correlation obeys

```math
\left|\mathbb E\,(-1)^{\text{guess}}\prod_{i=1}^k f(X_i)\right|
\le \min\left(1,\binom{2T}k A^{-k}\right)
\le \left(\frac{2eT}{kA}\right)^k,\qquad k\ge1 .
```

It is enough that the guess is coded by one bit. Thus correlation at least $`\gamma^k`$ on this law or uniformly over inputs costs at least $`k\gamma A/(2e)`$. In the indicated Lee–Roland statement the corresponding power of $`\gamma`$ is two. This comparison is for arbitrary partial Boolean functions with a particular common law. It does not strengthen the arbitrary-law quantifier of Ben-David and Ebtehaj.

## One late question

Let $X$ be the input tuple, $`\omega_X`$ the retained state on $M$, and $`\omega=\mathbb E\omega_X`$. All input-dependent memory and accessible prior systems are included. The index is fresh and uniform. For request $i$ let $`A_i(X)`$ be the signed response observable using at most $T$ calls. Put

```math
H=\sum_{i=1}^r f(X_i)A_i(X),\qquad
g=\frac1r\mathbb E\,\mathrm{Tr}(\omega_X H).
```

For a word of length $j$ in this sum let $O$ be the indices of odd multiplicity. In its mean trace against $`\omega`$, (1) applies with **all** input signs reduced to this set and at most $`2Tj`$ calls. In fact each response is a compression of the contraction product just described. The product of the compressions keeps that form without reusing or copying an unknown quantum state in a physical experiment. The reader may measure adaptively, with the cap enforced on every execution. If processing time itself is unbounded, cut that time off too and pass to the limit in the finite-dimensional responses.

For any $`b\gt0`$, use

```math
\binom{2Tj}k A^{-k}
\le (1+b/A)^{2Tj} b^{-k}.
```

In the exponential series, sum these bounds by counting orders of each multiplicity vector. With $`\lambda\ge0`$ and $`z=\lambda(1+b/A)^{2T}`$ this gives

```math
\mathbb E\,\mathrm{Tr}(\omega e^{\lambda H})
\le \left(\cosh z + b^{-1}\sinh z\right)^r.
```

Even multiplicities give the first term and odd ones the second. The [single spectral test](what-quantum-memory-saves-before-a-public-history-is-chosen.md#from-one-spectral-test-to-the-amount-of-memory) applied separately at each file gives

```math
\frac{I(X:M)}r \ge
\frac{\lambda g-\ln(\cosh z + b^{-1}\sinh z)}{\ln 2}.
\qquad (2)
```

It is information about the **entire input**. An answer masked by a separately readable fair pad is still a counterexample to charging information about the answer alone. For $S$ retained qubits the information is at most $S$, or at most $`2S`$ for $S$ qubits sent to a receiver with independent pre-shared entanglement. No other messages after the choice are allowed.

For fixed $`p\gt1/2`$, take $`T=o(A)`$, choose $`b\to\infty`$ with $`bT/A\to0`$, and optimize at $`\lambda=\frac12\ln(p/(1-p))`$ when $`g\ge2p-1`$. At perfect success take a limit in fixed tilts. The same rate holds with expected cost $`\bar T=o(A)`$. One can choose caps with $`T/A\to0`$ and timeout probability tending to zero by Markov's inequality. If $A$ stays bounded, use cap zero. The [uniform encoding](what-quantum-memory-saves-before-a-public-history-is-chosen.md#a-matching-uniform-upper-bound) attains the rate for fixed accuracy with growing $r$, allowing unrestricted preprocessing.

**Weak advantage.** Let $`p=(1+\beta)/2`$ with $`\beta\downarrow0`$. For a cap $`T=o(\beta A)`$ take $`\lambda=\beta`$ and choose $`b^{-1}=o(\beta)`$, $`bT/A=o(1)`$ simultaneously. For example use $`b=\sqrt{A/(\beta T)}`$ when $T$ is positive and $`b=\beta^{-2}`$ otherwise. Then $`z=(1+o(1))\beta`$, the logarithm in (2) is $`\beta^2/2+o(\beta^2)`$, and for $`g\ge\beta-o(\beta)`$

```math
\frac{I(X:M)}r\ge (1-o(1))\frac{\beta^2}{2\ln 2}.
```

For an expected late budget the same argument by truncation needs $`\bar T=o(\beta^2 A)`$. Use $`T=\lfloor\sqrt{A\bar T}\rfloor`$. The chance of exceeding this cap is at most $`\bar T/(T+1)=o(\beta)`$. This proof does not give the assertion for expected $`o(\beta A)`$. With zero memory, a reader may spend $`O(A)`$ queries on a fraction $`O(\beta)`$ of requests and randomly guess otherwise. For the weak-advantage statement the displayed leading term is that of the entropy lower bound. A matching bit budget via the earlier explicit covering additionally needs block lengths large relative to the target bias.

## A public example where degree misses the cost

We use [Ambainis and Belovs, CCC 2023](https://doi.org/10.4230/LIPIcs.CCC.2023.24), with statement numbers from [version two, Sections 3 and 4](https://arxiv.org/pdf/2301.09218v2#page=4). Take a growing power of two $m$ and $`q=m^{12}=2^d`$. Each arm has three length-$m$ lists of residues in $`\mathbb Z_q`$. Fix an offset table $`R_{abc}`$ on all triples of indices. A triple is satisfied if

```math
x_a+y_b+z_c=R_{abc}\pmod q .
```

Grant Theorem 8 on the shift promise. A negative file satisfies none. A positive file satisfies precisely a cyclically shifted matching of $m$ triples. The quantum query complexity is $`\Omega(m^{1/3})`$ for every offset table. A bit query on a symbol can be simulated by reading and unreading that symbol, so the bit-access lower bound follows too.

Let $C$ count satisfied triples in one arm. For the degree comparison take a **good** table, meaning $`C\lt4m`$ everywhere, including outside the promise. Proposition 5 gives existence. Independent uniform offsets fail with probability at most $`\binom{m^3}{4m}q^{-m}`$ by a union bound over sets and assignments. Theorem 6 uses

```math
P(s)=s(s-3)^2/4,\qquad P(C/m).
```

On $`0\le s\le4`$ this cubic lies between zero and one. It equals zero and one at the intended counts. Each triple test has real degree at most $`3d`$ by expanding its binary truth table. Thus there is an exact polynomial of degree at most $`9d`$ bounded on the full data cube. This is not asserted for an arbitrary choice of offsets. For example the all-zero table at $m=4$ and all-zero data give $`P(16)=676`$. A table has $`m^3d`$ public bits. An efficient deterministic method selecting good ones is not needed or supplied.

### Both forced signs

Supply two arms per history with respective labels positive and negative, or negative and positive. Return the index of the positive one. The polynomial on just the first arm, or its complement, still gives the exact answer on this promise.

For the lower bound write an optimal normalized one-arm adversary in bipartite form with cross block $G$ from negative to positive. It has norm one. Between the two opposite types use cross block $`G\otimes G^*`$ and its adjoint in the reverse direction, with both diagonal blocks zero. This has norm one. A bit mask on the first arm filters just the first factor, a bit mask on the other just the second. Therefore the same certified $A$ works. This step avoids presuming that one can generate the opposite arm from the unknown input. The product distribution is independent **over histories**. Within a history the two signs must be opposite.

### Return to numbered activations

Use the [fixed public pair](one-uniform-pair-for-all-clause-activations.md) and the [ternary table lookup](nearly-cubic-read-cost-from-one-indexed-monotone-term.md#an-exact-ternary-lookup). The [compiler](../experiments/addressing_two_signed_arms_of_the_tripartite_shift.py) takes powers of two $`r=2^h`$ and $m$. The first $h$ variables name the history. The next bit selects the arm. Guess three indices. A fixed table lookup returns their target. Three private lookups, each addressed by one index, the same history and the same arm, return the three symbols. Impose equality of their sum to the target in the low $d$ bits. Power-of-two moduli make all these patterns legitimate.

For each private lookup, split the address among three groups of flags. Combine flags for the first group with the candidate digit of a guessed symbol, once for each bit position and each digit value. A clause forbids that combination and the two remaining active flags precisely for the **wrong** digit. Store both possible clauses at their absolute public positions, activating just one. The splits at width $d$ have first-group size of order at most $`1+(N/d^2)^{1/3}`$ on a table of $N$ entries. The remaining sizes are $`O(1+(Nd)^{1/3})`$. Thus the name count, including the fixed lookup and all Boolean gates, is

```math
n=h+O\left(d+((m^3+rm)d)^{1/3}\right).
```

These gates, with old short conditions padded to proper triples, force all flags and arithmetic. Each satisfying triple gives one word with that history and arm. Conversely the exact address values and equality gate certify such a triple from any word. All activated slot indices are in the full alphabet of $`8\binom n3`$ ordered signed triples. The positive and negative trials use the same clause positions, with the appropriate history and branch pins for each question. At an unknown position the ternary right side is the permission bit and the quinary clause offset is fixed. Every individual query on either trial is a constant or a unary bit of one history. A fixed sign or complement preserves the difference mask. The quantum reader can superpose all such addresses, including those in other histories. No extra interface discloses a pointer to an activated row.

The exact polynomial can also be written in the **printed** bits. Select one of each pair of slots to read each digit. Outside the promise these designated bits still define binary words, so the good-table polynomial stays bounded even on damaged copies. In this comparison the public target table is fixed. If a single polynomial is required to handle different requested histories as input, multiplex the $r$ polynomials with their disjoint history indicators at an extra degree cost of $h$. For example take $`r=m^2`$. Then $`h=2\log_2 m`$ and $`n=O(m(\log m)^{1/3})`$. All requests together still have a O(\log m)`$.

The prep stage may read everything, determine which triples exist, and compress the answers with the same coding procedure as before. A direct scan with a public chart and evaluation of all triples costs polynomial time. The bound is for one chosen branch, with no requirement to output the lift. It makes no assertion about time after free original-data access.

## Checks

* [Exact tests](../experiments/check_ordered_queries_on_the_tripartite_shift.py) use $`m=2,q=4096`$ with every target zero except $`R_{111}=1`$ in zero-based indexing. A face containing the exception has nonzero alternating target sum. Satisfying all eight equations is impossible, so the table is good. On $343$ names, $1256$ fixed activations and $1152$ variable slots yield $1832$ activated rows. Four requests on the same file have lift counts $`(2,0),(0,2),(0,0),(2,3)`$. The last rival has one more equation than a shift. Its value $`P(3/2)=27/32`$ is not a promised answer. A second file gives $`(2,7)`$ at the fourth request. One digit change toggles the two opposite exclusions. The receiver rejects a missing exclusion on one or both trials.
* In a second test, for $`0\le u,v\lt4`$ take the three lists $`(16u,2+16u),(48-16v,52-16v),(4048,4043)`$. Use the four cases $`u=v`$ and the eight where exactly one bit differs. All $64$ opposite pairs gave the correct sign and $128$ verified words. Assign the rectangular cross entry eight when the two list parameters together differ in one bit, and minus one otherwise. The four Walsh vectors diagonalize the row Gram matrix over the integers with eigenvalues $`392,324,324,0`$. Among $144$ digit tests the maximum filtered squared norm is $81$ on $16$ tests and zero on the others. Thus $`A=\sqrt{392}/9`$ is certified here. The unnormalized opposite-arm matrix has norm $392$, $1024$ negative entries and constant row sum $392$. The top vector gives the uniform law on those $64$ pairs. These are finite checks of the transformation, with no claim about small-instance optimality.
* A four-query product coherently addresses either of two histories by a two-dimensional channel with scaled orthogonal transitions. All six choices of two commutator slots together give exactly $`-36/625`$ after normalization, agreeing with the direct signed matrix element. Two slot sets contribute zero. The test also checks $3413$ assignment maps for one through five slots.
* [Lean 4.19](../lean/LateQuantumWordScale.lean) verifies the uniform sign coefficient for missing labels and bijections at arbitrary finite size. Both results pass with trust zero and standard axioms `propext`, `Classical.choice` and `Quot.sound`. Equation (1) beyond that filter, the entropy transfer and the asymptotic separation are mathematical arguments.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_ordered_queries_on_the_tripartite_shift.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/LateQuantumWordScale.lean
```
