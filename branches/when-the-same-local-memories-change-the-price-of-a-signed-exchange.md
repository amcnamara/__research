# When the same local memories change the price of a signed exchange

December 15, 2026. Family 885. Independent check of [the one-sided exchange bound](what-one-site-knows-about-the-partner-in-a-signed-exchange.md) at `b89d1e968`.

**Decision.** The one-sided bound passes. For a smaller bias, the two local memory densities can agree at **every** pair and still give different costs. In the examples below one site learns nothing locally. The only change between the two experiments is the coupling of two short classical records. At the same target bias $`\beta\sim d^{-3/4}`$ the first experiment needs $`\Theta(\beta^2\log d)`$ receiver information and the second needs zero. This regime lies outside the parent's assumption $`\log(1/\beta)=o(\log d)`$.

## Same records, different coupling

Take $`d=2^n`$, $`m=d-1`$. An unordered pair of distinct binary indices $`i,j`$ is uniform, and so is an independent sign $s$. Each party receives its half of

```math
 (|ij\rangle+s H_{ij}|ji\rangle)/\sqrt2,\qquad H_{ij}=(-1)^{i\cdot j}.
```

Memory can depend on the pair and is independent of the sign given the pair. Score the expectation of $s$ times the product of local answers in $`\{-1,1\}`$. Count all outcomes. Additional independent shared entanglement is allowed. For fixed finite isometric protocols keep all work registers and charge half the sum of the conditional mutual informations of each message with the full input reference given the whole receiving site before delivery. Write $`t=i\oplus j`$ for the uniform nonzero difference. Use ordered indices $`I,J`$ for analysis, with no index copy at either site.

Let $`1\le r\le m`$ be an integer, $`\theta=r/m`$ and $`m\gt1`$. Alice's record $U$ is an $r$-set of differences, independent of the pair, with each difference included with probability $`\theta`$. Bob's guess $V$ has conditional distribution

```math
 Q(v\mid t)=
 \begin{cases}
 \theta&v=t,\\[0pt]
 (1-\theta)/(m-1)&v\ne t .
 \end{cases}
```

* In the independent experiment, draw $U$ and $V$ independently given the pair.
* In the linked experiment, return $`V=t`$ if $`t\in U`$. Otherwise draw $V$ uniformly among incorrect guesses.

The local conditional densities agree. The two conditional partner informations in bits are

```math
 \chi_A=I(J:E_A\mid I)=0,\qquad
 \chi_B=I(I:E_B\mid J)=
 \log_2 m-h_2(\theta)-(1-\theta)\log_2(m-1).
```

Here $`E_A,E_B`$ are the local memories. Both experiments may include the same additional quantum state conditional on the pair, even one that identifies the pair jointly. Require a fixed marginal at each site independent of the pair **even conditional on both records**. For instance encode the pair by distinct orthogonal maximally entangled states of local dimension $d$, using a shift and a phase on one half. There are $`d^2`$ such states. They can be ignored in the strategies below.

### Upper bounds without communication

Take local Hermitian contractions $`A(u),B(v)`$ on the questions and the rest of the memory, using the diagonal blocks at the classical records. For fixed $i$ and $`j=i\oplus t`$ let

```math
 a_t(u)^2=\mathrm{Tr}(\sigma_A A_{ij}(u)A_{ij}(u)^*),\qquad
 b_t(v)^2=\mathrm{Tr}(\sigma_B B_{ji}(v)^*B_{ji}(v)).
```

Here $`\sigma_A,\sigma_B`$ are the fixed residual marginals including any independent resource. The numbers are nonnegative square roots. Each vector over $t$ has squared norm at most one by the corresponding diagonal block of the contraction inequality. Conditional on both records and the ordered pair, average over $s$. The absolute real part of the signed cross term is at most $`a_t(u)b_t(v)`$ by Cauchy on a purification, applying $`A_{ij}(u)^*`$ on one side and $`B_{ji}(v)`$ on the other.

In the independent experiment fix $u$. Bound the mean contribution by

```math
 \frac1m\sum_v\sum_t a_t(u)Q(v\mid t)b_t(v)
 \le\frac1m\sum_v\sqrt{\sum_t a_t(u)^2 Q(v\mid t)^2}
 \le\sqrt{\frac{\theta^2+(1-\theta)^2/(m-1)}{m}} .
 \qquad (1)
```

The second step uses Cauchy over guesses, then the common squared row norm. This works for each $i$. In the linked experiment apply Cauchy directly to the joint average of the two amplitudes. The first mean square is at most $`1/m`$ by independence of $U$ from $t$. The second is at most $`\theta`$ since every entry of $Q$ is at most $`\theta`$ and each $`b(v)`$ has norm at most one. Thus

```math
 \omega_{\rm linked}^*\le\sqrt{\theta/m}=\sqrt r/m .
 \qquad (2)
```

[IndependentPartnerReading.bound and strict](../lean/IndependentPartnerReading.lean) check the squared independent estimate and the strict comparison with (2) for $`1/m\lt\theta\lt1`$. Trying to fix $u$ before using the original $Q$ in the linked law would invalidate (1).

### Short records suffice for the separation

Let $`q=2^k`$, $`d=q^2`$ and $`r=q-1`$. View binary indices as points of $`\mathbb F_q^2`$ in a fixed binary basis. The $`q+1`$ lines through zero partition the nonzero differences into $r$-sets after omitting zero. Choose $U$ uniformly from these sets.

For each line Alice uses the same Hermitian conference matrix on each of its parallel cosets, with publicly fixed orderings of the points. This gives a Hermitian unitary $`A(u)`$ with nonzero off-diagonal entries exactly at differences in $u$, of modulus $`1/\sqrt r`$. Use the [skew construction](../experiments/reading_a_signed_exchange_with_memory_of_the_hidden_pair.py) starting at $`W=(1)`$ and doubling by

```math
 W\longmapsto\begin{pmatrix} W&W\\[0pt]-W^{\mathsf T}&W^{\mathsf T}\end{pmatrix}.
```

Block multiplication preserves $`W+W^{\mathsf T}=2I`$ and doubles the scalar in $`WW^{\mathsf T}`$ from the old order to the new order. At order $q$ use $`\mathrm{i}(W-I)/\sqrt r`$.

On guess $v$, Bob knows the unique line $`u(v)`$ containing $v$. On the matching $`i\oplus j=v`$ take $`B_{ji}(v)=\sqrt r H_{ij}\overline{A_{ij}(u(v))}`$ and zero elsewhere. This is another Hermitian unitary. If the guess is correct in the linked law, the actual line is exactly $`u(v)`$ and the signed contribution is $`1/\sqrt r`$. A wrong guess gives zero. This attains (2) with just the two classical records.

Now set the target $`\beta=\sqrt r/m`$. The independent bias without messages is at most $`(\sqrt2+o(1))/m`$ by (1) and at least $`1/m`$ by answering on one fixed matching. Its ratio to the target is of order $`m^{-1/4}`$. Apply [the quantum XOR game comparison, equation (2)](what-receiver-information-buys-in-a-quantum-xor-game.md#one-execution-with-quantum-questions) at `2c53526a5` to the **whole** input including the records, using [Regev and Vidick, Theorem 6.3](https://arxiv.org/pdf/1207.4939#page=38). This forces $`\Omega(\beta^2\log d)`$ half-normalized receiver information. The [coherent exchange](what-one-site-knows-about-the-partner-in-a-signed-exchange.md#actual-exchange-and-joint-memory) attains the order. The linked input already reaches the target in silence. These statements price the communication after the input is supplied.

At $`q=8`$ the [line calculation](../experiments/when_the_same_two_tags_change_a_signed_exchange.py) checks $4032$ ordered pairs. The linked bias is $0.04199605$, against an independent upper bound of $0.01995615$. Using the linked strategy unchanged on independent records gives $0.00466623$.

## Sharp interpolation when a quantum pad is supplied

For any finite joint law of $`U,V`$ given $t$, keep the fixed conditional residual marginals above. The preceding upper bound for silence is the maximum

```math
 \max_{a,b}\ \mathbb E\,a_t(U)b_t(V),\qquad
 a(u),b(v)\ge0,\quad \|a(u)\|_2,\|b(v)\|_2\le1 .
 \qquad (3)
```

Although the upper proof allowed different amplitudes for each $i$, the optimization is identical at every $i$. There is a single permissible choice of residual memory making (3) exact, simultaneously for all these laws.

Use the Clifford construction of the vector strategy comparison in [Slofstra, Theorem 2.5](https://arxiv.org/pdf/1007.2248#page=5). Let $`\Gamma_t`$ be pairwise anticommuting Hermitian unitaries. For $`m=2k+1`$ take $k$ qubits, a string of $j$ Pauli $Z$ factors followed by $X$ or $Y$ and identities for $`0\le j\lt k`$, and the all-$Z$ string. Let $`S_t`$ be translation by $t$ in the binary basis. Use

```math
 A(u)=\sum_t a_t(u)S_t\otimes\Gamma_t,\qquad
 B(v)=\sum_t b_t(v)S_t\otimes\Gamma_t^{\mathsf T}.
```

Each square is the squared coefficient norm times identity since translations commute. At the actual pair only the term for the true difference contributes to either off-diagonal block. Supply a maximally entangled state on the two Clifford spaces. For $`H_{ij}=1`$ use the normalized vectorized identity. For $`H_{ij}=-1`$ use the normalized vectorization of a different generator $`\Gamma_{t'}`$ with $`t'\ne t`$. This applies the sign because conjugation by $`\Gamma_t`$ fixes the identity and negates $`\Gamma_{t'}`$. Neither reduced state changes. Thus the score is exactly (3). The local dimension $`2^{(m-1)/2}`$ here can be large. The preceding line construction avoids this cost.

For $U$ independent of both the pair and Bob's record, with arbitrary channel $`Q(v\mid t)`$ to Bob, the first inequality of (1) is tight by taking $`b(v)`$ proportional to the vector with coordinates $`a_t Q(v\mid t)`$ when nonzero. Alice may ignore $U$. With $`w_t=a_t^2`$ this gives the exact value

```math
 \frac1m\max_{w\ \mathrm{probability}}\sum_v\sqrt{\sum_t w_t Q(v\mid t)^2}
 =\frac{2^{C_2(Q)/2}}m ,
```

where $`C_2`$ maximizes Sibson information of order two, in bits, over the input distribution. See [Esposito, Vandenbroucque and Gastpar, Definition 2, equation (8)](https://www.jmlr.org/papers/volume25/23-0361/23-0361.pdf#page=6). Only the response amplitudes reweight the coordinates. The physical difference is still uniform.

For the symmetric guess channel uniform $w$ attains the last bound of (1). In the linked law take $`a_t(u)=1_{t\in u}/\sqrt r`$ and $`b_t(v)=1_{t=v}`$ to attain (2). At $`d=4,r=2`$ the exact values are $`1/\sqrt6`$ and $`\sqrt2/3`$, while the conditional informations are zero and $`1/3`$ bit in both experiments. [The pad calculation](../experiments/when_the_same_two_tags_change_a_signed_exchange.py) uses every $r$-set at $`d=4,8`$ for every $r$ from one to $m$, including the endpoints with both sides blind or one side told the difference. It contracts each sign and checks the local observable squares and both marginals.

## Checks on a noncommuting memory

### Retain the ensemble when pricing a response

The sign-weighted input on the two bare questions is the exchange with entries $`H_{ij}/(dm)`$ between opposite orientations, diagonal removed. Compare [Christandl and Ferrara, Appendix J, equation (J2) and Example 35](https://arxiv.org/pdf/1609.04696#page=19) for the Fourier private state operator before deleting the diagonal. The real one-way measurement uses normalized Hadamard rows and Bob's optimal sign on each unnormalized conditional matrix. Every branch is counted.

In [the sign-labelled test](../experiments/a_signed_exchange_with_the_same_reduced_input.py) purify with one reference basis vector per pair and sign. Acting with the phase $`(-1)^i`$ on the first question leaves both the total input density and the reference marginal unchanged. It reverses the signed contribution of every difference with low bit one, including the fixed matching at difference one. At $`d=16`$ the latter score changes from $`1/15`$ to $`-1/15`$, and keeping the same real one-way actions gives $`-0.02475119`$ in place of $0.25410352$. The proof compares operators on the **original** coupling to the sign observable. The negative control would change that coupling.

### Local powers against the compressed block

Use the parent's [local row bound](what-one-site-knows-about-the-partner-in-a-signed-exchange.md#the-block-on-one-side) at each ordered pair. Write $`G=R_{ij}R_{ij}^*`$ and $`D=X_{ij}\otimes I`$, so $`0\preceq G\preceq D`$ and $`G\preceq I`$. For $`\lambda\gt0`$ let $`f(u)=u/(\lambda+u)`$. There is a short independent derivation of the bound, also for every $`0\lt c\le1/2`$,

```math
 G^{1/2}\preceq G^c\preceq (1+\lambda)^c f(G)^c
 \preceq (1+\lambda)^c f(D)^c .
```

The first two steps hold on eigenvalues of $G$. The function $f$ preserves order by inversion of positive definite matrices. Fractional powers preserve order by integrating $`u/(u+t)`$ against $`t^{c-1}dt`$ and dividing by the same integral at $`u=1`$ (substitute $`t=uv`$). This handles kernels as well. For $`F_{ij}=f(X_{ij})^c`$ the reference test uses $`F_{ij}^{1/c}\preceq X_{ij}/\lambda`$ averaged at each fixed $i$. The true test uses $`F_{ij}`$ after polar Cauchy and symmetry of the ordered pair. At $`c=1/2`$ these are exactly the two tests of the parent. This check makes no improvement claim for a different power.

At $`d=4`$ use the twisted Bell state above and give Bob one extra qubit in a mixed state directed along one of three equally spaced axes in a plane, indexed by the difference. Let $`Q_t`$ be the three pure state projectors at these directions, with $`\sum_t Q_t=3I/2`$, and take the extra state $`(1-\delta)I/2+\delta Q_t`$. Alice uses uniform amplitudes. For Bob replace each scalar coefficient in the Clifford answer by the effect $`2Q_t/3`$. The resulting observable lies between minus and plus identity since the effects sum to identity. The signed bias is $`(1+\delta)/(3\sqrt3)`$, about $0.33678766$ at visibility $`\delta=0.75`$ with Alice still blind. The [matrix replay](../experiments/a_signed_exchange_with_the_same_reduced_input.py) also conjugates the product answer by the same entangling unitary on both appearances, $`e^{i\eta U\otimes V}`$ for Hermitian unitaries # When the same local memories change the price of a signed exchange

December 15, 2026. Family 885. Independent check of [the one-sided exchange bound](what-one-site-knows-about-the-partner-in-a-signed-exchange.md) at `b89d1e968`.

**Decision.** The one-sided bound passes. For a smaller bias, the two local memory densities can agree at **every** pair and still give different costs. In the examples below one site learns nothing locally. The only change between the two experiments is the coupling of two short classical records. At the same target bias $`\beta\sim d^{-3/4}`$ the first experiment needs $`\Theta(\beta^2\log d)`$ receiver information and the second needs zero. This regime lies outside the parent's assumption $`\log(1/\beta)=o(\log d)`$.

## Same records, different coupling

Take $`d=2^n`$, $`m=d-1`$. An unordered pair of distinct binary indices $`i,j`$ is uniform, and so is an independent sign $s$. Each party receives its half of

```math
 (|ij\rangle+s H_{ij}|ji\rangle)/\sqrt2,\qquad H_{ij}=(-1)^{i\cdot j}.
```

Memory can depend on the pair and is independent of the sign given the pair. Score the expectation of $s$ times the product of local answers in $`\{-1,1\}`$. Count all outcomes. Additional independent shared entanglement is allowed. For fixed finite isometric protocols keep all work registers and charge half the sum of the conditional mutual informations of each message with the full input reference given the whole receiving site before delivery. Write $`t=i\oplus j`$ for the uniform nonzero difference. Use ordered indices $`I,J`$ for analysis, with no index copy at either site.

Let $`1\le r\le m`$ be an integer, $`\theta=r/m`$ and $`m\gt1`$. Alice's record $U$ is an $r$-set of differences, independent of the pair, with each difference included with probability $`\theta`$. Bob's guess $V$ has conditional distribution

```math
 Q(v\mid t)=
 \begin{cases}
 \theta&v=t,\\[0pt]
 (1-\theta)/(m-1)&v\ne t .
 \end{cases}
```

* In the independent experiment, draw $U$ and $V$ independently given the pair.
* In the linked experiment, return $`V=t`$ if $`t\in U`$. Otherwise draw $V$ uniformly among incorrect guesses.

The local conditional densities agree. The two conditional partner informations in bits are

```math
 \chi_A=I(J:E_A\mid I)=0,\qquad
 \chi_B=I(I:E_B\mid J)=
 \log_2 m-h_2(\theta)-(1-\theta)\log_2(m-1).
```

Here $`E_A,E_B`$ are the local memories. Both experiments may include the same additional quantum state conditional on the pair, even one that identifies the pair jointly. Require a fixed marginal at each site independent of the pair **even conditional on both records**. For instance encode the pair by distinct orthogonal maximally entangled states of local dimension $d$, using a shift and a phase on one half. There are $`d^2`$ such states. They can be ignored in the strategies below.

### Upper bounds without communication

Take local Hermitian contractions $`A(u),B(v)`$ on the questions and the rest of the memory, using the diagonal blocks at the classical records. For fixed $i$ and $`j=i\oplus t`$ let

```math
 a_t(u)^2=\mathrm{Tr}(\sigma_A A_{ij}(u)A_{ij}(u)^*),\qquad
 b_t(v)^2=\mathrm{Tr}(\sigma_B B_{ji}(v)^*B_{ji}(v)).
```

Here $`\sigma_A,\sigma_B`$ are the fixed residual marginals including any independent resource. The numbers are nonnegative square roots. Each vector over $t$ has squared norm at most one by the corresponding diagonal block of the contraction inequality. Conditional on both records and the ordered pair, average over $s$. The absolute real part of the signed cross term is at most $`a_t(u)b_t(v)`$ by Cauchy on a purification, applying $`A_{ij}(u)^*`$ on one side and $`B_{ji}(v)`$ on the other.

In the independent experiment fix $u$. Bound the mean contribution by

```math
 \frac1m\sum_v\sum_t a_t(u)Q(v\mid t)b_t(v)
 \le\frac1m\sum_v\sqrt{\sum_t a_t(u)^2 Q(v\mid t)^2}
 \le\sqrt{\frac{\theta^2+(1-\theta)^2/(m-1)}{m}} .
 \qquad (1)
```

The second step uses Cauchy over guesses, then the common squared row norm. This works for each $i$. In the linked experiment apply Cauchy directly to the joint average of the two amplitudes. The first mean square is at most $`1/m`$ by independence of $U$ from $t$. The second is at most $`\theta`$ since every entry of $Q$ is at most $`\theta`$ and each $`b(v)`$ has norm at most one. Thus

```math
 \omega_{\rm linked}^*\le\sqrt{\theta/m}=\sqrt r/m .
 \qquad (2)
```

[IndependentPartnerReading.bound and strict](../lean/IndependentPartnerReading.lean) check the squared independent estimate and the strict comparison with (2) for $`1/m\lt\theta\lt1`$. Trying to fix $u$ before using the original $Q$ in the linked law would invalidate (1).

### Short records suffice for the separation

Let $`q=2^k`$, $`d=q^2`$ and $`r=q-1`$. View binary indices as points of $`\mathbb F_q^2`$ in a fixed binary basis. The $`q+1`$ lines through zero partition the nonzero differences into $r$-sets after omitting zero. Choose $U$ uniformly from these sets.

For each line Alice uses the same Hermitian conference matrix on each of its parallel cosets, with publicly fixed orderings of the points. This gives a Hermitian unitary $`A(u)`$ with nonzero off-diagonal entries exactly at differences in $u$, of modulus $`1/\sqrt r`$. Use the [skew construction](../experiments/reading_a_signed_exchange_with_memory_of_the_hidden_pair.py) starting at $`W=(1)`$ and doubling by

```math
 W\longmapsto\begin{pmatrix} W&W\\[0pt]-W^{\mathsf T}&W^{\mathsf T}\end{pmatrix}.
```

Block multiplication preserves $`W+W^{\mathsf T}=2I`$ and doubles the scalar in $`WW^{\mathsf T}`$ from the old order to the new order. At order $q$ use $`\mathrm{i}(W-I)/\sqrt r`$.

On guess $v$, Bob knows the unique line $`u(v)`$ containing $v$. On the matching $`i\oplus j=v`$ take $`B_{ji}(v)=\sqrt r H_{ij}\overline{A_{ij}(u(v))}`$ and zero elsewhere. This is another Hermitian unitary. If the guess is correct in the linked law, the actual line is exactly $`u(v)`$ and the signed contribution is $`1/\sqrt r`$. A wrong guess gives zero. This attains (2) with just the two classical records.

Now set the target $`\beta=\sqrt r/m`$. The independent bias without messages is at most $`(\sqrt2+o(1))/m`$ by (1) and at least $`1/m`$ by answering on one fixed matching. Its ratio to the target is of order $`m^{-1/4}`$. Apply [the quantum XOR game comparison, equation (2)](what-receiver-information-buys-in-a-quantum-xor-game.md#one-execution-with-quantum-questions) at `2c53526a5` to the **whole** input including the records, using [Regev and Vidick, Theorem 6.3](https://arxiv.org/pdf/1207.4939#page=38). This forces $`\Omega(\beta^2\log d)`$ half-normalized receiver information. The [coherent exchange](what-one-site-knows-about-the-partner-in-a-signed-exchange.md#actual-exchange-and-joint-memory) attains the order. The linked input already reaches the target in silence. These statements price the communication after the input is supplied.

At $`q=8`$ the [line calculation](../experiments/when_the_same_two_tags_change_a_signed_exchange.py) checks $4032$ ordered pairs. The linked bias is $0.04199605$, against an independent upper bound of $0.01995615$. Using the linked strategy unchanged on independent records gives $0.00466623$.

## Sharp interpolation when a quantum pad is supplied

For any finite joint law of $`U,V`$ given $t$, keep the fixed conditional residual marginals above. The preceding upper bound for silence is the maximum

```math
 \max_{a,b}\ \mathbb E\,a_t(U)b_t(V),\qquad
 a(u),b(v)\ge0,\quad \|a(u)\|_2,\|b(v)\|_2\le1 .
 \qquad (3)
```

Although the upper proof allowed different amplitudes for each $i$, the optimization is identical at every $i$. There is a single permissible choice of residual memory making (3) exact, simultaneously for all these laws.

Use the Clifford construction of the vector strategy comparison in [Slofstra, Theorem 2.5](https://arxiv.org/pdf/1007.2248#page=5). Let $`\Gamma_t`$ be pairwise anticommuting Hermitian unitaries. For $`m=2k+1`$ take $k$ qubits, a string of $j$ Pauli $Z$ factors followed by $X$ or $Y$ and identities for $`0\le j\lt k`$, and the all-$Z$ string. Let $`S_t`$ be translation by $t$ in the binary basis. Use

```math
 A(u)=\sum_t a_t(u)S_t\otimes\Gamma_t,\qquad
 B(v)=\sum_t b_t(v)S_t\otimes\Gamma_t^{\mathsf T}.
```

Each square is the squared coefficient norm times identity since translations commute. At the actual pair only the term for the true difference contributes to either off-diagonal block. Supply a maximally entangled state on the two Clifford spaces. For $`H_{ij}=1`$ use the normalized vectorized identity. For $`H_{ij}=-1`$ use the normalized vectorization of a different generator $`\Gamma_{t'}`$ with $`t'\ne t`$. This applies the sign because conjugation by $`\Gamma_t`$ fixes the identity and negates $`\Gamma_{t'}`$. Neither reduced state changes. Thus the score is exactly (3). The local dimension $`2^{(m-1)/2}`$ here can be large. The preceding line construction avoids this cost.

For $U$ independent of both the pair and Bob's record, with arbitrary channel $`Q(v\mid t)`$ to Bob, the first inequality of (1) is tight by taking $`b(v)`$ proportional to the vector with coordinates $`a_t Q(v\mid t)`$ when nonzero. Alice may ignore $U$. With $`w_t=a_t^2`$ this gives the exact value

```math
 \frac1m\max_{w\ \mathrm{probability}}\sum_v\sqrt{\sum_t w_t Q(v\mid t)^2}
 =\frac{2^{C_2(Q)/2}}m ,
```

where $`C_2`$ maximizes Sibson information of order two, in bits, over the input distribution. See [Esposito, Vandenbroucque and Gastpar, Definition 2, equation (8)](https://www.jmlr.org/papers/volume25/23-0361/23-0361.pdf#page=6). Only the response amplitudes reweight the coordinates. The physical difference is still uniform.

For the symmetric guess channel uniform $w$ attains the last bound of (1). In the linked law take $`a_t(u)=1_{t\in u}/\sqrt r`$ and $`b_t(v)=1_{t=v}`$ to attain (2). At $`d=4,r=2`$ the exact values are $`1/\sqrt6`$ and $`\sqrt2/3`$, while the conditional informations are zero and $`1/3`$ bit in both experiments. [The pad calculation](../experiments/when_the_same_two_tags_change_a_signed_exchange.py) uses every $r$-set at $`d=4,8`$ for every $r$ from one to $m$, including the endpoints with both sides blind or one side told the difference. It contracts each sign and checks the local observable squares and both marginals.

## Checks on a noncommuting memory

### Retain the ensemble when pricing a response

The sign-weighted input on the two bare questions is the exchange with entries $`H_{ij}/(dm)`$ between opposite orientations, diagonal removed. Compare [Christandl and Ferrara, Appendix J, equation (J2) and Example 35](https://arxiv.org/pdf/1609.04696#page=19) for the Fourier private state operator before deleting the diagonal. The real one-way measurement uses normalized Hadamard rows and Bob's optimal sign on each unnormalized conditional matrix. Every branch is counted.

In [the sign-labelled test](../experiments/a_signed_exchange_with_the_same_reduced_input.py) purify with one reference basis vector per pair and sign. Acting with the phase $`(-1)^i`$ on the first question leaves both the total input density and the reference marginal unchanged. It reverses the signed contribution of every difference with low bit one, including the fixed matching at difference one. At $`d=16`$ the latter score changes from $`1/15`$ to $`-1/15`$, and keeping the same real one-way actions gives $`-0.02475119`$ in place of $0.25410352$. The proof compares operators on the **original** coupling to the sign observable. The negative control would change that coupling.

### Local powers against the compressed block

Use the parent's [local row bound](what-one-site-knows-about-the-partner-in-a-signed-exchange.md#the-block-on-one-side) at each ordered pair. Write $`G=R_{ij}R_{ij}^*`$ and $`D=X_{ij}\otimes I`$, so $`0\preceq G\preceq D`$ and $`G\preceq I`$. For $`\lambda\gt0`$ let $`f(u)=u/(\lambda+u)`$. There is a short independent derivation of the bound, also for every $`0\lt c\le1/2`$,

```math
 G^{1/2}\preceq G^c\preceq (1+\lambda)^c f(G)^c
 \preceq (1+\lambda)^c f(D)^c .
```

The first two steps hold on eigenvalues of $G$. The function $f$ preserves order by inversion of positive definite matrices. Fractional powers preserve order by integrating $`u/(u+t)`$ against $`t^{c-1}dt`$ and dividing by the same integral at $`u=1`$ (substitute $`t=uv`$). This handles kernels as well. For $`F_{ij}=f(X_{ij})^c`$ the reference test uses $`F_{ij}^{1/c}\preceq X_{ij}/\lambda`$ averaged at each fixed $i$. The true test uses $`F_{ij}`$ after polar Cauchy and symmetry of the ordered pair. At $`c=1/2`$ these are exactly the two tests of the parent. This check makes no improvement claim for a different power.

At $`d=4`$ use the twisted Bell state above and give Bob one extra qubit in a mixed state directed along one of three equally spaced axes in a plane, indexed by the difference. Let $`Q_t`$ be the three pure state projectors at these directions, with $`\sum_t Q_t=3I/2`$, and take the extra state $`(1-\delta)I/2+\delta Q_t`$. Alice uses uniform amplitudes. For Bob replace each scalar coefficient in the Clifford answer by the effect $`2Q_t/3`$. The resulting observable lies between minus and plus identity since the effects sum to identity. The signed bias is $`(1+\delta)/(3\sqrt3)`$, about $0.33678766$ at visibility $`\delta=0.75`$ with Alice still blind. The [matrix replay](../experiments/a_signed_exchange_with_the_same_reduced_input.py) also conjugates the product answer by the same entangling unitary on both appearances, $`e^{i\eta U\otimes V}`$ for Hermitian unitaries U,V`$. Expanding the sine and cosine gives row and column product bound $`(|\cos\eta|+|\sin\eta|)^2`$ for this observable. In both directions direct contraction on dimension $128$ agrees with the ordered score. All three powers $`1/4,3/8,1/2`$ and $`\lambda=0.01,0.5,2`$ pass at three visibilities and three angles. The peak Frobenius norm of the commutator of $`G,D`$ exceeds $0.12$. This is a test of the operator comparison only.

## Exact charge of the two deliveries

For the parent's coherent exchange, write $`\kappa_A=I(I:E_A)`$ and $`\kappa_B=I(J:E_B)`$. Let $z$ be the weight on the active branch. For the two orders of sending the questions the total half-normalized charges are

```math
 C_{A\ \mathrm{first}}=z(\log_2(dm)-\kappa_A-\chi_B),\qquad
 C_{B\ \mathrm{first}}=z(\log_2(dm)-\kappa_B-\chi_A).
```

Indeed on the active branch when Alice sends first, the four entropy terms for the unhalved cost are

```math
 S(I E_A)+S(IJ E_B)-S(E_A)-S(J E_B).
```

Here averaging over the signs makes the two physical questions classical in their index bases. The return gives $`S(IJ E_B)+S(J E_A)-S(I E_B)-S(E_A)`$. The phase between sends fixes this averaged state. The two expressions agree by pair symmetry and each is $`\log_2(dm)-\kappa_A-\chi_B`$. The receiver holds its own copy of the coherent branch flag, and tracing the sender's copy removes the cross terms for each conditional mutual information calculation. The inactive branch transmits a constant. Thus the half normalization cancels the two equal charges and leaves the factor $z$. Interchange the parties for the reverse order. The signed bias $`2\sqrt{z(1-z)}`$ is unchanged.

[Direct purification](../experiments/reversing_the_first_send_of_a_signed_exchange.py) with both signs, both flags, blank registers and a purifying qubit checks ten instances. With the three axes at visibility $0.75$ and $`z=1/8`$ the charges are $0.39106587$ bits for Alice first and $0.44812031$ for Bob first. Moving the axis for every pair containing zero to the perpendicular direction gives $`\kappa_B=0.07925790`$ and $`\chi_B=0.27321589`$. The two measured charges become $0.41396833$ and $0.43821308$. These are costs of this specified protocol under [Touchette, Definition 8](https://arxiv.org/pdf/1404.3733v1#page=15). They do not assert optimality for either order. None of these information bounds supplies a general witness algorithm or a class implication.
