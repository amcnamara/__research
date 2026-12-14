# A biased projection for the half-rate cubic test

Consider the [individual flag model](testing-high-retained-input-entropy-on-biased-cubic-flags.md) at `f45af52b3`. The half-rate conclusion survives the two changes of law. Optimizing one subspace and using a biased law on its dual gives a smaller excess above half. In bits the bound is

```math
 H_P(X)\le b/2+O_\varepsilon\big(\ell^2(1+K)\big).
```

Here $P$ is any law on $`m\ge1`$ binary flags and $Q$ any product of individual bit laws with $`K=D_{\rm KL}(P\Vert Q)\lt\infty`$. Take $`\ell=\lceil\log_2(m+1)\rceil`$. In one fixed binary basis of $`F=\mathbb F_{2^b}`$ use arbitrary affine outputs and the indicated mean error promise

```math
 X=c+\sum_i D_i a_i,\qquad Z=d+\sum_i D_i z_i,\qquad
 \mathbb E_P\mathrm{wt}(Z+X^3)\le(1/2-\varepsilon)b,
 \qquad 0\lt\varepsilon\lt 1/2 .
```

For a hidden retention test of probability $p$ applied to $Q$, even with extra data, the retained law has $`P(u)/Q(u)\le 1/p`$ on its support, hence $`K\le\log_2(1/p)`$. With polynomially many flags and inverse polynomial retention the excess is $`O_\varepsilon(\log^3 b)`$. A rate at least $`1/2+\eta`$ for fixed $`\eta\gt0`$ needs $`p\le2^{-\Omega_{\varepsilon,\eta}(b/\log^2 b)}`$. Alternatively, minimizing $K$ over products gives the total correlation by expanding the logarithm at the product of the marginals. The result does not require a fitted reference or any particular retention rule.

## Where the reference law matters

Complement each flag as needed, translating *both* offsets so $`p_i=Q(D_i=1)\le1/2`$. Repetitions, zero columns and deterministic flags are allowed. For any binary subspace $V$ put $`M(V)=\sum_{i:a_i\notin V}p_i`$. Encode the contribution in $V$ in $`\dim V`$ bits, then the count $N$ and sorted indices of active exceptions in $`\ell(1+N)`$ bits. This prefix description determines $X$. Jensen applied under $P$ to $`2^N Q/P`$ gives

```math
 \mathbb E_P N\le K+\log_2\mathbb E_Q 2^N
 = K+\sum_{a_i\notin V}\log_2(1+p_i)\le K+2M(V).
```

The resulting bound $`H_P(X)\le\dim V+\ell(1+K+2M(V))`$ also works for projections, using their columns. Selection could put nearly all its weight on expensive exceptions. Counting their expected number under $Q$ alone would miss this.

Write $`E=Z+X^3`$, $`\rho=\varepsilon`$, $`G=\{\mathrm{wt}(E)\le(1-\rho)b/2\}`$ and $`u=-\log_2 Q(G)`$. Markov gives $`P(G)\ge\varepsilon/(1-\varepsilon)`$ and the binary divergence gives $`P(G)u\le K+1`$. With a hard promise $P(G)=1$ one can instead take $`u\le K`$ and the corresponding $`\rho`$. Sample $`2j`$ coordinate indices with replacement for $`j=\lceil u\rceil+1`$. The expected parity sign on a fixed error is $`(1-2\mathrm{wt}(E)/b)^{2j}`$. Its mean under $Q$ is at least $`2^{-u}\rho^{2j}`$. A zero parity requires a pairing of the sampled indices, with probability at most $`(2j/b)^j\le4^{-j}\rho^{2j}`$ when $`8j\le\rho^2 b`$. If this size condition fails, $`b=O_\varepsilon(1+K)`$ and the claim follows from $`H_P(X)\le b`$. Otherwise the zero parity accounts for at most half the lower bound, so for a nonzero character

```math
 \beta=\left|\mathbb E_Q(-1)^{\mathrm{Tr}(\gamma E)}\right|
 \ge 2^{-u-1}\rho^{2j},
 \qquad s=\log_2(2/\beta^2)\le3+2u+4j\log_2(1/\rho).
```

Let $`B(y,v)=\mathrm{Tr}(\gamma(y^2v+yv^2))`$. The trace pairing identifies every binary character. A radical vector satisfies $`\gamma y^2+(\gamma y)^{2^{b-1}}=0`$ by Frobenius invariance. Squaring gives $`y=0`$ or $`\gamma y^3=1`$, so the radical has dimension at most two.

Use independent binary vectors $A,A',J$ all from the product with one-bit probabilities $`(1-\sqrt{1-2p_i})/2`$. Each of $`A+J`$ and $`A+A'`$ has law $Q$ by independent XOR at each site. Use one copy of each offset in the sign $f$ on a flag vector. Squaring the average of $`f(A+J)`$ by Cauchy–Schwarz conditional on $J$ bounds $`\beta^2`$ by the average of $`f(A+J)f(A'+J)`$. In this product $`J_i`$ occurs with coefficient $`B(Y,a_i)`$ for $`Y=\sum_i(A_i+A_i')a_i`$. The other factors have modulus one. Thus for $`Y=X-c`$ under $Q$,

```math
 \beta^2\le\mathbb E_Q\prod_{i:B(Y,a_i)=1}\sqrt{1-2p_i}
 \le \mathbb E_Q e^{-W(Y)},\qquad W(y)=\sum_{i:B(y,a_i)=1}p_i .
```

Consequently $`D_0=\{W(Y)\le s\}`$ has $Q$-mass at least $`2^{-s}`$. Put $`u_i=\Pr_Q(B(Y,a_i)=1\mid D_0)`$. Then $`\sum_i p_i u_i\le s`$. This returns to the product on the original flags even when the retained law has no comparable high-mass event.

## Check of the previous finite bound

For $`0\lt\tau\le1/2`$ let $V$ be spanned by the columns with $`u_i\le\tau`$, of dimension $r$. Then $`M(V)\le s/\tau`$. For any basis $`v_j`$ chosen from these columns the projection $`U=(B(Y,v_j))_{j=1}^r`$ has conditional entropy at most $`r h_2(\tau)`$ on $`D_0`$, where $`h_2`$ is binary entropy. Hence some $Q$-atom of $U$ has probability at least $`2^{-t}`$ for $`t=s+r h_2(\tau)`$. Denote the projection columns by $`v_i'`$.

For uniform $w$ on the dual set $`\mathbb F_2^r`$ write $`D(w)=\sum_{w\cdot v_i'=1}p_i`$. The bias is at most $`e^{-2D(w)}`$ in absolute value. Fourier inversion at the atom gives $`\Pr(D(w)\le t+1)\ge2^{-t-1}`$. On this event retain columns with conditional parity-one probability at most $`1/4`$. Their rank is at most $`6(t+1)`$ by completing a basis and charging at least $`1-h_2(1/4)\gt1/6`$ bits per independent form against the entropy deficit. This uses the basis argument of [Impagliazzo, Moore and Russell, version 2, Lemma 2 and its proof](https://arxiv.org/pdf/1205.0263#page=2), taking the indicator of this frequency set. The omitted weight is at most $`4(t+1)`$ by conditional averaging. Exception positions cost at most $`\ell(1+K+6(t+1))`$ using $`\log_2\mathrm e\lt3/2`$. The projected span adds at most $`6(t+1)`$ bits. The projection has rank at least $`r-2`$ on $F$, so its fibers cost at most $`b-r+2`$ bits. Adding this estimate to the first description gives exactly the previous finite allowance

```math
 2H_P(X)\le b+2+\ell\big(14+2K+12s+2s/\tau+12b h_2(\tau)\big).
```

With $`v=(1+K)/b`$ small, $`\tau=\sqrt{v/\log_2(2/v)}`$ works by $`h_2(\tau)\le\tau\log_2(\mathrm e/\tau)`$. A fixed rate gap then forces $`1+K=\Omega(b/(\ell^2\log_2(2\ell)))`$ since $`v\log_2(2/v)`$ is increasing near zero. The next proof removes the last logarithmic loss.

## A subspace and a biased dual test

Set $`\delta=1/(4\ell)`$. Choose a binary subspace $V$ minimizing $`M(V)+\delta\dim V`$ over **all** subspaces of $F$. No efficient search for it is required. Write $`r=\dim V`$. The columns lying in $V$ span it since taking their span preserves $`M(V)`$. For every subspace $`T\subseteq V`$,

```math
 \sum_{i:a_i\in V\setminus T}p_i\ge\delta(r-\dim T).
```

Build a basis from the columns in $V$ by increasing $`u_i`$, taking every independent column. This is the greedy basis rule with weights $`-u_i`$ from [Edmonds, 1971, statement 18](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Edmonds1971.pdf#page=4). At a level $h$ let $T$ be the span of columns in $V$ with $`u_i\lt h`$. The chosen columns of cost below $h$ already span $T$, regardless of ties. The number of chosen columns of cost at least $h$ is $`r-\dim T`$. Every column in $`V\setminus T`$ costs at least $h$. Integrate the preceding inequality over $`0\le h\le1`$, equivalently summing at the distinct levels with weights equal to the gaps to their predecessors. For the chosen index set $I$ this gives

```math
 \delta\sum_{i\in I}u_i\le\sum_{i:a_i\in V}p_i u_i\le s .
```

Use $`\pi(y)=(B(y,a_i))_{i\in I}`$ and $`U=\pi(Y)`$. Instead of specifying an atom, take $w$ with independent Bernoulli coordinates of parameter $`3/8`$ on $`\mathbb F_2^r`$, independent of the original flags. Each active coordinate of $U$ multiplies the mean sign by $`1/4`$. Put $`a=1+s+2s/\delta`$. By conditioning on $`D_0`$ and using convexity,

```math
 \mathbb E_w\prod_{i:w\cdot\pi(a_i)=1}(1-2p_i)
 = \mathbb E_Q 4^{-\mathrm{wt}(U)}
 \ge 2^{-s}4^{-s/\delta}=2^{1-a}.
```

Thus $`A=\{w:D(w)\le a\}`$ has probability at least $`2^{-a}`$ for this *biased* measure, with $`v_i'=\pi(a_i)`$ in the definition of $D$. Indeed the integrand is at most one and off $A$ at most $`e^{-2a}\le2^{-a}`$.

Let $S$ be spanned by those $`\pi(a_i)`$ with conditional parity-one probability at most $`1/8`$ on $A$. For $`d'=\dim S`$, a basis gives $`d'`$ independent linear forms on $w$. Their output bits need not be probabilistically independent. But **each joint atom** before conditioning has mass at most $`(5/8)^{d'}`$. Choose an invertible column minor, fix all coordinates outside it and solve uniquely for the pivot bits. Independence of the underlying bits gives the bound at each fixing. Conditional on $A$ the joint entropy is at least $`d'\log_2(8/5)-a`$ by the resulting maximum atom, and at most $`d'h_2(1/8)`$ by subadditivity. Since $`\log_2(8/5)-h_2(1/8)\gt1/8`$ by $`7^7\gt2\cdot5^8`$, we have $`d'\le8a`$. This argument also covers an empty basis.

Every column outside $S$ contributes more than an eighth of its probability weight to the conditional average of $D$ whenever that weight is positive. For $`L=\pi^{-1}(S)`$ we obtain

```math
 M(L)\le8a,\qquad
 \dim L\le b-r+2+8a.
```

In particular $L$ may be incomparable with $V$. Global minimality against this one competitor supplies

```math
 M(V)\le M(L)+\delta(\dim L-r)\le8a+\delta(b-2r+2+8a).
```

Use the first description of $X$ with this value. The term in $r$ cancels because $`4\ell\delta=1`$. The explicit conclusion is

```math
 H_P(X)\le b/2+1+\ell(1+K)+(16\ell+4)\big(1+(1+8\ell)s\big).
```

As $`s=O_\varepsilon(1+K)`$ this proves the stated bound. The same argument applies at the displayed value of $s$ whenever a single nonzero error parity of bias $`\beta`$ under $Q$ is given. It uses independence within the product down to one bit, both for the convolution square root and for the weighted sign. Independence of larger groups alone supplies neither step. This is an information inequality on a measured law. It neither constructs a general witness nor settles the class question.

## Independent checks

Run `python3 -B experiments/check_a_biased_projection_of_cubic_flags.py`. In the [signed replay](../experiments/check_a_biased_projection_of_cubic_flags.py) at `8d6ee1c39`, the seven-flag dependent law uses nested initial intervals of sizes $`15,28,39,48,60,63,64`$ in 128 places, reversing four flags. Its offsets are $`13,1`$ before complementing. The convolution square uses one-bit numerators $`1,2,3,4,6,7,8`$ over sixteen, with all 128 atoms checked exactly against the fitted product. The retained law has mean error weight $`91/128`$ on four bits, entropy about 2.23628 bits on $X$ and divergence about 3.84457 bits. The all-active pattern after reversal has probability $`15/128`$ against $`11609325/34359738368`$ under the product. The largest retention producing this law from the product is $`773955/268435456`$. Separately 24 independent triples with columns $`1,2,3`$ in disjoint binary planes and bit probability $`1/4`$ have output zero with probability $`(7/16)^{24}`$. Keeping only the all-active vector forces 72 active exceptions at cost 144 bits of divergence.

All fifteen nonzero characters are tested on three laws, including repeated columns, a deterministic bit and a tied subspace cost. Thirty polar forms have zero radical dimension and fifteen have dimension two. For nonzero biases the checker tries all 67 subspaces at each test, finding 59 maximizing spans with ties counted and checking 118 dual tests, uniform and biased. Fifteen character tests have a proper conditioning event. Probabilities, convolution, sign sums and subspace comparisons use exact arithmetic. Logarithms, exponentials and thresholds involving them use floating point. At hard radius $`3b/8`$, $`m=b^2`$ and $`p\ge 1/b`$, the following are rational substitutions rounded upward, using $`s\le11+10\log_2 b`$ and the previous dyadic schedule.

| Field width | Previous rate cap | Biased projection cap |
| ---: | ---: | ---: |
| $`2^{32}`$ | 0.866509 | 0.541920 |
| $`2^{40}`$ | 0.535341 | 0.500316 |
| $`2^{64}`$ | 0.500022 | 0.500000000076 |

[Lean checks](../lean/BiasedSubspacePrice.lean) at `818b90493` cover the finite summation over levels, the numerical entropy gap after exponentiation and the final price comparison from its displayed assumptions. Use `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/BiasedSubspacePrice.lean` with Lean 4.19. The declarations use `propext`, `Classical.choice` and `Quot.sound`. The field, entropy and conditioning steps remain written proofs.

The initial comparison granted the uniform large-spectrum bound and directed the test to retention and the biased dual. Searches for Chang inequalities on biased products, quadratic extractors, weighted matroid density and greedy bases gave the two classical comparisons above. Neither by itself provides the projection estimate for this prescribed cubic character. Priority remains open.
