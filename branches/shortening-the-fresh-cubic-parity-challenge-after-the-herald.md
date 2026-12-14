# Shortening the fresh cubic parity challenge after the herald

The [late parity test](one-late-parity-of-the-cube-with-only-local-answers.md) can use **logarithmically many fresh random bits** for polynomial parameters. The list of possible masks can be public before any state is prepared. The random index must be independent of the entire system and drawn after retention. The sites may even see the index itself.

The list depends on the desired bias guarantee. For any one fixed polynomial list there is an inverse polynomial bias at which a product strategy defeats a positive linear charge. A basis of the dual space already fails at constant bias.

## Inputs and guarantee

Use the [prechallenge model and local replies](one-late-parity-of-the-cube-with-only-local-answers.md#what-happens-before-and-after-the-challenge) at `f3d5947a4`. There are $`m\ge2`$ sites. A fixed diagonal filter of probabilities $`f_\omega`$ on the classical histories retains probability $`p\gt0`$. All residual work is counted. The input $x$ in $`K=\mathbb F_{2^b}`$ is an affine function of the measured flags, optionally after the same triangular affine permissions. The retained input has min-entropy $h$. The verifier supplies a common binary linear functional $`\lambda`$. The exclusive-or of local answers should equal $`\lambda(x^3)`$. There are **no messages after the question**.

For a seed $s$ let $`O_{s,\omega}`$ be the tensor product of local signed observables, all Hermitian contractions. With $`v_\omega`$ the unnormalized work vector put

```math
 C_\omega=\mathbb E_s(-1)^{\lambda_s(x^3)}O_{s,\omega},\qquad
 M=p\beta=\sum_\omega f_\omega\langle v_\omega,C_\omega v_\omega\rangle.
```

Take $`0\lt M_0\le M`$ with $`M_0`$ specified **before** choosing the challenge family. The conditional success probability is $`(1+\beta)/2`$. The same result holds for a guarantee on the average absolute conditional bias, using absolute values around the inner products.

Grant the [cut truncation and projection premises](one-late-parity-of-the-cube-with-only-local-answers.md#a-finite-price). Put $`d=\Delta+B`$, where $`\Delta`$ is the sum of input squared Schmidt tails beyond rank $R$ across all interior cuts, and $B$ is the sum of true unconditional discarded probabilities on any eligible prechallenge message projections. Take $`B=0`$ without such projections. At cut $j$ and fixed classical crossing record $u$ let $`r_{ju}=R2^{q_j(u)}`$ be the available rank after the charged quantum sends. Use $`D_j`$ as an upper bound on the number of different crossing guard values. Let $W$ bound every $`D_j r_{ju}`$.

Require that every nonzero $z$ in $K$ has $`|\mathbb E_s(-1)^{\lambda_s(z)}|\le\eta`$, with the following budget and list thresholds.

```math
 \eta=\frac12\left(\frac{M_0}{mW}\right)^4,\qquad
 \epsilon_{ju}=\frac16\left(\frac{M_0}{m^2D_j r_{ju}}\right)^4.
```

Use $`\epsilon=1`$ at empty cuts. Define $`\nu`$ by normalizing the absolute correlation weights $`f_\omega|\langle v_\omega,C_\omega v_\omega\rangle|`$. Its input entropy is at least $`h+\log_2\beta`$. Use the parent's first positive cut $J$ with listed suffix and last earlier cut $I$ with listed prefix. Record $`P=(I,J,C_I^{\rm cl},C_J^{\rm cl},t_J)`$, including both classical crossing records and the later guard vector. Define the information deficit

```math
 L=H_\nu(x\mid P)-1-\mathbb E_\nu\log_2\frac1{\epsilon_I\epsilon_J}.
```

Then the finite charge is

```math
 \frac d p\ \ge\ \beta(L-3). \qquad (1)
```

In particular, on open flags without crossing communication take $`W=R`$. Only the two cut positions must be recorded, so

```math
 \frac{\Delta}{p}\ge
 \beta\left[h+\log_2\beta-\log_2\binom{m+1}{2}
 -4-2\log_2 6-8\log_2\frac{m^2R}{M_0}\right].
```

This preserves the leading coefficient of the uniform-mask result even at a prescribed inverse polynomial bias. Its [maskwise Bell strategy](one-late-parity-of-the-cube-with-only-local-answers.md#sharpness-and-the-time-of-selection) also works for these masks. The bound concerns a distributed answer after a fixed herald. A verifier seeing all flags can compute the cube itself.

## The two different rectangle errors

Fix a cut, crossing record and permission. Use the same subprobability row and column weights $`\alpha_i,\gamma_j`$ from the rank calculation, restricted to missed totals. For this paragraph $`i,j`$ index rows and columns. Every atom on either side after pushing to the respective partial totals $`a_i,b_j`$ is at most the current $`\epsilon`$. For a real filter $`|F_{ij}|\le1`$ independent of the seed use the matrix

```math
 T_\lambda(i,j)=\sqrt{\alpha_i\gamma_j}\,F_{ij}
                   (-1)^{\lambda((a_i+b_j)^3)} .
```

The filter can be correlated across the two sides. In the trace of $`(T_\lambda T_\lambda^*)^2`$, a rectangle contributes its four weights $`\alpha_i\alpha_{i'}\gamma_j\gamma_{j'}`$, four bounded filter factors, and the character on $`z=uv(u+v)`$, where $`u=a_i+a_{i'}`$ and $`v=b_j+b_{j'}`$. The total weight with $`z=0`$ is at most $`3\epsilon`$ by [the rectangle lemma](../lean/LateCubicParity.lean). On every other rectangle the mean character has magnitude at most $`\eta`$. All rectangle weights together sum to at most one. For two independent seeds the mean character for their sum is exactly the square of the first mean. Thus

```math
\begin{aligned}
 \mathbb E_s\|T_{\lambda_s}\|_{\rm op}
 &\le (3\epsilon+\eta)^{1/4},\\[0pt]
 \mathbb E_{s,s'}\|T_{\lambda_s+\lambda_{s'}}\|_{\rm op}
 &\le (3\epsilon+\eta^2)^{1/4}.
\end{aligned}
```

Both use the fourth trace bound and Jensen. Repeated indices and identical masks are included. The character calculation is applied to a scalar matrix **after** the local observable bound at each seed or pair. For $`C_\omega^*C_\omega`$ the local factors are ordered products $`O_{s,\omega}^*O_{s',\omega}`$ grouped by the two sides. Each is contractive. Their dependence on both indices may go beyond the sum of the masks. The proof never interchanges their order or asks a site to jointly measure incompatible observables.

Use the parent's rank factor $`r_{ju}\|g\|^2`$ at each record for the truncated work $g$. Sum over at most $`D_j`$ permissions and then over records of total squared norm at most one. With $`A=D_jr_{ju}`$, the required comparisons are

```math
 A^4(3\epsilon+\eta)\le(M_0/m)^4,\qquad
 A^4(3\epsilon+\eta^2)\le(M_0/m^2)^4.
```

For the second use $`A\le W`$ and $`M_0\le1\le W`$. The first filter can include signs chosen from the averaged block expectations. Those signs must stay fixed when expanding the seed average.

## Paying for the mixed term

Let $`U_1`$ sum $`f|\langle g,Cg\rangle|`$ over all missed pairs of history and cut, and $`U_2`$ sum $`f\|Cg\|^2`$ over the same pairs. The bounds per cut yield $`U_1\le M_0`$ and $`mU_2\le M_0`$. The first allowance is larger by a factor $m$.

Grant the [common row argument](compressing-cubic-crossings-by-their-actions-on-prefixes.md#forgetting-the-first-action) and the [joint summation of misses](adding-the-misses-of-one-late-parity-challenge.md) at `54776e2cc`. Specifically the support at fixed $P$ has size at most $`2^{J-I}/(\epsilon_I\epsilon_J)`$, so $`L\le\mathbb E_\nu(J-I-1)\le m`$. All interior cuts in that gap miss. For positive $L$, absolute correlation mass across misses is at least $ML$, since the total absolute weight is at least $M$. At nonpositive $L$ the lower bound is automatic. Expand around $g$ with $`e=v-g`$, paying $`f\|e\|^2`$ and $`2f\|e\|\|Cg\|`$ as well as the first moment. Cauchy–Schwarz over all missed pairs gives

```math
 ML\le d+2\sqrt{dU_2}+U_1.
```

If $`d\ge Mm`$ then (1) already holds. Otherwise $`dU_2\le M^2`$, proving (1). [ShortCubicChallenge](../lean/ShortCubicChallenge.lean) checks the scalar rectangle perturbation, ordered independent character sums and final unequal-budget implication.

## An exact public seed and its cost

Grant the packed Alon–Goldreich–Håstad–Peralta construction in [Dickinson and Nayak, Proposition 2.2 and Appendix B](https://arxiv.org/pdf/quant-ph/0611033#page=17). Use the smallest $`k\ge2`$ satisfying

```math
 \frac{\lceil b/k\rceil-1}{2^k}\le\eta .
```

Choose two independent uniform elements $`u,v`$ of $`\mathbb F_{2^k}`$ using $2k$ fair bits. With a public binary basis $`e_0,\ldots,e_{k-1}`$, the bit at position $`jk+i\lt b`$ is the binary dot product of $v$ with the coordinates of $`e_i u^j`$. Start at power zero. A nontrivial character tests $v$ against a nonzero polynomial of degree at most $`\lceil b/k\rceil-1`$ in $u$. Averaging over $v$ leaves just the root probability. This proves the bias bound even with a partial last column. Each of the $`2^{2k}`$ seeds counts once. Equal masks keep their multiplicities.

Writing $`Z=mW/M_0`$, the number of fresh bits is at most $`2\lceil\log_2(b/\eta)\rceil`$. The public list has size $`O(b^2 Z^8)`$ including repetitions. If $`b,m,W`$ and $`1/M_0`$ are polynomially bounded, the list is polynomial in the common input length. A draw uses $`O(b)`$ multiplications and dot products on $k$-bit words. The [checker](../experiments/shortening_the_fresh_cubic_parity_challenge_after_the_herald.py) finds a modulus by scanning binary monic candidates with constant term one and testing coprimality with $`x^{2^j}+x`$ for $`1\le j\le\lfloor k/2\rfloor`$ by modular squaring. Any reducible candidate has a factor detected this way. This one-time cost is at most $`2^k\mathrm{poly}(k)`$. The verifier can broadcast the seed and regenerate the mask locally, or transmit the whole $b$-bit mask. The latter saves randomness alone. Sampling a question does not enumerate all answers.

A more recent comparison affects list size. [Cohen, Cohen and Kaplan, ECCC TR26-373, Theorem 1.2](https://eccc.weizmann.ac.il/report/2026/373/download/#page=5), posted December 12, 2026, states a deterministic small-bias construction, polynomial time per index in $b$ and $`\kappa=\log_2(1/\eta)`$, with

```math
 |\mathcal X|\le b\eta^{-2}\,2^{O((\log\kappa)^4\log\log\kappa)}
```

for $`0\lt\eta\lt1/16`$. Our parameters fall in this range. Granting that preprint and uniform indexing gives the same two-moment conclusion. At inverse polynomial bias in the field width the domain bound saves nearly a factor of the width compared with the elementary quadratic dependence on it. An integer interval of that size can be sampled exactly by rejecting out-of-range bit strings with fewer than two trials in expectation. The fixed-length bound above and all reported measurements use only the elementary packed construction. No twist-resilience hypothesis on the local responses is needed.

## A basis fails on the very same flags

Take $`b=2k`$ with odd $k$ in this paragraph. Use a basis beginning with the subfield $`\mathbb F_{2^k}`$. Use $k$ fair independent open flags as the binary subfield input. Retain everything. The input has min-entropy $k$ and every rank-one tail is zero. Cubing permutes this subfield. With a uniform basis question, answering zero has bias $`1/2`$ because half the questions vanish on the whole subfield. On an $`\eta`$-biased family the same reply has bias at most $`2^{-k}+(1-2^{-k})\eta`$, by averaging the characters on the uniform cube.

For a fixed mask, any deterministic local reply on these product sites gives an affine bit of the input. Shared classical coins, if granted, only mix such replies. The optimum therefore comes from the largest absolute Walsh coefficient at each mask. Exhaustive comparisons use the actual subfield cubes in the basis extended by a root of $`Y^2+Y+1`$, irreducible over the odd-degree subfield.

| Field width | Packed seed bits | Distinct packed masks | Basis bias | Packed bias | Uniform bias |
|---|---|---|---|---|---|
| 6 | 6 | 57 | $`3/4`$ | $`9/16`$ | $`9/16`$ |
| 10 | 6 | 57 | $`5/8`$ | $`11/32`$ | $`35/128`$ |
| 14 | 8 | 241 | $`9/16`$ | $`23/128`$ | $`135/1024`$ |

These are optimal biases on the same states with the same herald. The small cases test the distribution and need not satisfy the asymptotic parameter choice. The first pilot instead took one low bit per power over the field of size 16 at width six. It gave 43 distinct masks from 256 seeds, error-character bias at most $`5/16`$ and zero-reply bias $`48/256`$ versus $`1/2`$ on the basis.

## Why the required bias must be specified

Suppose some $t$ masks together get probability $q$. If $`2\le h\le m`$ and

```math
 (t+1)(h-1)\lt b ,
```

a product of fair flags can get bias at least $q$ with min-entropy $h$. For each chosen mask $`\lambda`$ consider its alternating polar form $`\lambda(x^2 y+xy^2)`$. After choosing $i$ independent vectors, imposing orthogonality to them for all $t$ forms leaves a subspace of dimension at least $`b-ti\gt i`$. Choose the next vector outside their span by binary elimination. The resulting $h$ vectors span a common totally isotropic space. Each chosen parity of the cube is linear on this space. Give one generator to each of $h$ sites as input column, with zero columns on any other sites. Each site returns its flag times the requested parity of its generator's cube. All chosen questions are answered perfectly. On any other mask use one local fair coin. The circuit and columns depend only on the public family. No communication or shared entanglement is needed, and the filter can be an independent coin.

In particular take $`m=b`$, no guards or crossing work, $`R=1`$, desired bias $`\beta_0`$, and $`M_0=p\beta_0\ge b^{-c}`$ for fixed $`c\ge0`$. Choose $`h=\lceil32(c+1)\log_2 b\rceil`$ and $`t=\lfloor(b-1)/(h-1)\rfloor-1`$. At sufficiently large width the bracket in the open-flag charge is strictly positive for any bias at least $`\beta_0`$. Thus a guarantee of that form for **every** tape requires the heaviest $t$ masks to have total probability below $`\beta_0`$. A support of size $N$ with $`N\ge t`$ has top mass at least $`t/N`$, and smaller support is covered entirely. Consequently

```math
 N=\Omega_c\!\left(\frac{b}{\beta_0\log b}\right).
```

Even with nonuniform questions the entropy is at least $`(1-\beta_0)\log_2(t/\beta_0)`$, since each mask outside the top group has probability below $`\beta_0/t`$. The fixed-length logarithmic seed order is therefore necessary for polynomial parameters in this regime. Moreover, for any one polynomial list the heaviest single mask gives inverse polynomial bias on a product tape with $`h=\lfloor b/2\rfloor`$. Hence a universal polynomial list chosen without a target inverse polynomial cannot retain this positive charge at every such bias. This tests a universal guarantee allowing a tape to depend on the published list.

The checker builds and scores all replies at widths 10, 14 and 16 for the heaviest one, three and six masks respectively, and for 32 additional groups of nonzero masks at each width. The first three probability masses are $`1/16`$, $`9/128`$ and $`21/256`$ with the indicated seed parameter four.

## Checks of the incompatible measurements and the final price

The [archive replay](../experiments/shortening_the_fresh_cubic_parity_challenge_after_the_herald.py) uses both parent comparisons.

**Correlated filter.** At width five use the [rank-seven table](../experiments/a_late_cubic_parity_and_an_early_correlated_filter.py) with numerator $`1+((i+3j+ij)\bmod7)`$ on two uniform field arguments. Sum all $`32^4`$ rectangles. With the denominator $`(7\cdot32)^4`$ suppressed, the uniform fourth trace mean is $`36{,}210{,}301`$. The packed four-bit seed gives $`98{,}256{,}585`$ and an independent pair gives $`58{,}404{,}634`$. The corresponding three values with an additional fixed binary inner-product sign are $`26{,}703{,}005`$, $`28{,}672{,}593`$ and $`27{,}395{,}116`$. Thus discarding all nonclosing rectangles as under a uniform query is wrong. Direct matrix traces agree with character weighting of the complete rectangle histogram.

**Incompatible measurements.** At width four use the [common-miss Pauli example](../experiments/adding_the_misses_of_one_late_parity_challenge.py) with parameter ten, squared norm denominator 404 and retained records $`9,11,15`$. The four-bit packed seed gives 64 anticommuting ordered pairs among 256. The direct sum of the ordered products agrees with the matrix square on all 16 histories. Reusing the very same seed in both factors instead would give the identity. Signed bias is $`3/4`$, or $`5/12`$ after the phase change on record fifteen, with absolute bias $`7/12`$ in the latter case.

Translating every packed question by mask one preserves its small-bias bound. Now there are 16 anticommuting ordered pairs. The original phase gives bias $`15/16`$. With the common denominator suppressed, each interior cut has tail four, linear and squared truncated moments $`3/2`$ each, and absolute missed signal $`45/8`$. Paying only the full tail and either of these two measured moments would allow just $`44/8`$. The mixed term is real and necessary here. The checker verifies the retained vectors using small Gaussian integers and exact dyadic entries. The singular-vector comparisons are floating-point diagnostics.

**Large parameter check.** Take $`b=4097`$, $`m=4099`$, $`W=R=1`$, open flags, no communication, $`p=1/36`$, $`\beta=2/5`$, $`M_0=1/90`$ and $`h=b`$. Using the same smaller threshold $`2^{-125}`$ at each interior cut, (1) gives $`\Delta/p\ge7634/5`$. The packed rule takes **162 fresh bits**. The same construction with the linear budget needlessly tightened to the squared budget takes 256. The former rule was run on four seeds, finding a degree-81 binary modulus and masks of weights $`1992,2023,2009,2001`$. The large charge is analytic. Neither the exponential number of masks at this concrete width nor the full state was enumerated.

```sh
python3 -B experiments/shortening_the_fresh_cubic_parity_challenge_after_the_herald.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ShortCubicChallenge.lean
```

The Python check used NumPy 2.3.4. Lean 4.19 reports only `propext`, `Classical.choice` and `Quot.sound` for `rectangles`, `pair` and `twoBudgets`. The operator and information estimates outside those scalar lemmas remain written proofs. The [separate postchallenge message problem](the-entropy-of-the-messages-after-a-cubic-challenge.md) pays extra for coherent messages. Its uniform question guarantee is unchanged. The shorter question here does not price that model or imply a class separation.
