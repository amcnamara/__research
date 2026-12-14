# Listing verified words after a quadratic map of Fourier labels

A public quadratic decoder can put many individually light Fourier labels on the same old word. The cost depends on how the quadratic bits share their inputs and on the required mass.

* A polynomial number of explicit affine pieces suffices for a polynomial-time classical list at any inverse-polynomial threshold. This includes one switch shared by arbitrarily many quadratic bits.
* For one product of two label bits per output, a fixed positive threshold also permits a polynomial list. For threshold $p$ the bound grows as $`n^{O(\log(2/p))}`$ on $n$ output bits, times polynomial input and confidence factors.
* With **disjoint** single products and threshold $1/n$, no classical polynomial-query algorithm always produces a polynomial-size list with constant confidence. This is a chosen-sign oracle bound. It survives even if the only further oracle checks a proposed word for equality to a hidden target.
* If each output may sum a long block of disjoint products, the query obstruction already holds at threshold $1/4$.

The last two statements concern arbitrary sign oracles. A public sign circuit or the original SAT input may supply further information. In particular the hidden equality control gives **no** lower bound for unrestricted polynomial-time computation on formulas.

## Experiment and access

For an arbitrary Boolean sign $f$ on $m$ bits, put

```math
       \widehat f(z)=2^{-m}\sum_x f(x)(-1)^{z\cdot x},
       \qquad \Pr[Z=z]=\widehat f(z)^2.
```

One coherent sign evaluation between two Hadamard layers produces $Z$. Read the public map $D$ and check the candidate $D(Z)$ by the specified verifier. The classical algorithm has the description of $D$ and ordinary chosen evaluations of $f$. Its list should simultaneously contain every $y$ with $`\Pr[D(Z)=y]\ge p`$, with probability at least $`1-\eta`$. When there is a public verifier we run it on every output and keep only passing words.

Grant the [affine projection and prefix method](listing-projected-sat-witnesses-from-forward-phase-tables.md) at `d2900762`, the [damaged phase comparison](acquiring-a-merged-sat-witness-from-two-damaged-phase-tables.md) at `ad3729d6` and the [verified Fourier reduction](finding-a-verified-pair-after-a-noisy-quantum-comparison.md) at `547e5e8fe`. The focus here is the output fibers of one unrestricted sign. There is no sparsity or damaged-table promise. Early stopping at a heavy label need not give any answer. Complete dephasing of the sign state before the final Hadamards instead gives uniform $Z$.

## A switch between affine maps

Suppose the decoder description lists $B$ disjoint affine pieces covering its input. On one piece the guard is $`A z=b`$ and the first $j$ output bits are $`L z+c`$. The matrices may depend on the piece. For independent uniform $x,u,v$ of the corresponding lengths,

```math
   \Pr[A Z=b,\ L Z+c=w]
   =\mathbb E\,(-1)^{u\cdot b+v\cdot(c+w)}
                f(x) f(x+A^\top u+L^\top v).
```

The autocorrelation of $f$ at a shift is the character moment of $Z$, so averaging the two masks imposes both equalities including redundant or impossible rows. Choose a uniform piece and multiply the result by $B$ for an unbiased estimate of prefix mass. Given $j$ all requested prefixes share each sign pair.

At each depth use $`\lceil128 B^2 p^{-2}\log(4\cdot2^n/\eta)\rceil`$ independent pairs. Hoeffding and a union bound over fewer than $`2^{n+1}`$ prefixes give simultaneous error at most $p/8$ except with probability $`\eta`$. Extend both children of each retained prefix, testing at $3p/4$, and abort if more than $2/p$ pass. On the good event every heavy word survives and the cap is never reached. Both the description cost and computation of all masks count. There is no need to acquire such a partition from an arbitrary circuit. In particular $`D(a,b,w)=a\oplus wb`$ for a single bit $w$ has two visible pieces. More generally a supplied small set of controlling linear forms works by enumerating their settings when the restricted outputs become affine.

## Products on separate pairs

Now $`D_i(z)=z_{a_i}z_{b_i}`$. For the positive result we may even allow overlaps. Let

```math
       t=\min\{n,\lceil \log_2(2/p)\rceil\}.
```

For every set of $t$ outputs, identify the at most $2t$ raw bits used there. Fix all other **sign input** bits uniformly. Enumerate the restricted sign on the selected bits, take its Walsh transform, square the normalized entries and collect the resulting probabilities by the $t$ product values. Averaging over restrictions gives the true marginal. Indeed, the unused-coordinate Walsh characters of distinct frequencies are orthogonal under the random fixing. Every returned marginal entry lies in $[0,1]$ and the table sums to one.

Use $`\lceil32p^{-2}\log(2\binom nt 2^t/\eta)\rceil`$ independent restrictions per set. Hoeffding again gives error at most $p/8$ for every entry simultaneously with probability at least $`1-\eta`$. Keep only entries of mass at least $3p/4$ in each table. Grow binary prefixes, rejecting a child when it violates any of the retained tables on coordinates seen so far. All actual heavy words survive on the good event.

If $`2^t p\ge2`$, no set of $t$ coordinates already seen realizes all its patterns among surviving prefixes, even on a bad draw. They would require total estimated mass at least $`2^t 3p/4\gt1`$. The [Sauer–Shelah lemma](https://www.iutzeler.org/assets/teaching/BigData/main.pdf#page=35) bounds the number at depth $j$ by $`\sum_{i=0}^{t-1}\binom ji`$. For completeness, split a family by its last bit. After dropping this bit, the union still cannot realize all patterns on $t$ positions, and the intersection cannot do so on $t-1$ positions. Their sizes add to the original size. Induction gives the stated bound by Pascal's identity, starting with one empty word and no family if even the empty set is forbidden. If $`2^t p\lt2`$ then $t=n$ and the trivial $`2^n`$ bound suffices.

The number of ordinary sign calls is at most $`\binom nt 4^t`$ times the number of restrictions per set. Computing the transforms, testing all relevant tables on every child and checking the resulting list all fit the claimed bound. At inverse-polynomial threshold this list can be larger than polynomial. This distinction matters below.

## Turning spectral mass into a Boolean sign

Here is the probabilistic construction used for both lower bounds. It uses the Gaussian sign and orthant comparison idea of [Aaronson, Theorem 19 on Fourier Checking](https://arxiv.org/pdf/0910.4698#page=24). The reference Gaussian here may itself be correlated. The input consists of **one** sign and a known decoder.

For a distribution $`\mu`$ on raw labels take independent standard normal variables $`G_z`$. Define

```math
 X_x=\sum_z\sqrt{\mu(z)}\,G_z(-1)^{x\cdot z},\qquad
 f(x)={\rm sign}(X_x).
```

Each $`X_x`$ has variance one. Its covariance with $`X_{x'}`$ is the parity moment of $`\mu`$ at the difference of the two addresses. Moreover

```math
 \mathbb E[\widehat f(z) G_z]=\sqrt{2/\pi}\sqrt{\mu(z)},\qquad
 \mathbb E[\widehat f(z)^2]\ge (2/\pi)\mu(z).                       \qquad (1)
```

Indeed, conditioning $`G_z`$ on $`X_x`$ multiplies the latter by their covariance. Its sign times itself has mean $`\sqrt{2/\pi}`$. Average with the Walsh character, then use Cauchy–Schwarz. Thus if a proposed target fiber has $`\mu`$ mass $b$ and $`2p\le 2b/\pi`$, the probability over signs that its measured mass is at least $p$ is at least $p$. This follows by bounding the measured mass by one on that event and by $p$ outside it.

### Adaptive reads

Let $M$ possible targets be uniformly hidden. Compare the induced Gaussian for each target with one common reference. Suppose each covariance entry changes by at most $`\alpha`$ and each reference submatrix at distinct queried addresses has minimum eigenvalue at least $`\gamma\gt0`$. At $q$ fixed distinct sites the operator norm change is at most $`q\alpha`$. Thus the new covariance lies between $`1-\lambda`$ and $`1+\lambda`$ times the reference in positive semidefinite order for $`\lambda=q\alpha/\gamma`$. For $`\lambda\lt1`$ the probability of **any orthant** is bounded above by the reference probability times

```math
                  K_q=\left(\frac{1+\lambda}{1-\lambda}\right)^{q/2}.
```

To see this, bound the determinant term in the density by the lower covariance multiple and bound the exponential by the upper multiple. The latter Gaussian rescales the reference uniformly, hence gives exactly the same orthant probabilities. For $`q^2\alpha/\gamma\le1/4`$ and $`q\ge1`$ this ratio is below two by taking logarithms. With no reads use ratio one.

Fix all coins of a classical algorithm that reads at most $q$ signs, makes at most $v$ equality guesses at a target oracle, and outputs at most $L_0$ words. Run its tree with every equality reply negative. Each leaf describes one orthant on the distinct sign sites queried on that path. Repeated sites give no new constraint. If the real algorithm either discovers or lists the hidden target, it occurs among the guesses or outputs on the all-negative run for that same sign. Summing the bound over these leaves and averaging over the target and coins gives

```math
                 \Pr[\text{hidden target found}]
                    \le K_q (v+L_0)/M.                              \qquad (2)
```

For a list with no equality information take $v=0$. An algorithm guaranteed to recover a heavy hidden target with probability at least $2/3$ whenever it is heavy would achieve at least $2p/3$ by (1). The targets need not be heavy on every draw. The contradiction is with a worst-input guarantee. A witness checker that gives its whole description is stronger than an equality oracle.

### Long disjoint parity sums

Divide $`2n^2`$ raw bits into $n$ disjoint blocks, each containing two vectors of length $n$. Output their binary inner product on each block. For each hidden word $b$ choose $`\mu_b`$ uniform on its whole decoder fiber. For one block the size of the bit-$`b_i`$ fiber is $`2^{n-1}(2^n+(-1)^{b_i})`$. Every nontrivial parity moment has magnitude at most $`1/(2^n-1)`$. Expand the bit test as half of one plus a signed inner-product phase. Summing the phase against a character over the first vector fixes the second, giving magnitude $`2^n`$ before normalization.

The blocks are independent. Distinct Gaussian sites therefore have covariance at most $`1/(2^n-1)`$ in magnitude. Take independent Gaussian coordinates as the reference, $`\gamma=1`$, and $`M=2^n`$. For example, $`q,v,L_0\le2^{n/3}`$ contradict constant confidence in recovering every word of mass at least $1/4$ for sufficiently large $n$. Dephasing would give hidden mass at most $`2^{-n}(1+2^{-n})^n`$.

## Hiding a word even with one product per bit

Now let $m=2n$ and $`D_i(z)=z_i z_{n+i}`$ with no sums. Merely conditioning on one fiber would expose the required ones at single positions. Instead we match low moments of the **output** and pay for a small atom there. The other raw parity tests then attenuate over many pairs.

### A positive law with common low moments

Choose integers $`1\le r\lt L\le n`$. Hide a uniform $r$-subset $A$ of the output positions and write $a$ for its incidence vector. Use square nodes as in [Špalek, Section 3 and Lemma 4](https://arxiv.org/pdf/0803.4516#page=3). Here the interpolation is at zero with the following exact weights.

```math
 t_i=\frac{i^2}{2L^2},\quad
 w_i=\prod_{j\ne i}\frac{j^2}{j^2-i^2}
     =2(-1)^{i+1}\frac{\binom{2L}{L-i}}{\binom{2L}L},
 \qquad 1\le i\le L.
```

The factorial identity follows by splitting the denominator factors into $j-i$ and $j+i$. Thus $`|w_i|\le2`$ and $`\sum_i w_i P(t_i)=P(0)`$ for every polynomial of degree below $L$.

Write $`B_i`$ for the product law of $n$ Bernoulli bits with one probability $`t_i`$ and $`B_i^A`$ for the law conditioned on ones throughout $A$. Set

```math
 \nu_0=\frac1L\sum_i B_i,\qquad
 \theta=\frac1{2L(2L^2)^r},\qquad
 \nu_A=\nu_0+\theta\left(\delta_a-\sum_i w_i B_i^A\right).
```

This is a probability law with mass at least $`\theta`$ at $a$. Total mass is preserved by exact interpolation of constants. Each signed payment is covered inside its own component since $`B_i^A\le t_i^{-r}B_i`$ pointwise and $`2\theta\le t_i^r/L`$. For any test depending on fewer than $L$ coordinates, its mean under the conditional Bernoulli law is a polynomial of degree below $L$ in the one probability. At zero its value is the test on $a$. The correction therefore leaves every such marginal unchanged.

### Covariances on the actual pairs

Lift a word sampled from either output law by drawing its raw pairs independently and uniformly in their local fibers. For an output one this fixes 11. For zero it chooses uniformly from 00, 01 and 10. Finally mix half this lift with half uniform on all raw strings. Denote the result by $`\mu_A`$ or $`\mu_0`$. The target mass under $`\mu_A`$ is at least $`\theta/2`$. The reference covariance on every set of distinct sign inputs is at least half the identity.

For any nonzero parity on a raw pair let $d$ be its sign on 11. On the other three strings its mean is $-d/3$. Thus on an unlocked pair under $`B_i^A`$ the mean is $`d(4t_i-1)/3`$, of absolute value at most $1/3$. At fixed word $a$ outside $A$ the same magnitude bound holds. A mask touching fewer than $L$ pairs has equal moments in the two lifts by the marginal identity. For every other mask at least $L-r$ touched pairs lie outside $A$. Independence in each component yields the entrywise covariance bound

```math
       \alpha=\frac{\theta(1+2L)}{2\cdot3^{L-r}}.                    \qquad (3)
```

Apply (1) with $`p\le\theta/8`$, since $`\theta/\pi\gt\theta/4`$. Equation (2) applies with $`M=\binom nr`$ and $`\gamma=1/2`$. Dephased mass is $`(1/4)^r(3/4)^{n-r}`$.

### Two resource bounds

**Polynomial list.** Fix any integer $`C\ge1`$, take $`L_0\le n^C`$, $v=0$, $r=C+3$ and $`L=\lfloor n^{1/(2r+2)}\rfloor`$. Then $`\theta/8\ge1/n`$ for sufficiently large $n$. With $p=1/n$, even $`q\le 2^{L/4}`$ would give $`2q^2\alpha\le1/4`$ eventually. But the chance bound in (2) is $`O(n^{-3})`$, below $`2/(3n)`$. A polynomial list of a given degree thus requires superquasipolynomially many sign calls for some inputs.

**Equality guesses counted too.** Let $`L=\lceil(\log n)^2\rceil`$ and $`r=\lfloor\log n/(8\log\log n)\rfloor`$ using natural logarithms. Then $`\theta=n^{-1/2+o(1)}`$ and $`M=\exp((1/8+o(1))(\log n)^2/\log\log n)`$. If $`q+v+L_0\le\sqrt M`$, equation (3) still gives $`2q^2\alpha\le1/4`$, whereas (2) gives at most $`2/\sqrt M`$. This is again insufficient for $p=1/n$. The lower bound is $`n^{\Omega(\log n/\log\log n)}`$ on this combined cost. These results allow the earlier positive algorithm because its list at this threshold can itself have quasipolynomial size.

The numerical control with $`n=2^{80},r=5,L=200`$ tests only arithmetic. With $`p=\theta/8\ge1/n^2`$, $`q=v=2^{120}`$ and $`L_0=n^3`$ the left product $`2q^2\alpha`$ is below $`5\cdot10^{-46}`$ and the target probability bound is below $`2\cdot10^{-46}`$. There is no enumeration at this size.

## Signed control and limits of the transfer

The [experiment](../experiments/listing_quadratic_images_of_fourier_labels.py) uses the original six-site signed parity formulas. For this comparison the generator first obtains the unique positive assignment by direct inspection of the small source. In site order it is 110001, integer 35 with site one least significant. This is a known-answer control. Neither decoder is given that answer.

On 62 sign inputs the phase uses a linear term with frequency 35 and 63 on the two six-bit blocks, and the sum of 25 disjoint products on the other 50 bits. The Fourier sample has fixed first blocks and 50 independent uniform bits, by the two-bit Walsh calculation. Every individual label has mass $`2^{-50}`$. Use one of the uniform bits as the affine switch. The switch produces 35 and 28 with equal probability. The product decoder produces 35 certainly. At threshold $1/2$ the two ordinary readers used 221460 and 253680 sign calls respectively. Each candidate underwent full verification. All 64 lifted words per file were also scored directly for comparison.

| Signed file, 577080 clauses each | Verified after switch | Verified after products | Terminal mass in the two cases |
|---|---|---|---|
| Unique | 35 | 35 | $1/2$, $1$ |
| Both | 28, 35 | 35 | $1$, $1$ |
| Inconsistent | none | none | $0$, $0$ |

For a uniform dephased raw label the switch is uniform on six bits, while each product has one probability $1/4$ independently. Thus a single accepted word of weight three gets probabilities $1/64$ and $27/4096$ in the two cases. Original checking costs, erased work and the [clock factors](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#preparation-clock-and-costs) still apply. An implementer supplying the linear terms directly could read this particular witness without a quantum experiment.

The first estimator check evaluated the Walsh absolute sums for the zero word event on all 8192 active addresses. The switch gave $127/64$ and the products $729/64$. For products the local indicator of zero has absolute sum $3/2$, so the cost of this specific sign-weighted estimator grows exponentially. The query bound above required a separate argument.

On six product pairs the exact planted-law checks use three placements for each choice of parameters. The maximum covariance changes are $4/59049$ at $r=1,L=3$ and $1/9437184$ at $r=2,L=4$. The script checks every mask and verifies all eight inner-product targets on three blocks of four bits. Sixteen seeded Gaussian sign draws per setting are illustrative only. The proofs use (1) and (2).

One coherent sign query is an oracle charge. The construction defines a distribution over truth tables, without giving a polynomial-size sign circuit. Looking directly at its generating data can expose the hidden set. In particular, the equality checker in (2) is a black box. No hardness of inspecting or compiling an explicit SAT formula follows. The [opposite direction for a verified Fourier sample](finding-a-verified-pair-after-a-noisy-quantum-comparison.md#a-reverse-reduction-retaining-the-positive-sign-test) uses coherent access to the check and a prepared sign. No polynomial-time production of such data from a general formula is obtained here.

Run the first command in the repository and the second in sibling `../math` at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

```sh
python3 -B experiments/listing_quadratic_images_of_fourier_labels.py --physical
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/HiddenProductWord.lean
```

[Lean 4.19](../lean/HiddenProductWord.lean) checks the scalar conditional payment, local parity decay, conversion from expected mass to frequency and first-order mean-square bound. All four declarations use `propext`, `Classical.choice` and `Quot.sound`. [Captured obligation](../metrics/lean-search-benchmark/captures/paying-for-a-heavy-word-inside-a-moment-matched-mixture.json). The finite-distribution construction, interpolation, Gaussian comparison and algorithms are separate proof steps.
