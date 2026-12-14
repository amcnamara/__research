# The two-phase Walsh return on a public SAT word

**The return bit is exponentially rare at every address.** At length $n$ each terminal word has probability at most $`9^{649}/2^n`$. This also bounds the absolute return signal for every genuine target. An exact classical sampler reproduces the whole measured register with a very large fixed cost. A faster signed estimate of an arbitrary predicate can lose the threshold at the chosen field.

This test uses the two phases of the [quantum assignment](quantum-research-from-physical-machines-to-public-witnesses.md), a [Forrelation](https://doi.org/10.1137/15M1050902) amplitude with a fourth-root input and a structured final sign. The instance gives the formula explicitly. The computation of each sign, its limited set of linear forms and the distribution of the address all matter here.

## Public circuit

Use $`N=2^n`$ candidates $w$ for the public formula $F$. One can verify any measured word directly. At an ordinary [padded address](reading-a-public-pair-from-an-unanchored-active-chain.md#which-active-law) use $`L=n+1`$, $`M=1024`$, $`d=20`$, $`m=649`$, $`K=ML`$ and an auxiliary field of order $q$, a power of four at least $`64\max(K,m)`$. Its $`4d`$ address elements are uniform and independent, including zero. Write $`x=(1,w)`$, with the first constant bit indexed by zero. In a fixed binary basis use

```math
\begin{aligned}
P_x(t)&=\sum_{j\lt L}x_j t^{M(j+1)-1},\\[0pt]
R_{i,s}(w)&=(h_i+c_s k_i)\cdot P_x(a_i+c_s b_i) \quad (i\lt d),\\[0pt]
R_{d,s}(w)&=h\cdot(\xi^s P_x(z+c_s b_d)),\\[0pt]
C_w&=\bigoplus_{s=0}^{m-1}\prod_{i=1}^{d}R_{i,s}(w),\qquad \chi(w)=(-1)^{C_w}.
\end{aligned}
```

The $`c_s`$ are distinct fixed slot parameters. The hash argument $`\xi`$, final form and all line data are shared across every label and both calls. The desired signal for some unknown satisfying word $v$ is $`\Delta(s)=\mathbb E[s\mid C_v=1]-\mathbb E s`$ for the return probability $s$. The algorithm receives neither $v$ nor conditioned draws.

Prepare the uniform candidate by Hadamards on zero bits. Apply the chain sign, then $`i^{L_F(w)}`$, where $`L_F`$ counts violated signed clauses with multiplicity. Use a reversible mod-four counter, phase it and reverse all the clause tests. Apply the normalized Walsh transform $H$, the same chain sign and $H$ again. Return means the all-zero outcome. The first diagonal in total is $`D(w)=\chi(w)i^{L_F(w)}`$.

A public classical pass can precompute all $`dm`$ affine forms with $`O(dmL\log(ML)\log^2 q)`$ bit operations by fixed-basis field multiplication and powering, given the field. Even trial construction of the field is polynomial for polynomial $q$. **Each** address evaluation costs $`O(dmL)`$ elementary reversible gates with direct wires, including uncomputation of the linear forms, products and parity. Charge both. Count linear work per clause scan of the formula, initialization, clearing scratch and three layers of $n$ Hadamards, or add polynomial tape and routing overhead. All phases are exact Clifford and Toffoli computations with a fourth-root phase. There is no angle fit, repetition on a favorable outcome or supplied candidate.

## A bound at every address

Write $`\widehat f(u)=N^{-1}\sum_y(-1)^{u\cdot y}f(y)`$. Pinning an affine test replaces coefficient $`b_a`$ by $`(b_a\pm b_{a+u})/2`$, with $u$ its linear part. This contracts the sum of absolute coefficients, including at zero masks. Multiplying by one slot sign subtracts twice the restriction to its intersection of pins. It costs at most a factor three. Starting from the constant one gives

```math
\sum_a |\widehat\chi(a)|\le 3^m,\qquad
p_t=\frac1N\left|\sum_w D(w)\widehat\chi(w+t)\right|^2 \le \frac{9^m}{N}.
```

Here $`p_t`$ is the probability at terminal word $t$, by expanding $`H\chi H`$. This bound allows any initial unit diagonal, even address dependent. For the fourth roots [Lean](../lean/TwoPhaseAffineReturn.lean) at `f11c933e7` proves the integer Fourier bound and the squared real-plus-imaginary numerator bound for return in `TwoPhaseAffineReturn.envelope` and `return_bound`. Divide the latter by $`N^3`$. Translation gives the other terminal bounds. `fixed_wide` checks $`9^{649}/2^{4327}\lt2^{-2269}`$. Parsing the public formulas, the circuit identity and the sampler below are separate arguments.

For $J$ actual solutions, the chance that a terminal word passes is at most $`J9^m/N`$. Any fixed rule producing a list of words per terminal outcome has success at most $`9^m`$ times that same rule on uniform terminal bits, since the inequality holds pointwise before postprocessing. In particular any event on the terminal result has a classical uniform-proposal comparison at this fixed factor. For the return bit, $`0\le s=p_0\le9^m/N`$, so also $`|\Delta(s)|\le9^m/N`$. On any sequence of $T$ adaptive ordinary queries, replacing all measured return bits by zero changes transcript law by at most $`T9^m/N`$, by coupling until the first one. This charges failed attempts as well.

## Which interference survives

* With the last sign removed the second and third Walsh transforms cancel. Every result has probability $`1/N`$, with or without the first sign. Removing only the first sign retains the displayed upper bound.
* Dephase in the candidate basis between calls. Before the middle Walsh transform the mixture is maximally mixed. After that transform a diagonal mixture followed by a sign and $H$ also gives uniform results.
* Replace the cost phase by $`(-1)^{[L_F(w)=0]}`$. Stopping just before this test succeeds with probability $`J/N`$ at every ordinary address, as does direct uniform sampling. For active mass $`\omega`$ the [single interrupted test](stopping-a-quantum-score-before-the-verifier.md) gives $`\omega(\Delta_{\rm predicate}-\Delta_{\rm omit\ cost})^2\le4(1-\omega)J/N`$. The failed-clause phase can distinguish different nonsolutions, so this last inference would require another premise there.
* In the [two-path comparison](one-address-phase-on-a-public-witness-register.md#which-paths-a-second-phase-needs), each of $`N^4`$ ordered squared-amplitude terms has absolute weight $`N^{-3}`$. The total is $N$. Under this absolute distribution the four labels are independent uniform. Each singleton or XOR of three has a uniform assignment part. Checking all eight finds a witness with probability between $`J/N`$ and $`8J/N`$ even with coincidences. The large total absolute weight makes a bound based only on summing the individual small biases expensive. The affine intersection argument avoids it.

## Exact sampling after a partial measurement

For the same input and address put $U$ equal to the binary span of the linear parts of all affine tests and $`r=\dim U\le dm=12980`$. The displayed matrix kernel $`\widehat\chi(w+t)`$ vanishes unless $`w+t\in U`$, by repeated pinning. Thus $`H\chi H`$ preserves each computational coset of $U$. Measuring that coset before the two transforms has no effect on the terminal law. It is uniform among cosets since the first operation changes only phases.

The [fixed-clock sampler](../experiments/sector_sampling_of_the_two_phase_public_return.py) takes a uniform $n$-bit word $a$. Let $B$ have independent columns spanning $U$ and choose $T$ with $`B^\top T=I_r`$ by binary elimination. Form the two length-$`2^r`$ lists $`D(a+Bz)`$ and $`\chi(Tu)`$. On the first apply the unnormalized Walsh transform, multiply by the second list and transform again. If the resulting Gaussian integer at $z$ is $`b_z`$, emit $`a+Bz`$ with probability

```math
|b_z|^2/2^{3r}.
```

Indeed, $`\chi(y)`$ depends only on $`B^\top y`$, so the restricted convolution coefficients are exactly the normalized $r$-bit transform of $`\chi(Tu)`$. Divide once by $`2^r`$ for the two transforms and by $`2^{r/2}`$ for normalization inside the coset. The probabilities sum to one and $`3r`$ independent fair bits suffice for one exact draw.

This costs $`2^r`$ times a polynomial in the explicit input and address size on both promise sides. It preserves **every** efficiently tested predicate on the measured register, including its conditional gap on the very same field. The factor at full rank is prohibitive. Measuring a whole word before the transforms would discard interference inside this coset.

## A faster signed estimate has a different threshold

An alternative uses [signed Monte Carlo](https://arxiv.org/abs/1503.07525). For a slot choose a uniform trit. At zero use the constant one. Otherwise use a uniform subset $S$ of its $d$ tests and take

```math
-\prod_{i\in S}(-1)^{1+R_{i,s}(y)}.
```

Averaging over the subset gives minus the indicator that every test is one. The trit average is one third of the slot sign. After multiplying independent factors we have a sign $A$ and a frequency $X$ with $`\mathbb E[A[X=w]]=\widehat\chi(w)/3^m`$. Take two independent such paths. With $`k=\lceil\log_2(9^m)\rceil`$ use $k$ bits for the joint trits. On unused codes emit a fair sign. On valid codes return a sign with mean

```math
\Re\left(A_1 A_2 D(X_1+t)\overline{D(X_2+t)}\right)
```

using a fair sign if zero. Its unconditional mean is $`Np_t/2^k`$. The probability of the positive sign at $`t=0`$ has gap $`N\Delta(s)/2^{k+1}`$, possibly an increase, though its scaled gap could also vanish. For a general predicate take independent uniform $t$ and use a fair sign on predicate failure. This gives the terminal predicate's gap **divided** by $`2^{k+1}\le4\cdot9^m`$. The work is two path sums, two ordinary evaluations of the first diagonal and a predicate test, all polynomial also in $`d,m`$.

For precision use the [single measured bit improvement](what-a-shared-chain-hash-reveals-about-three-other-labels.md) at `4ca57d1f`. At a certified absolute bit gap $g$, with $`\omega_0=0.000444`$ rounded down, check

```math
\gamma=\frac{2\omega_0g}{d}-\frac{2+\sum_{j\lt L}(M(j+1)-1)+L-1}{q}\gt0,\qquad q\gamma^2\ge16L.
```

Under those conditions a trial costs $`q(q-1)`$ fresh ordinary bit calls and polynomial interpolation and verification. Its success probability is at least $`(20/32)\gamma/(1-\gamma)`$. Thus a fixed $`O(1/\gamma)`$ trials suffice at constant confidence on YES and take the same budget on NO. The calls generating each chain phase and the two physical verifier calls on any resulting pair are distinct costs.

At $`n=4327,\ q=2^{72}`$ a **hypothetical** $`g=1/16`$ gives $`\gamma`$ about $`2.775\cdot10^{-6}`$ and clears the square test. The exact sampler retains that comparison. The general signed predicate estimate loses a factor $`2^{2059}`$ and gives $`\gamma`$ about $`-2.0314\cdot10^{-12}`$ at this same field. Increasing the field would require a fresh lower bound on the actual gap there. For the return bit itself even the upper bound $`9^m/N`$ gives negative $`\gamma`$ here and eventually at any polynomial field size. No unconditional score guarantee follows from the signed estimate.

## Literal controls

The [first checker](../experiments/failed_clause_walsh_return_at_a_shared_chain_address.py) compares integer amplitudes and a sparse frequency dictionary. At $`d=m=M=2`$ enumerate all 65,536 ordinary addresses at $`q=4`$ separately for two, three and four candidate bits. For larger fields compute the exact law of one random point-form row by Walsh inversion. For each mask of labels the average over the form vanishes unless the corresponding polynomial evaluates to zero. Let $`D_0`$ be the distribution of an AND of two independent rows as a bit table. The two-slot law is

```math
\frac{\delta_0}{q}+\left(D_0-\frac{\delta_0}{q}\right)*_{\oplus}D_0.
```

At final form zero both slots vanish. Otherwise multiplication by the uniform hash makes the second effective form uniform, independent of the first, and the two evaluation points are independent. The direct enumeration matched this calculation exactly.

For all 256 subsets of the eight signed clauses on one triple and all eight targets, the four-element field has 256 blind cases of zero conditioning mass. Both larger fields have none and each has 1024 genuine satisfying targets counted with their formulas. The largest absolute full gap on genuine targets at $`q=1024`$ is about 0.042492.

For four variables retain the seven signs per scope satisfied by the word with just variable one true. For many solutions use the four positive clauses alone. For no solution add the remaining sign on the first scope to the unique case. The table uses $`q=1024`$, ordinary draws and signed mean changes rounded to nine decimals. Among true labels it reports the largest absolute full gap, using the little-endian assignment integer. For the impossible formula it instead reports a **spurious** label. The scoring circuit never gets that integer.

| Solutions | Label | Full | Omit first | Omit cost | SAT predicate |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0.004493282 | 0.006149102 | −0.002104549 | −0.000428015 |
| 11 | 15 | 0.006200982 | −0.004893577 | 0.011495920 | 0.012420953 |
| 0 | 15 | 0.006852286 | −0.006778733 | 0.011495920 | 0.011495920 |

Omitting the last phase, both phases or dephasing gives zero gap in every case. Absolute-path short XORs hit on 26,251, 65,391 and zero of 65,536 paths respectively, versus ordinary single-word rates $`1/16,11/16,0`$. All 4096 two-bit affine test tables have the predicted signed frequency histogram. The [coset sampler](../experiments/sector_sampling_of_the_two_phase_public_return.py) at `992cc8abd` matches every full terminal probability on the 625 four-bit form tables, of ranks zero to three. A two-bit tape census gives probabilities $`5/8,1/8,1/8,1/8`$ and signed mean $`3/1024`$ for accepting a nonzero output.

### A growing same-formula comparison

On the [fixed prime matrix](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md) with $h$ source variables, $`n=1081\binom{h}{3}+3`$ and $`J\le2^h`$. Thus even reading and checking the entire output word succeeds with exponentially small probability for large $h$. This includes the easy case of seven forbidden patterns per source scope and the case with every source clause inactive.

[The original-size check](../experiments/check_the_two_phase_return_on_the_fixed_prime_matrix.py) at `794dfc311` uses all 790,083 clauses and 4327 sites of each of three scrambled inputs with identical signed pair counts. Use the same ordinary address on each at $`q=2^{72}`$, with zero slopes, seventeen point-form pairs $`(1,1)`$, then the order-three element 3210600187528640721213 with forms 5 and 4, final point and form one and this same element as hash. There are eight Fourier coefficients of total absolute value $`5/2`$. Compute the original cost at each of those eight words. These are **single-address probabilities**, with no conditioning.

| Genuine words | Full times $N$ | Omit first times $N$ | Each other control times $N$ |
|---:|---:|---:|---:|
| 1 | 4 | 4 | 1 |
| 16 | $`17/4`$ | $`17/4`$ | 1 |
| 0 | $`1/4`$ | $`1/4`$ | 1 |

The incumbent recovers the four-variable quotient from the clauses and tries all sixteen settings. Its growing version directly assigns the sole allowed pattern per covered scope, checks agreement, fills unconstrained bits and verifies. It passes both positive controls and detects the added exclusion. For each public mark, from the verified raw word use the [split on the actual print](pinning-linear-sized-records-before-the-first-public-pair.md#producing-both-addresses) and check [both endpoints](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) against the same forced input, public shift and matrix. Charge construction, expansion and both verifier calls, polynomial at fixed order. The mark is independent of source satisfiability. At this size the executable tests actual compressed rows of both marks at $`2^{38}`$, and full-length acceptance uses the split theorem. On a separate shortened control four explicit calls on 3,144,952 address bits give costs 270,336 and 306,240 or 306,242 below 393,119.

For replay run the three linked Python files from the archive at `992cc8abd`, passing `--shorter` to the original-size check. Build the Lean imports in the order `ShortParityBoundary`, `FiniteAffineProjectionFourier`, `HiddenColorParityQueries`, `DistantStarAffineMarginal` and `TwoPhaseAffineReturn` under Lean 4.19 with `--trust=0`. Only the three standard axioms occur.

The return test fails the required all-YES comparison. The output sampler still permits classical processing that solves some instances from the formula. An efficient public score for every YES, and the project implication under $`P=\mathrm{BQP}`$, remain open.
