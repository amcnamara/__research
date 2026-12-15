# The geometric mean of two late query weights with advice

A [coherent reader](a-weak-late-answer-after-skipped-queries-recombine.md) can drive one conditional query weight arbitrarily close to zero by paying more on the other sign. The geometric mean still has a lower bound after arbitrary preprocessing, with no upper limit on the larger conditional weight. The argument uses different data with the same sign to amplify a single weak answer, then cancels all changes to inner products within each sign before rescaling.

## Statement

Use the [balanced decision law and signed adversary](the-information-price-of-a-weak-late-answer-at-expected-cost.md#inputs-and-comparisons) with scale $A$. There are $r$ independent instances. The preprocessor sees the full file $X$ and retains a state $M$. A fresh uniform position is requested, and the reader gets this one state and bit-oracle access to the entire original file. No further messages are supplied. Initial information $`I=I(X:M)`$ is in bits and includes all records and any accessible part of prior entanglement. The ordinary bounds are $b$ bits for $b$ retained qubits or $`2b`$ for $b$ transmitted qubits with independent entanglement.

At every invocation count the squared norm of the component using the oracle. It can interfere later with the component that skipped. Let $`L_+,L_-`$ be the conditional mean total weights given the requested sign, and set $`G=\sqrt{L_+L_-}`$. Take the gap $`\beta\gt0`$ between the conditional probabilities of answering positive on the two signs. This asks only for mean success $`(1+\beta)/2`$ over the file, request and reader. Then

```math
G\le 2^{-23}\beta^2 A\quad\Longrightarrow\quad
\frac Ir\ge\frac{\beta^2}{132}. \qquad (1)
```

In particular $`I=o(r\beta^2)`$ implies $`G=\Omega(\beta^2 A)`$. The [previous average bound](a-weak-late-answer-after-skipped-queries-recombine.md#what-two-different-costs-can-hide) gives the sharp entropy rate when **both** weights are small. Its stronger geometric constant for input-independent memory uses a common starting overlap of one. This overlap can change with advice. Here we recover the order with an explicit, unoptimized constant. The [controlled upper bound](a-weak-late-answer-after-skipped-queries-recombine.md#what-two-different-costs-can-hide) shows sharpness in order at small bias on an optimal ordinary adversary law.

Use finite readers throughout, with any number of slots, purified as in the previous model. A convergent limit of such performances obeys the continuous consequence

```math
\beta^2\le 132 I/r+2^{23}G/A . \qquad (2)
```

In particular a measured process that halts almost surely can first be stopped with a fair answer at a finite processing bound. Equation (2) follows directly from the two alternatives in (1), also after reversing the reported signs.

### Prior comparisons

We use [Belovs and Yolcu, version one, Theorems 7.4 and 7.5](https://arxiv.org/pdf/2301.02003v1#page=25) for the history identity and conversion. Their [Claim 7.12, equation (7.13)](https://arxiv.org/pdf/2301.02003v1#page=31) already gives a geometric tradeoff for changing a specified overlap between **two labels**. One sign here can contain many inputs and many initial vectors for the same oracle. On them reciprocal scaling alone can change inner products even when the probability of a correct answer remains fixed. We verify the full Gram identity including those pairs.

[Ben-David and Ebtehaj, version three, Lemma 6.12 and Theorem 7.12](https://arxiv.org/pdf/2610.06835v3#page=53) motivate the use of several independent samples given a common hidden answer. We grant their witness for the two input laws. Simply repeating a fixed file need not amplify the average signed gap. Giving the reader fresh copies of a retained state would also change its information budget. The rearrangement below keeps the line memories in the accounting and requires no copying operation on a supplied quantum state.

## Independent trials from intersecting lines

Set $`k=\lceil32/\beta^2\rceil`$ and $`R=r^k`$. Consider a new lower-bound experiment with $R$ positions indexed by the grid $`[r]^k`$. Each point has an independent uniform sign. At each point supply $k$ independent payloads given that sign, drawn from their prescribed sign law. All point packages are independent. The sign is a function of a payload. This is an auxiliary product distribution for the proof.

Let $B$ be the rectangular cross block of the normalized adversary taking negative to positive. Its norm is one and it carries the negative square-root distribution vector to the positive one. The cross block $`B^{\otimes k}`$ has these same properties on a point package, and a bit difference mask filters only one factor. Thus the point decision has certified scale at least $A$.

For each direction $j$, on every axis line in that direction prepare a fresh original memory from the $j$-th payloads along that line. Each line sees exactly the original file law. Prepare these states independently conditional on the new full file $`X'`$. The line states can be correlated on averaging. Writing $`M'`$ for their union,

```math
I(X':M')\le (Rk/r)I . \qquad (3)
```

Indeed entropy is subadditive on the average state and additive on each conditional product. There are $`R/r`$ lines per direction, each with mutual information $I$ about its own data. This also models independent repetitions of any prior setup, including fresh shared entanglement.

For a uniform point $p$, run one original reader on its line in each direction, asking for position $`p_j`$ on line $j$. They use disjoint memory systems. The different lines have no other point in common, and at their common point they use distinct independent payloads conditional on its sign. For fixed $p$ the outcomes are therefore independent given the sign. Their laws depend on $p$ only through the respective within-line indices $`p_j`$. These indices are themselves independent uniform, even conditional on the requested sign. Consequently after averaging over $p$ the outcomes are independent with the original conditional positive-answer probabilities $`p_+,p_-`$. The construction works also for $`r=1`$ with one separate payload and memory per direction.

Threshold the empirical positive frequency at $`(p_++p_-)/2`$, fixing a tie convention. This threshold is allowed to depend on the laws and original reader. Hoeffding gives each conditional mean error at most

```math
\epsilon=e^{-k\beta^2/2}\le e^{-16}\lt 2^{-22}.
```

The joint reader's conditional mean weights are exactly $`k L_\pm`$. It uses the original slots on each line, with input-independent routing from a line address to the appropriate point and payload. The proof can use an exponentially larger grid and a nonuniform threshold. It produces no efficient way to amplify a supplied single file.

## Cancel the within-sign changes before rescaling

Fix a point request. For each new file use all vectors of a pure-state decomposition of its conditional memory. A label $z$ records the file and the vector. Let $`\xi_z`$ be the unit starting vector, $`\eta_z`$ the terminal pure state with output in two orthogonal summands, and $`q_z`$ the stack of prequery active components. Use $`O_z`$ for one simultaneous query on this direct sum, with slot and address registers. It is self-inverse because we use the bit oracle. Basis changes, the choice of a bypass summand and known sign changes can be placed in the fixed unitaries. The squared norm of $`q_z`$ is the active weight for this execution.

For the Gram matrix $`\mathcal G`$ of a vector family we have

```math
\mathcal G(\xi)-\mathcal G(\eta)=\mathcal G(q)-\mathcal G(Oq). \qquad (4)
```

This telescopes the inner products through the actual computation on any pair of labels. The spectral decomposition is only an analysis tool. All the vectors for a given file and all input files will use the same conversion for this request.

Denote the true sign at the requested point by $`s_z`$. Choose positive real multipliers $`c_+c_-=1`$. Define a new query vector

```math
b_z=c_{s_z}\left(q_z\oplus (O_z q_z)\otimes|s_z\rangle\right).
```

The oracle acts separately on both parts, preserving the sign tag. On opposite labels the second parts are orthogonal, and the coefficient product is one. On equal signs the contributions of the two parts to the difference of Gram entries cancel, since $`O_z^2=I`$. Thus $`\mathcal G(b)-\mathcal G(Ob)`$ agrees with (4) across opposite signs and vanishes within each sign.

The conditional mean of $`\|b_z\|^2`$, restoring the random point and all preparation probabilities, is $`2c_\pm^2 kL_\pm`$. Take $`c_+=(L_-/L_+)^{1/4}`$ and its reciprocal on the negative sign. Both means equal $`2kG`$. If one weight vanishes, the mean can be made arbitrarily small with finite reciprocal choices. The strict slack in the bound below allows that limit.

### Correct the remaining overlap

Write $`\Pi_\pm`$ for the two output projections. Take $`\alpha=1/1024`$ and put

```math
t_z=\sqrt\alpha\,\Pi_{s_z}\eta_z+\alpha^{-1/2}\Pi_{-s_z}\eta_z .
```

For opposite signs each output summand acquires reciprocal factors, so the cross inner product is exactly the original terminal inner product. The mean over labels and requests satisfies

```math
\mathbb E\|t_z\|^2\le\alpha+\epsilon/\alpha\lt5/4096 .
```

Set

```math
a_z=\xi_z\oplus(t_z\otimes|s_z\rangle),\qquad
d_z=(\xi_z\otimes|s_z\rangle)\oplus t_z.
```

Equal signs have the same overlap in both external families. Across the signs the input overlap is the original initial overlap, the output overlap the original terminal overlap. Hence

```math
\mathcal G(a)+\mathcal G(Ob)=\mathcal G(d)+\mathcal G(b). \qquad (5)
```

This is the full identity, including repeats and arbitrary dependencies of memory vectors. In particular a single fixed isometry carries $`a_z\oplus O_z b_z`$ to $`d_z\oplus b_z`$ for every $z$. Map their spans by linearity using equality of all Gram entries, pad the spaces and complete to a unitary. This map can depend on the problem, the probability law and the reader. It does not take the actual file, hidden sign or decomposition label as an extra input.

### Use neither auxiliary input

Choose $`K=1+\lfloor A/256\rfloor`$. Apply the [port conversion](a-weak-late-answer-after-skipped-queries-recombine.md#shortening-a-reader-without-its-auxiliary-input) to (5). The ideal comparison vector has $K$ external positions each containing $`a_z/\sqrt K`$, and one common auxiliary vector $`b_z/\sqrt K`$. For each position in turn query only the auxiliary space and apply the fixed isometry between that position and the auxiliary space. This changes every external component to $`d_z/\sqrt K`$ and returns the auxiliary vector.

Actually spread the one given $`\xi_z`$ coherently across the external positions and start every other register blank, meaning zero amplitude in the additional summands. The first query can be omitted identically on all such inputs. The resulting reader therefore uses at most $`T=K-1\le A/256`$ bit-oracle calls on **every** input and memory state. Its squared distance from the ideal comparison vector remains

```math
\|t_z\|^2+\|b_z\|^2/K .
```

This uses a common unitary for the two executions, including the first query which acts as the identity on the blank start. Under the hypothesis of (1), the mean squared distance is strictly below

```math
\frac5{4096}+2\cdot33\cdot256\cdot2^{-23}\lt\frac1{256},
```

using $`k\le33/\beta^2`$ and $`K\gt A/256`$. The ideal component with the returned memory and its correct tag has norm one. The probability of receiving the correct tag in the actual normalized state is at least one minus twice the distance, by projection and the triangle inequality. Give an arbitrary answer outside the tagged subspace. Cauchy–Schwarz gives success above $`7/8`$, hence correlation above $`3/4`$. All this takes place in a lower-bound comparison with unrestricted file-independent gates. We paid for every auxiliary vector removed from the initial state.

## Information and all four public types

Apply [the capped information inequality (2)](the-quantum-adversary-cost-of-a-late-public-choice.md#one-late-question) on the $R$ point packages with parameters $`\lambda=1/2`$ and auxiliary parameter $`b=16`$. This use of $b$ is independent of the preceding family of query vectors. We have

```math
z=\tfrac12(1+16/A)^{2T}\le \tfrac12 e^{1/8}\le4/7,
\qquad
\ln(\cosh z+\sinh z/16)\le z^2/2+z/16 .
```

The bound on the logarithm uses $`\ln\cosh z\le z^2/2`$ and $`\tanh z\le z`$. Thus

```math
\frac{\ln2}R I(X':M')\ge3/8-z^2/2-z/16\gt\frac{7}{40}\gt\frac{\ln2}4.
```

Combining with (3) gives $`I/r\ge 1/(4k)\ge\beta^2/132`$. The numerical constants merely exhibit the implication (1).

On the [signed tripartite shifts](a-weak-late-answer-after-skipped-queries-recombine.md#the-public-signs), a request fixes its history and the two trials differ by the branch pin. Both signs have a genuine extension on the corresponding positive arm. A probe to a public absolute clause position is a constant or a bit or complement of a single history. The whole file may be queried in superposition, including other histories. The adversary witness for two prescribed arms uses cross blocks in the direction of change and identity on unchanged arms. Thus the growing one-arm law with $`A=\Omega(m^{1/3})`$ gives a forced geometric bound $`\Omega(\beta^2m^{1/3})`$ at $`I=o(r\beta^2)`$. The statement prices the information retained before the request and the active weight of all calls after it. There is no upper limit on the invocation count for the original reader. The capped count belongs to the comparison reader.

For the independent uniform mixture of all four types, let $`p_u`$ be the mean probability of a fixed returned bit given type $u$, and $`L_u`$ its corresponding conditional weight. For any two distinct types we have

```math
(p_u-p_v)^2\le264 I/r+ 2^{23}\sqrt{L_u L_v}/A . \qquad (6)
```

Reveal in the analysis the set $J$ of positions of those two types and all data outside it. For each revelation apply (2) to the conditional product with a uniform request in $J$. Probes to other positions are fixed and may be simulated at zero cost. Average the inequalities under the distribution of revelations weighted by $`2|J|/r`$. This is normalized since $`\mathbb E|J|=r/2`$. The weighted mean conditional gap is the actual difference $`p_u-p_v`$, and the two averaged conditional weights are at most the original conditional weights. Jensen on the left and Cauchy–Schwarz on the right give (6), using the information chain rule for the revealed data as in the [four-duration argument](the-information-price-of-a-weak-late-answer-at-expected-cost.md#both-forced-signs-and-all-four-durations). Empty sets contribute zero.

At gap $`\beta`$ between forced signs, a dead or flexible type has gap at least $`\beta/2`$ from one of them. That pair also has geometric cost $`\Omega(\beta^2 A)`$ at small information. This does not fix which sign is expensive. A reader can still [make either sign cheap](a-weak-late-answer-after-skipped-queries-recombine.md#why-the-four-separate-conclusions-fail). The restricted query model admits ordinary full scans and leaves unrestricted SAT, including the conditional objective with $`P=\mathrm{BQP}`$, open.

## Tests

The [signed replay](../experiments/check_two_asymmetric_signs_on_recombined_public_queries.py) and [Gram construction](../experiments/two_asymmetric_signs_with_one_retained_state.py) use the original $`64`$ pairs on $`343`$ names with $`128`$ verified words. These are tests of the transformations. They do not instantiate the large product for the asymptotic proof.

* On the eight-point binary cube enumerate all $`256`$ sign vectors and all requests. Given either sign the three pairs consisting of the direction coordinate and the adjacent point's sign have all $`64`$ joint settings equally often. As a probability control, report correctly if the coordinate is zero or the neighbor has the same sign. Majorities along three different directions succeed $`1728`$ times out of $`2048`$. Reusing one view gives $`1536`$.
* On [both orientations of the controlled rotation](a-weak-late-answer-after-skipped-queries-recombine.md#why-the-four-separate-conclusions-fail), take $`128`$ rounds and $`\beta=0.2`$. Advise by rotating the initial qubit backwards by half a step on only the cheap sign. Its mean falls from about $`0.000633515`$ to $`0.000316758`$. The other stays at about $`6.943992`$. Information about the full input is about $`3.72\cdot10^{-6}`$ bit, the entropy of the equal mixture of the two pure qubit states. The geometric mean falls from $`0.066326`$ to $`0.046900`$. This finite change does not violate (1).
* In a separate two-round test aim for perfect rotation but start the qubit at angle of magnitude $`10^{-4}`$ or $`3\cdot10^{-4}`$ according to the requested sign, with direction from a physical digit. Apply a ninth controlled phase at a first-arm digit after the rotations. This preserves the final computational-basis probabilities while changing within-sign overlaps. Suppressing the tagged inverse query in (5) leaves maximum discrepancy about $`1.069`$ on equal signs. Suppressing the terminal correction leaves about $`0.0004`$ on opposite signs. The full identity passed at absolute tolerance $`10^{-10}`$. The numerical unitary constructed by a singular value decomposition passed the individual vector equations at tolerance $`10^{-8}`$. Starting both auxiliary parts at zero and using $`4096`$ positions gave minimum correct-tag probabilities above $`0.9926`$ and $`0.9943`$ on the two orientations. This is a conversion stress test with many ports. The small example does not satisfy the small-geometric-cost hypothesis allowing few ports.

[Lean 4.19](../lean/TwoLateSignCosts.lean) checks (5) entrywise over a commutative ring given the stated overlaps, the reciprocal-factor identity, the blank-start budget and the numerical information transfer. The five declarations pass at trust zero with at most `propext`, `Classical.choice` and `Quot.sound`. The distributional construction, unitary realization and information argument are mathematical.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_two_asymmetric_signs_on_recombined_public_queries.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/TwoLateSignCosts.lean
```
