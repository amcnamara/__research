# The entropy of arbitrary pairs of reached SAT syndromes

On the [affine-sampled regular print](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md) at **any fixed order**, even independently chosen short representatives cannot put the normalized comparison at sublinear entropy deficit. Write

```math
 \mathcal R=\{Mx:|x|\le t\},\qquad
 I_\sigma=\mathcal R\cap(\mathcal R+\sigma),\qquad t=N/8.
```

Here $M$ is the explicit square matrix of size $N$ and $`\sigma`$ is its public normalized SAT target. At fixed order $d$ there is a constant $`\gamma_d>0`$ such that, for all sufficiently large instances,

```math
 |I_\sigma| \le 2^{-\gamma_d N}|\mathcal R|.
```

On satisfiable instances the intersection is large in absolute terms. At the one-percent setting of e2fa3010, $d=20$, the limiting deficit per position lies between 0.0002650981 and 0.0003694404. This bound applies to all accumulation points.

The [earlier upper bound](spreading-a-forced-sat-comparison-over-reached-syndromes.md#optimality-for-shifts-keeping-every-lift-short) required each physical shift to work for **every** real selection. Here either representative may depend on the other, on the address, or on an unbounded computation. Only the public difference $`\sigma`$ is fixed. The maximum entropy of **addresses** participating in such pairs is $`\log_2|I_\sigma|`$ if the intersection is nonempty. Arbitrary nonuniform or coherent choices cannot increase the min-entropy beyond log support. A uniform distribution on all these addresses reaches the bound information-theoretically. Choosing one orientation of each distinct pair costs one further bit when $`\sigma\ne0`$. This gives neither an efficient preparation algorithm nor a lower bound on algorithms using other comparisons.

## The quotient and the two-ball calculation

The ordinary Hamming intersection already has exponential decay with center distance by [Kim, Liu and Tran, Theorem 1.1 and Lemma 4.2](https://arxiv.org/pdf/2112.11274#page=12). We use the direct binary count to obtain the exponent and to handle the many representatives in the printed matrix.

In each five-column group of the [regular compiler](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#filling-missing-incidences) the two free columns coincide. Replace them by one column with the parity of their values. Conversely lift a reduced word by putting zero on the second column. This preserves the syndrome and never increases weight in either direction. For $G$ such groups use the reduced length $n=N-G$, the reduced matrix $M'$ and residual nullity $b$. This eliminates **all** $G$ large multiplicity factors exactly. The dimension $b$ still counts every unmarked short direction left over. In the affine-sampled print,

```math
 b\le L^d+2.
```

Indeed, at syndrome zero a tensor on $L$ labels specifies the dense word, both cores, all running bits and all triple layers. The taps vanish, and only the period-three circulant solutions can contribute up to two further bits. Every nonempty affine fiber of $M'$ then has exactly $2^b$ words.

Write $D$ for the minimum reduced weight solving $`M'z=\sigma`$, with value infinity if inconsistent. It equals the minimum physical weight. For any $z$ of weight $j$ let $J(n,t,j)$ count the words $a$ with both $a$ and $a+z$ of weight at most $t$. Each pair of reached addresses gives at least one such $a$ for some $z$ of syndrome $`\sigma`$, by summing its **actual** two representatives. Conversely each such $a$ gives a pair. Thus $`I_\sigma`$ is empty exactly when $`D>2t`$. For sufficiency of $`D\le 2t`$, split a minimum support as evenly as possible.

For a fixed difference, choose $i$ positions of its support for $a$, and at most $`t-\max(i,j-i)`$ positions outside it. Hence

```math
 J(n,t,j)=\sum_{i=0}^j\binom ji
       \sum_{s=0}^{t-\max(i,j-i)}\binom{n-j}{s}.
```

An empty inner sum contributes zero. Increasing $j$ by one cannot increase $J$. Hold all other coordinates fixed, with distances $a,b$ to the two truncated centers. A differing coordinate admits the two distance pairs $(a,b+1)$ and $(a+1,b)$. An agreeing coordinate admits $(a,b)$ and $(a+1,b+1)$. If both former options fit then both latter fit, and if one former option fits at least one latter fits. Writing $V(n,t)$ for the size of a radius-$`t`$ ball, we obtain for $`D\le 2t`$

```math
 \frac{J(n,t,D)}{2^b}\le |I_\sigma|\le 2^b J(n,t,D),
 \qquad
 \frac{V(n,t)}{2^b}\le|\mathcal R|\le V(n,t).
```

The lower intersection bound uses one minimizing $z$ and charges the maximum number of collisions under $M'$. The upper charges **all** solutions $z$ including the pad choices. In particular the upper does not assume that an arbitrary normalized lift is a genuine selector.

### Exponential rate with finite errors

Write $`q=t/n<1/2`$, $`\rho=D/n`$, and $h$ for binary entropy. Define

```math
 F(q,\rho)=h(q)-\rho-(1-\rho)
        h\left(\frac{q-\rho/2}{1-\rho}\right).
```

For any $`D\le 2t`$ the loss $`\Delta=\log_2|\mathcal R|-\log_2|I_\sigma|`$ obeys

```math
 nF(q,\rho)-2b-\log_2(n+1)
 \ \le\ \Delta\ \le\space
 nF(q,\rho)+b+3\log_2(n+1).
```

Indeed $J$ is at most $2^D$ times the outside ball of radius $`t-\lceil D/2\rceil`$. For the lower count take just $`i=\lfloor D/2\rfloor`$ and the outermost permitted layer outside the support. The usual binomial mode bounds cost at most one factor $n+1$ on each part. Rounding the outside radius down by half costs at most another factor $n+1$. For an odd distance the outside length $s=n-D$ satisfies $`1\le s\le n-1`$. By concavity and the elementary bound on binary entropy, the change in the exponent is at most $`s h(1/(2s))\le\frac12\log_2(2\mathrm e s)\le\log_2(s+2)\le\log_2(n+1)`$. Here $`(s+2)^2\ge8s`$. The ball $V$ uses the same mode bounds. This proves the stated errors.

For $`0<\rho\le2q`$ strict concavity gives $`F(q,\rho)>0`$. It increases with $`\rho`$ and decreases with $q$. In the interior put $`z=(q-\rho/2)/(1-\rho)\lt q`$. The derivatives are $`-1-\frac12\log_2(z(1-z))>0`$ and $`h'(q)-h'(z)<0`$ respectively. This is the [earlier chain-corruption exponent](the-protected-phase-on-uniform-reached-syndromes.md), here evaluated on the minimum **normalized** shift.

## Every normalized difference costs linearly many positions

Keep the precise [fixed affine-line encoder](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#deterministic-distance-amplification-by-affine-samples) of e2fa3010. Let $`B=Q^{4d}`$ be the number of dense coordinates before repeated layers, $m$ the number of sampled points, and $k=B^2$ the chain length. The normalized equation forces a nonzero order-$`d`$ tensor $T$. The scalar binary encoder has relative distance $63/128$ or better. The ordinary tensor product therefore gives relative weight at least

```math
 a=(63/128)^d
```

without using any compatibility, absence or marked-bit information. For instance a nonzero column in the first mode activates at least that scalar fraction of the encoded slices. Apply the same argument recursively to each nonzero slice.

Before the last binary functional, the field-valued table $W$ has nonzero density $`p\ge2a`$. For uniformly enumerated origin and direction the $m$ distinct **slots** on the line are pairwise independent. Zero directions are included. The number $X$ of nonzero samples has moments

```math
 \mathbb E X=mp,\qquad
 \mathbb E X^2=mp(1+(m-1)p),\qquad
 \Pr[X>0]\ge\frac{mp}{1+(m-1)p}.
```

At any hit the nonzero polynomial in the argument has at most $m-1$ roots and a nonzero symbol is detected by exactly half the final forms. The binary output density is at least

```math
 \left(1-\frac{m-1}{Q}\right)\frac{ma}{1+2(m-1)a}
 \ \ge\ \lambda_d=\frac{63}{64}\frac{ma}{1+2(m-1)a}>0.
```

The zero forms omitted from long chains contribute nothing to this weight. Thus $`D\ge kB\lambda_d`$. This counts genuine normalized solutions, spurious ones, and any arbitrary XOR of two short representatives yielding the normalized target.

For fixed $d$ and the corresponding $m$, $N=kB+O(B^2)$, $G=O(B^2)$ and $`b\le L^d+2=o(N)`$. Hence $n/N$ tends to one, $q$ tends to $1/8$, and any nonempty intersection has

```math
 \liminf \Delta/N\ \ge\ F(1/8,\lambda_d)>0 .
```

The empty case needs no further estimate. On satisfiable instances one genuine lift gives $`D\le kB\eta+O(B^2)`$ where $`\eta=m/2^d`$, so the corresponding upper limit is at most $`F(1/8,\eta)`$. The proof concerns a fixed order as the source size grows. In particular it is consistent with choosing a **different** higher order for a smaller fixed rate of loss.

On the [original cubic print](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md) no line sampler is needed. Use $a=(63/128)^3$, $B=Q^6$, $`D\ge kBa`$, $`kB/N\ge16/17`$, $`n/N\ge679/680`$ and $`b\le L^3+2`$. Then

```math
 \frac{\Delta}{N}
 \ \ge\ \frac{679}{680}F\left(\frac{85}{679},\frac{16}{17}a\right)-\frac1{2048}
 \ >\ 0.081 .
```

The finite allowance follows from $`N\ge4096 B`$, $`B\ge64^6`$, $`L^3\le\sqrt B/64^3`$ and $`\log_2(N+1)\le N/8192`$. This covers nonempty normalized intersections on the growing cubic construction even when free pairs have positive limiting density.

## Deciding whether there is a pair

On ordinary explicit binary matrices and targets, nonempty overlap is in NP by supplying two short words, equivalently one difference of weight at most $2t$. It is NP-hard already on the regular three-check layouts at delay $N/8$ with the nontrivial single protected mark. Here the target is **given**, without a promise that it is reached.

Start from SAT and add a fresh input forced to a prescribed sign. Pad its unit clause with both signs of two fresh variables in all four combinations. Use the [guarded two-mode construction](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#protecting-a-designated-answer) with this input as the marked bit, guarding these clauses too. In the real mode the two signs can be tested by separate reductions. In the impossible pigeon mode the normalized tables of both marker values exist even when there is no real solution. Their difference ensures a nonzero marked kernel fiber, so the offset cannot be eliminated. On either side of SAT, at least one of the two marked labels is absent. Every homogeneous marked direction activates both labels, hence has printed weight above $2t$. Both reduction outputs meet the protection promise.

* With a satisfying assignment the genuine lift has weight at most $t$, and the two packets in e2fa3010 already give a lower bound of $`2^{N(h(1/8)-\epsilon)}`$ distinct paired addresses.
* Without a satisfying assignment every label is absent. Every normalized solution is nonzero and activates at least one absent label. The [iterated activation and sampling bound](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#every-active-contraction-pays-again) gives binary weight at least $21B/64$, so its full repeated weight exceeds $2t$. The intersection is empty despite consistency of the linear equations.

This yields NP-completeness of the ordinary nonempty-overlap question, and hardness on that promised subfamily. If the target is guaranteed reached, zero and the target already exhibit a pair of addresses. The quantitative loss theorem still applies. The decision reduction does not price the computation of the marked phase on a supplied reachable address.

## Checks and null directions

[Python checker](../experiments/check_paired_reached_syndrome_entropy.py), signed 717f2b7b. Run with Python 3 and NumPy. A signed clean archive also passed the one-caller and affine-sampling suites. Entropy intervals use the [rational logarithm bounds](../experiments/check_majority_on_uniform_reached_regular_syndromes.py).

1. The direct checks covered 114,124 short-word comparisons, plus all 1,020 nonzero field tables and sample counts on a one-dimensional four-element domain. They tested the two moments, the hit and nonroot charges and the exact ball split.
2. At the smallest positive integral delay $N=8,t=1$ use rows encoded by the integers 11, 38, 76, 25, 52, 224, 208 and 131, with least significant column marked. The kernel consists of zero and 201, the latter marked and of weight four. Both zero and 201 as differences give the null shift, retaining all nine addresses. At minimum distance two, 44 of the 256 raw differences gave overlap two and six gave overlap four. The multiplicity factor is necessary even in a regular example.
3. Both signed lifts of the earlier finite cubic and affine controls were tested on all original rows. After removing each independent pair there are eight lifts per target in either file, from one remaining dense choice and four pad choices. The test minimizes over them, toggles all free pairs independently of the target and verifies two explicit representatives on the outer shell. It computes the following enclosures from the finite bounds, without enumerating the large balls.

| Print length | Free pairs | Mark | Minimum normalized weight | Deficit per position |
|---|---|---|---|---|
| 1,130,296 | 1,201 | 0 | 133,264 | 0.086945 to 0.087028 |
| 1,130,296 | 1,201 | 1 | 133,266 | 0.086947 to 0.087030 |
| 3,354,616 | 73,217 | 0 | 117,936 | 0.021691 to 0.021721 |
| 3,354,616 | 73,217 | 1 | 117,938 | 0.021691 to 0.021721 |

The latter finite control uses the complete small-field compressor of 315cd7cb. It is separate from the asymptotic order-20 SAT encoding.

[Lean](../lean/PairedReachedSyndromes.lean), signed 6517d76c. Run `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` on `ShortParityBoundary` and `PairedReachedSyndromes` in order using Lean 4.19.0. The signed replay checked `paired` and the monotone coordinate inequality `oneSite` with `propext` and `Quot.sound`. The support split `spread` and resulting `nonempty` also use `Classical.choice`. The finite cardinalities, analytic exponents and reduction are mathematical arguments.
