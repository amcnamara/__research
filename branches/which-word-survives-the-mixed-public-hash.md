# Which word survives the mixed public hash?

December 15, 2026. Family 947. Consider the [mixed signed law](one-total-width-for-mixed-signed-witnesses.md) which makes a singleton and forces a public answer with probability of order $`1/n`$ on every satisfiable proper source. That guarantee treats **some witness**. It can give exponentially less exposure than a uniform draw to **one particular witness**, even conditioned on forcing.

Use $`f\ge1`$ bits and $`k\ge1`$ trits. Write

```math
 X=2^f,\qquad Y=3^k,\qquad n=f+3k,\qquad
 M=X+Y-1 .
```

The grid consists of pairs $`(x,y)`$. For a center $`e=(u,v)`$, let the satisfying set be the cross

```math
 S_e=\{(x,y): x=u \text{ or } y=v\}.
```

Thus there are $M$ old words. Let $F$ denote the event that the current bucket is nonempty and all surviving words give the same answer to the current mask, and let $C$ denote the event that the center survives. For **every** center, with $`Q=2^{\lceil\log_2(2n+5)\rceil}`$, the mixed law satisfies

```math
 \frac1{32QXY}\le\Pr[C\cap F]\le\frac{360}{QXY},
 \qquad
 \Pr[C\mid F]=\Theta(1/(XY)).
 \qquad (1)
```

This is of order $`1/M^2`$ conditionally on balanced grids, for instance $`f=\lceil k\log_2 3\rceil`$. The [old joint binary law](one-witness-from-the-average-over-forced-histories.md#one-activated-input) on those same signed formulas instead has $`\Pr[C\mid F]=\Theta(1/M)`$. The comparisons are about the retention law. The source clauses themselves allow recovery of the old center in deterministic polynomial time.

Grant [Addanki, McGregor and Musco, version one, Theorem 2](https://arxiv.org/pdf/2207.02817v1#page=3) on approximately uniform edge sampling by nonadaptive bipartite independent set queries. It uses the answers to those queries. The filter in (1) sees the grid and assignments of names and signs, with **no answers** to existence queries or other information about the center. The separate public reader is allowed to inspect the entire activation. Searches included designated-edge sampling, witness finding by subset queries and oblivious isolation.

## The signed input and the reader

Start with $k$ disjoint consecutive exactly-one triples in specified Boolean polarities, then $f$ binary names. The trit is the index of the unique true signed literal. On each pair of a bit position $i$ and a trit position $j$, require

```math
 (x_i=u_i)\ \lor\ (y_j=v_j).
```

These are two Boolean literals, the second one the chosen indicator in the triple. Pad on the next cyclic position in that triple, with both signs. The result has $`5k+2fk`$ proper clauses. If some bit differs from its center bit, all trits must be at their center positions. Conversely both arms satisfy every clause. The original five exclusions per triple give the same unique translating mask at every center. Uniqueness follows also because a three-point set cannot be invariant under a nonzero translation of order two. The two-clause padding supports never specify a new group.

Recover the clauses from the initial old-name slots in the two public trial arrays. Require agreement with a regenerated print, including the activated gates, all prefix pins, both answer offsets and inactive defaults. Check the five excluded patterns on the consecutive triple supports. The two padding clauses on each remaining support have one common bit polarity and one common trit literal. Reading these across all pairs determines $u$ and $v$. Regenerate the whole formula and verify its center. This is a polynomial recognition and reconstruction procedure whose input is the number of original names and the two signed arrays. The claim here is for the specified clause template.

To read a mixed history, reject invalid digits as dead. On a split into binary and ternary widths, test the fixed trit vector $v$ against the latter rows. If consistent and binary elimination succeeds, return that arm's pair. Also try the fixed bit string $u$ with ternary elimination. Run through every split of the total width. Reconstruct the actual original word, check it and return the parity of the **masked** tag, with the recorded polarity. If no split works the bucket is dead. This works at every width even though the local product-table reader need not recognize a cross. A direct old center and a feasible completion at the supplied history are distinct outputs.

## A hull bound for growing buckets

Use the [binary power tags](two-labels-per-axis-on-a-hidden-affine-graph.md#the-fresh-score-and-the-matching-sampler) of the original Boolean words, whose first bit is one. The first $`2t`$ independence bound means that every nonempty sum of at most $`2t`$ distinct tags is nonzero, with $`t=\max(3,\lceil\log_2(n+1)\rceil^2-1)`$. Indeed a vanishing sum would make the constant and odd power sums zero, then all intervening powers by squaring, contradicting the Vandermonde matrix. This includes a possible zero word.

At occupancy $s$ the probability of forcing on a fresh uniform binary mask is the reciprocal of the affine tag hull size, zero for the empty bucket. The extra shift merely exchanges the two forced signs. For every $`s\ge1`$, the hull contains all singleton and all triple sums. They are distinct since a collision would cancel into a dependency of at most six tags. Thus

```math
 |A|\ge s+\binom s3\ge s^3/12 .
 \qquad (2)
```

For the last inequality, after clearing denominators the surplus is $`s((s-3)^2+7)`$. We do not assume full tag independence at high occupancy. In particular the checks below encounter actual dependencies.

## A sharp charge for a blind union of rectangles

Suppose a history selects at most $r$ rectangles, possibly correlated. Their joint distribution is fixed over all translations $e$ for this grid and these signed groups. Retain the union intersected with the source, then draw a fresh uniform power-tag parity. For this comparison the sets in the rectangles can be arbitrary. Write $`\Pr_e`$ for probabilities at the particular center $e$. Then

```math
 \frac1{XY}\sum_e\Pr_e[C\cap F]\le\frac r{XY}.
 \qquad (3)
```

Fix the rectangles. A nonempty rectangle with side sizes $a$ and $b$ covers $`ab`$ possible centers. For each of those, the bucket has $`s\ge a+b-1`$ words, by taking both arms within this rectangle alone. Hence $`|A|\ge ab`$. For $`s=1,2`$ use $`ab\le s`$. For $`s\ge3`$ use

```math
 4ab\le(s+1)^2,\qquad
 12\left(s+\binom s3-(s+1)^2/4\right)=(s-1)(2s-1)(s-3)\ge0.
```

Thus each rectangle contributes at most one to the sum of joint probabilities before division by the grid size. Overlap is harmless by a union bound. Average over the chosen family. This proves (3) without a restriction on correlations, ranks or row lengths.

For $`1\le r\le\min(X,Y)`$, take a matching of $r$ fixed cells and translate it by one uniform vector on each side. The rectangles are those individual cells. Every center is selected with probability $`r/(XY)`$. When selected, no other matched cell is on either of its arms. The bucket is a singleton. This attains (3) simultaneously for every center. It alone can have very small force probability since the chance of even hitting the cross is at most $`rM/(XY)`$.

### Conditioning needs its own denominator

If $`\Pr_e[F]\ge p\gt0`$ for every translated cross, some center satisfies

```math
 \Pr_e[C\mid F]\le r/(pXY).
```

This rules out a uniform inverse-count lower guarantee on balanced grids when $r$ and $`1/p`$ are polynomial in $n$. It does not say every center has such small probability for an arbitrarily biased filter.

At $`p=\Omega(1/Q)`$ the upper order $`Qr/(XY)`$ for the worst center is attainable on the same balanced family when $`k+2\le r\le\mathrm{poly}(n)`$. With probability one half use the mixed law, which uses at most $`k+2`$ rectangles, and otherwise the translated matching. For a bounded fair tape sample the binary translation exactly and use independent even-length trit digits with an invalid symbol as for the mixed law, choosing the length so validity has probability at least $`3/4`$. The matching arm then gives a joint probability at least $`3r/(8XY)`$ after mixing. The total force probability remains of order $`1/Q`$ because the matching arm adds at most $`rM/(2XY)`$. The lower assumption on $r$ leaves room for the whole mixed arm and the polynomial upper bound ensures the matching fits for large parameters. A translated matching has a polynomial description and can be tested by a disjunction of its cell equalities. This mixture is a second filter for the sharpness comparison.

## The exact order for the nested mixed law

For (1) return to the unmodified [total width](one-total-width-for-mixed-signed-witnesses.md#a-sum-of-two-prefix-lengths). Conditional on valid digits, let $`H_2(x),H_3(y)`$ be the two lengths of leading zero evaluations. Put $`J=k+1`$ and $`c_j=\lfloor\log_2(3^j)\rfloor`$. Width $R$ is uniform from zero through $`Q-1`$. A pair survives exactly when

```math
 H_2(x)+c_{H_3(y)}\ge R .
```

The filter and both row lists are fixed in distribution over every translated center.

### Lower bound

Require $`R=f+c_k`$, $`H_2(u)=f`$, $`H_3(v)=k`$. Both lists have the needed extra row. The two height conditions have joint probability $`(1/(2X))(2/(3Y))=1/(3XY)`$ given validity. On this event the first $f$ rows of binary coefficients restricted to the binary positions and the first $k$ rows of ternary coefficients are still independent uniform square matrices. The constants absorbed the specified values. Ask that each be invertible.

For field order $p$ and dimension $d$ this costs probability $`\prod_{i=1}^d(1-p^{-i})`$ by exposing independent columns. The binary probability is at least one quarter by separating the first factor and subtracting the remaining geometric tail from one. The ternary probability is at least one half by the same tail bound starting at one. On the arm with $`y=v`$ we require the first $f$ binary equations. On the arm with $`x=u`$ we require the first $k$ trit equations because the levels $`c_j`$ strictly increase. Only the center remains. Validity costs at most one quarter of the trials, giving $`1/(32QXY)`$ after including the width.

### Upper bound

At width $R$ try splits $`(i,j)`$ with $`i=\max(0,R-c_j)`$. Stop at the first split with $`i=0`$, if any, as all later rectangles lie inside it. Across all widths each pair with positive $i$ occurs at most once. Each pair with zero $i$ occurs at most twice because $`c_j-c_{j-1}\in\{1,2\}`$, and the initial case occurs just once.

For the center to survive through a particular split costs probability $`2^{-i}3^{-j}`$. Given survival the occupancy is at least

```math
 \max(1,a_i,b_j),\qquad a_i=X2^{-i},\qquad b_j=Y3^{-j}.
```

Each arm contains the relevant affine solution set through the designated point, so this bound holds even when the row rank drops. By (2), a union bound over the splits gives

```math
 \Pr[C\cap F]\le\frac{24}{QXY}
 \sum_{i,j\ge0}\frac{a_i b_j}{\max(1,a_i,b_j)^3}.
```

The summand is at most $`D(a_i)D(b_j)`$ where $`D(a)=a/\max(1,a)^{3/2}`$. At field order $p$ and dimension $d$, summing $`D(p^{d-i})`$ over nonnegative $i$ costs at most

```math
 \frac{1}{1-p^{-1}}+\frac{1}{\sqrt p-1}.
```

This is less than five at two and less than three at three. This proves the joint upper bound of (1). Dividing by the [proved full force bounds](one-total-width-for-mixed-signed-witnesses.md#the-last-surviving-trit-level) between $`1/(1536Q)`$ and $`36/Q`$ proves the conditional assertion.

## Why the old joint binary hash differs

Use the old random affine binary list on all $n$ Boolean positions with its original width law, writing $`q=2^{\lceil\log_2(n+2)\rceil}`$. Width $`i=\lceil\log_2(2M)\rceil`$ is available, with probability at least $`1/(2q)`$. At that width the center survives with probability at least $`1/(4M)`$. Conditional on this, every other word individually survives with probability $`2^{-i}`$. A union bound leaves probability at least one half that the center is alone.

For the upper bound, whenever the center survives, the arm with $`y=v`$ still contains at least $`X2^{-i}`$ words by binary rank, including for a joint row touching all positions. Each width costs at most $`5/q`$. Thus (2) bounds the joint probability by

```math
 \frac{60}{qX}\sum_{i\ge0}\frac{a_i}{\max(1,a_i)^3}
 \lt \frac{300}{qX}.
```

Use $`X=\Theta(M)`$ on the chosen balanced grids and the [original force probability](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced) of order $`1/q`$. This proves the inverse-count conditional comparison. It gives no general algorithm for reading the joint binary restrictions on trits.

## Finite counts without assuming full tag rank

For the mixed law the [counter](../experiments/a_center_in_a_signed_cross_of_solutions.py) first works conditional on valid digits. The unconditioned force probability includes a factor $`(1-2^{-w})^{(k+1)^2}`$ at the printed digit length $w$. This factor cancels in the center probability conditional on force.

Expose $`H_2(u)=h`$ and $`H_3(v)=l`$ with their truncated geometric laws. At fixed width $R$ the arm with fixed trits uses $`i=\max(0,R-c_l)`$ rows. The arm with fixed bits uses the smallest $j$ with $`h+c_j\ge R`$, or is empty if no such $j$ exists. Translate the variables so the center is zero. The two systems have zero right sides exactly when the center survives. Otherwise each existing system has a nonzero right side. The matrices remain uniform and independent given the heights.

For a field of order $p$, dimension $d$ and current rank $a$, of the next rows $`p^a`$ preserve rank and $`p^d-p^a`$ raise it. At length $b$ and rank $a$ a particular nonzero right side is in the image with probability

```math
 (p^a-1)/(p^b-1)
```

by invariance under invertible changes of output basis. A consistent system has $`p^{d-a}`$ words. Multiply the two count distributions, subtract one from the sum of occupancies when the center survives, and accumulate over the heights and widths. This gives exact integer weights by occupancy and center status.

For $`1\le s\le 2t`$ use force $`2^{1-s}`$ exactly. At larger $s$ use lower bound zero and upper bound $`2^{1-2t}`$. Divide opposite endpoints for the conditional bounds. The table shows rounded probabilities except for the indicated enclosure. Counts refer to the original satisfying set. The exposure column refers to center **presence** given forcing, including multiword buckets.

| Bits | Trits | Count | Force including invalid draws | Center exposure | Exposure times count |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 4 | 0.086457 | 0.334778 | 1.33911 |
| 2 | 1 | 6 | 0.084108 | 0.166501 | 0.999008 |
| 4 | 2 | 24 | 0.047357 | 0.00899031 | 0.215767 |
| 8 | 5 | 498 | 0.023524 | 0.0000204342 | 0.0101762 |
| 16 | 10 | 124584 | 0.012030 | $`3.27414\cdot10^{-10}`$ | 0.0000407905 |
| 24 | 15 | 31126122 | 0.005272 | $`(5.2631,5.2632)\cdot10^{-15}`$ | $`\lt1/6000000`$ |

On the first grid center exposure is $`12268385481/36646374313\gt1/4`$. On the second it is $`13226521268110863/79437919761763759\lt1/6`$. The smallest grid by itself would give the wrong direction.

## Verification and limits

```sh
python3 experiments/the_center_survival_price_in_a_mixed_hash.py
```

[The replay](../experiments/the_center_survival_price_in_a_mixed_hash.py) checks the rank recurrence on $20195$ matrix and right-side pairs and reproduces the smallest grid histogram by $1990656$ weighted height cases across all six centers. All $5565$ one- or two-rectangle families on the four-by-three grid meet (3), and the translated matchings of sizes one through three attain it. Actual power ranks for $`4,24,90,498`$ old words were $`4,24,83,437`$ respectively.

For two signed encodings and six translations, the two public layouts gave $960$ completion comparisons covering both shifts and both trial bits. The four original names gave $1244$ public names and $4471$ active clauses in the mixed body, $635$ names and $2238$ active clauses in the joint binary one. In both cases the test selected a history isolating the center to check the marked readings separately from their probabilities under random histories. The signed arrays use exact inactive defaults. No large matrix was printed.

On an eight-name input with $5911$ public names and $21830$ active clauses, direct inspection gives old word $185$. A width-one history rejects that word on both trials. Its five survivors are $`121,140,164,188,249`$. Reading the two arms returns $121$ and gives answers zero and one under opposite shifts. This illustrates why physical exposure, verified completion under the supplied history and finding a designated old word from its visible formula are different tasks.

[MixedCrossReach](../lean/MixedCrossReach.lean) proves injectivity and the count of singleton and triple sums given short independence, the cubic estimate and the real rectangle bound for $`s\ge3`$. Lean 4.19, trust zero, standard axioms. The power-tag property, distributional estimates and public decoding are mathematical arguments. There is no lower bound for a filter that learns the center from the clauses, no assertion of uniformity for other witnesses, and no unrestricted SAT reader.
