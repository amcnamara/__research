# One row of a paired prism address with a public short lift

We use the [order-20 SAT construction](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md) at the one-percent setting. A binary $N$ by $N$ matrix $M$ has exactly three ones in every row and column. Its marked site is protected through $t=N/8$. Write

```math
 \mathcal R=\{Mx:|x|\le t\},\qquad
 I=\mathcal R\cap(\mathcal R+\sigma).
```

The new input includes a **public** short vector $`v_0`$ with $`Mv_0=\sigma\ne0`$. Thus $0$ and $`\sigma`$ are a known pair on every input. The uniform law on $I$ gives one atom per first address of an ordered pair, independent of the number of ways to represent it.

**Result.** A uniform polynomial-time algorithm for either task on this family exists exactly when SAT is in RP for classical algorithms or BQP for quantum algorithms. The output can be a measured classical string.

* Sample within total variation $1/10$ of the uniform law on $I$.
* Sample just the marginal on **one designated original check row**, to the same tolerance.

The family is the image of the polynomial construction below, with its public indexing. One may also provide the ordinary input formula, the default satisfying assignment of the enlarged formula and the complete public construction, including the field indexing used for verification. The full-input guarantee uses this generated layout. The first task gives the second by projection. In the reduction a single row has probability of a one tending to $1/2$ on NO and at most $37/128+o(1)$ on YES. The gap exceeds twice the allowed error. Separately, a polynomial verifier recovers both short representatives on all but an exponentially small fraction of $I$ on **either** side. A single pair with both lifts recovered can certify a YES.

This changes [the earlier transfer](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md#a-decision-transfer-on-the-same-print), which used an empty intersection on NO. Here the direction of the known pair, including its protected answer, is easy to realize on either side. Under the external premise $`\mathsf P=\mathsf{BQP}`$, constructing even the one-row quantum algorithm would imply $`\mathsf P=\mathsf{NP}`$. The existence of such an algorithm remains open.

## Two modes in one regular matrix

Take proper SAT. Introduce a bit $a$. For each clause with literals $u,v,w$ impose $`a\lor u\lor v\lor w`$ using a fresh split bit $c$ and the clauses

```math
 (a\lor u\lor c),\qquad (\neg c\lor v\lor w).
```

At default $a=1$ all old inputs and split bits can be zero. At $a=0$ a solution exists precisely on YES. Add a fresh designated input forced to a prescribed $`\beta`$ by all four two-variable paddings of the corresponding unit, independently of $a$. Apply the [outer pigeon mode](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#protecting-a-designated-answer) to **all** these clauses, including the forcing ones. It gives normalized tensors at either mark in the impossible mode and no extra genuine selection. The public assignment extends using the possible mode and setting each split bit of its guard to satisfy its two clauses. The designated input remains forced for both source answers. Use either $`\beta`$, with no need to infer it from the input.

Keep the original compressed word of length $`B=Q^{80}`$ with $d=20$, $m=649$, and field size chosen as in the parent. The checks cut out the symmetric compatible tensor encoding and read the total on a block. In the normalized syndrome the total is one. Let $A$ be the linear form reading the diagonal at the label $a=1$, obtained by the public left inverse. Its value is the mode on a normalized solution, including a possible spurious one. If $A=0$ the opposite diagonal is one. On NO this label is absent, so any such normalized word costs at least $21B/64$. The mark is the diagonal at value one of the **separate** designated input. Its homogeneous odd differences cost at least the same bound on both YES and NO. The difference of the two impossible-mode tensors supplies a marked kernel word. A genuine selection costs at most $`\eta B`$ where $`\eta=649/2^{20}`$.

Append $w=B/1024$ triples to the dense word, each equal to $(A,A,0)$. The three new linear checks per triple set its first bit to the form, equate its first two bits and pin its third bit to zero. Give each added check right hand side zero, so the new length is $B'=B+3w$ and at most $B'$ checks suffice. Leave the old mark form unchanged. Every new triple sums to zero, including on the normalized fiber.

Use the [exact regular printer](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#recovering-the-entire-one-eighth-delay). For clarity, denote the repetition of a dense coordinate inside a core by $R$, its additional running bits and marker per core by $U$, and the number of five-column groups by $G$. The part of the physical print, before the long chains and the circulant, costs

```math
 D_0=2(RB'+U)+5G=O(B^2).
```

Indeed $U=O(B'^2)$, $R=O(B')$, and $G$ is bounded by the size of the two cores plus the number of triples. The new incidences of the form are included. Use $k=B^2$ layers per triple. Only the $B/Q$ former zero forms are omitted. Add a circulant of length $`kB/Q+7D_0`$, giving

```math
 N=kB'+8D_0,\qquad t=N/8,\qquad
 \frac{kB}{N}\longrightarrow\frac{1024}{1027},\qquad
 \frac{2kw}{N}\longrightarrow \frac{2}{1027}.
```

Each layer consists of three repeated sites. Its first test sums these three sites. The two other rows joining consecutive layers and the endpoint ties give exactly the old multiplicities. Both cores get the normalized target and all extra checks get zero. The matrix is square of both degrees three. An odd kernel direction has weight at least $`(21/64)kB>N/4=2t`$ for large inputs. There are still independent unmarked free pairs. Every normalized lift of weight at most $2t$ has designated answer $`\beta`$, and on NO it also has mode one. All reductions can pad the source by a fixed number of harmless clauses to stay in the proved range.

The public default lift $`v_0`$ uses zero free pairs and pad. Its weight is at most $`2kw+\eta kB+D_0\lt t`$. On YES a mode-zero lift costs at most $`\eta kB+D_0`$. These estimates concern the **whole** word. The construction, including the default lift, is deterministic polynomial in the original input at the fixed order.

## Counting atypical addresses despite multiple representatives

Let $D$ be the smallest weight solving $`Mv=\sigma`$. The physical kernel dimension $`b_0`$ is at most $`G+L^{20}+2=o(N)`$, since an original tensor determines every added coordinate, both cores and the layers, leaving one free bit per group and at most two circulating bits. Thus it suffices for exponential estimates to retain the full physical dimension $N$, including all duplicates.

Put $q=1/8$. For a shift $v$ of weight $`j\le 2t`$ put

```math
 u_j=\frac{t-j/2}{N-j},\qquad
 C_j=j+(N-j)h_2(u_j).
```

The [two-ball estimate](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#the-quotient-and-the-two-ball-calculation) gives $`|I|\ge 2^{C_D-b_0}/(N+1)^3`$, using just one minimum shift. The function $`C_j`$ decreases strictly with $j$. Its derivative in the interior is $`1+\frac12\log_2(u_j(1-u_j))<0`$.

For any particular $v$ consider a product distribution on first representatives $x$. Use independent fair bits on the support of $v$ and independent Bernoulli $`u_j`$ bits elsewhere. Every $x$ with $`|x|,|x+v|\le t`$ has at most $t-j/2$ ones outside the support. Thus **each** such $x$ has mass at least $`2^{-C_j}`$ under this product, including when $`u_j=0`$. Consequently a bad event with product probability at most $`\pi_v`$ contributes at most $`2^{C_j}\pi_v`$ addresses. Over all the at most $`2^{b_0}`$ possible shifts, the fraction of addresses having **any** such representation is at most

```math
 (N+1)^3 2^{2b_0}\max_v 2^{C_{|v|}-C_D}\pi_v .
```

This uses only a change of measure in the proof. It does not draw the target by choosing a representative. The sets for different $v$ can overlap and an address can have many lifts.

Write $p=2/1027$, $`e=(1024/1027)\eta`$, and fix $`\xi=1/50000`$. Given a uniform address in $I$, except with probability $`2^{-\Omega(N)}`$, **every** short pair at that address uses a difference of weight fraction at most

```math
 \begin{cases}
 e+\xi &\text{on YES},\\[0pt]
 p+e+\xi &\text{on NO}.
 \end{cases}
```

Indeed $D/N$ is at most the corresponding limit without $`\xi`$, up to $o(1)$. The loss in $`C_j/N`$ beyond either displayed threshold exceeds $0.00001$ eventually. This follows from the monotone formula, with rational logarithm checks below. On YES all such differences have $A=0$, since $`p>e+\xi`$. On NO all have $A=1$ by protection of the absent label. On both sides the number of **original** nonzero chain positions in the dense vector defining such a difference is at most

```math
 B\left(\eta+\frac{1027}{1024}\xi+o(1)\right).
```

On NO subtract exactly $2kw$ from the physical weight before bounding the original chains. This argument covers spurious normalized words as well as those arising from solutions.

## One original ternary test

Use the $kw$ disjoint within-layer sum checks on the added triples. The first is the designated row. For the first endpoint, the observations are literally the indicated bits of $s=Mx$. They agree at the other endpoint because $`\sigma`$ vanishes on these checks.

For fixed $v$ as above, the product law makes each disjoint row an independent bit with the following probability of one.

* In mode one, the three sites of $v$ read $1,1,0$. The observed bit is fair.
* In mode zero, all three vanish. The probability is
  $`(1-(1-2u_j)^3)/2\le (1-(3/4)^3)/2=37/128`$.

Since $`kw/N\to1/1027`$, for any fixed tolerance the empirical mean concentrates exponentially by the bounded independent sum bound. The address estimate above transfers this to the uniform law on distinct $I$. Thus a single complete draw distinguishes the two cases with exponentially small error before adding any allowed sampling error.

To use one **fixed** row, simultaneously swap the three sites of any two such layers. This permutation $P$ preserves weight, fixes every kernel word pointwise because the copies all agree, and fixes the known shift $`v_0`$. It therefore induces a well-defined involution $`Mx\mapsto MPx`$ of the image. It preserves the short ball image and commutes with translation by $`\sigma`$. Hence it permutes $I$ and exchanges the two observed rows. Row weights and fiber cardinalities need no extra hypothesis. Every row has the same mean, equal to the expected empirical mean. This proves the claimed marginal bounds.

For example, take sufficiently large inputs so the marginal bounds have tolerance at most $1/256$. Even after adding $1/10$ error, the YES mean is below $101/256$ and the NO mean above it, each with margin at least $1/640$. Independent trials give a bounded-error decision by comparing the empirical fraction with that threshold. At smaller sizes one can use fixed padding or enumeration. For the classical direction amplify on each residual formula, choose the next variable to keep a satisfying extension with high probability and check the final assignment literally. This gives RP. Quantum sampling gives the BQP decision directly.

The same designated marginal yields a deterministic equivalence. A deterministic polynomial-time additive $1/10$ estimate implies $`\mathsf P=\mathsf{NP}`$ by the same threshold. Conversely, on this family the query $`D\lt N/1000`$ is in NP and distinguishes YES from NO for large instances. Indeed $`e<1/1000\lt p`$. On YES the retained shifts have $`j/N\le e+\xi<1/1000`$, whence $`1/8-1/1000\lt u_j\le1/8`$. The derivative of $(1-(1-2u)^3)/2$ has absolute value at most three on this interval. Using both tails of the preceding concentration estimate puts the marginal within $3/1000+o(1)$ of $37/128$. Thus under $`\mathsf P=\mathsf{NP}`$ answer the distance query, returning $37/128$ for a short minimum and $1/2$ otherwise. No computation of the exact counting ratio is required.

## Verify both short representatives from one address

Here one can certify the alternative with one-sided error using the full draw. At $s$ and $`s+\sigma`$ separately solve for a representative minimizing the free pairs and the circulant as in the [ordinary incident reader](decoding-all-incident-lines-of-the-affine-syndrome-prism.md#input-and-the-two-decoding-steps). For a hidden short representative $x$ the difference is homogeneous. Its restriction to the original $B$ coordinates is still a valid symmetric tensor encoding. Use just these original chains and one fixed cut. Erase a chain if its fraction of ones in the computed representative is in $`[1/4,3/4]`$, using majority elsewhere. Set omitted bits to zero. Apply [the field list decoder](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md#actual-bits-and-the-rate-gain) to this partially known vector. On each proposal compute $A$, fill **all** the extra triples and lift. Add to the computed representative. Keep the first word of weight at most $t$ whose literal syndrome is the supplied one. Declare failure if no such word is found.

The list decoder guarantees inclusion of the true original direction below a dense cost fraction $`\lambda>0.00070991`$, even using the weaker $`Q\ge64m`$ in the rate. The [independent scalar and exponent audit](fewer-binary-views-of-a-field-syndrome-at-the-paired-prism-threshold.md) permits a smaller list implementation. Here the replay uses all binary forms. Each erasure costs one and each mistake two. The extension by $A$ is uniquely forced. For the true proposal all sites outside the free pairs and pad are then correct. The latter sites were minimized independently. Hence it gives a passing word if the true proposal is needed.

To check the radius fix a difference $v$ within the earlier weight cap, and use its counting product on $x$. Each unflipped original chain has independent bits of mean $`u_j\le1/8`$. Each flipped chain has independent fair bits. At either endpoint, except with probability at most $`2\exp(-k/32)`$ per chain, unflipped ones have weight below $k/4$ and flipped ones fall in the erasure interval. The majority comparison is against the homogeneous difference, so complementing the chain in the computed representative preserves this guarantee. At the second endpoint all flipped chains are complemented together, which also preserves the estimate. No independence assumption on the computed representative is needed.

By independence across chains the probability that more than $`\xi B`$ of these events fail is at most

```math
 2^B(2\exp(-k/32))^{\lceil\xi B\rceil}=2^{-\Omega(N)} .
```

On the remaining event the cost fraction is at most

```math
 \eta+(1027/1024)\xi+2\xi+o(1)<\lambda.
```

A flipped chain is charged once for erasure, and every exceptional chain is charged twice even if its erasure was already charged. Transfer the exceptional bound to addresses by the same counting product. Thus with exponentially high probability both words verify, and **any** returned pair gives the typical mode. On NO a verified mode zero is always impossible. On YES, a $1/10$-accurate draw gives verified mode zero with probability at least $0.9-o(1)$. This uses the mode on the difference of two representatives. Neither representative individually is required to disclose the solution. The designated marked XOR on every verified pair remains $`\beta`$ in both cases.

For the converse to both sampling tasks take $J$ to be the deterministic polynomial-time set of addresses for which both words verify, **allowing both modes**. All loops have polynomial size at fixed order, including if no witness is found. We proved $`J\subseteq I`$ and $`1-|J|/|I|\le 2^{-\Omega(N)}`$ on both sides. Thus for large inputs $J$ is nonempty. Given the corresponding bounded-error SAT decision, use the [uniform generation argument](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md#a-decision-transfer-on-the-same-print) on $J$. It hashes addresses, with deterministic membership and canonical representation. A bounded clock, repetitions and amplified oracle answers achieve variation error at most $1/20$ from uniform on $J$. Project to the requested row if desired. This proves the reverse implication. It does not require efficient recognition of every address in $I$ or say what happens under a rare conditioning.

## Replays

[Forty-site check and rational bounds](../experiments/check_one_row_of_a_paired_syndrome_with_a_known_lift.py), signed e3702bc1. This is a small regular matrix control for the address calculation. Coordinates are zero-based, the first two rows are $(0,1,4)$ and $(2,3,5)$, and the published word uses the first four positions plus position six if $`\beta=1`$. The protected direction uses positions 6 through 17 and a free pair uses 20 and 21. On the second matrix a further direction uses positions 0 through 3 and 18 and 19. The verifier checks both degrees, the full rank and these null directions. The marked distance is 12 against $2t=10$. Both matrices are independent of the mark value.

The checker enumerated all 760,099 short words per matrix, then counted addresses, ordered physical word pairs and addresses attainable through both kinds of difference. The two marked signs use the same physical row. The frequencies are finite observations on these controls.

| Alternative | Mark | Distinct paired addresses | Physical pairs | Both modes | First-row ones |
|---|---|---|---|---|---|
| Absent | 0 | 48,176 | 65,234 | 0 | 30,038 |
| Absent | 1 | 12,272 | 15,404 | 0 | 7,158 |
| Present | 0 | 198,032 | 301,828 | 8,414 | 63,552 |
| Present | 1 | 53,696 | 80,638 | 5,888 | 13,890 |

[Row exchange](../lean/PairedPrismRowSymmetry.lean), signed 56645964. In a fresh directory with Lean 4.19.0 use `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` in order on `ShortParityBoundary`, `PairedReachedSyndromes` and `PairedPrismRowSymmetry`. Both `wellDefined` and `fixedRead` used only `propext` and `Quot.sound` in the signed replay. These lemmas prove the independence from representatives and the pair-preserving involution given the linear map, permutation hypotheses and a section on the image. The layer geometry, probability, sampling and complexity claims are mathematical arguments.

[Public layout and decoder](../experiments/paired_prism_with_a_public_short_syndrome_shift.py) and [full printed checks](../experiments/check_the_public_default_on_two_regular_paired_shifts.py), signed c1f78c01. Run each Python check with Python 3 and NumPy. These larger finite controls use the [shortened two-axis reader](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md#checks-and-limits) over four field symbols. Use all 4,096 sampled bits, eight extra triples and 2,432 layers. Classify each original output coordinate by its bits on the allowed homogeneous generators. The coordinate constraints are pins on the zero type and paths of equalities on the nonzero types, plus the single relation between the three nonzero types when both directions are allowed. The marked direction comes from $`W(x,z)=x_1+zx_0`$ and the mode switch from $`zx_1`$, for $`x=x_0+2x_1`$ as a two-bit index. Retain the switch on the second layout. Use a default dense word from $`zx_1`$ restricted to $x=2$. XOR with the switch gives the other one at $x=3$. Each costs 600 dense ones before the extra triples. The two possible marked directions each use 1,440 original bits, so the marked physical minimum is at least 3,551,040 after including the repeated core sites, above twice either delay.

Split the support of the selected difference evenly with a reproducible shuffle and fill outside to the shell. This supplies **test addresses**, without claiming they are uniform. The entry receives the public layout, field decoder and one syndrome. It checks each returned candidate on every row, then the test scores both returned vectors independently using the printed matrix. It also exchanges the first and last observed rows by swapping the corresponding triples of sites.

| Alternative | Mark | Checks | Known lift | Test shift | Ones in 19,456 observed rows | Returned weights |
|---|---|---|---|---|---|---|
| Present | 1 | 14,068,816 | 1,519,058 | 1,479,602 | 3,970 | 1,757,650 each |
| Present | 0 | 14,068,816 | 1,519,056 | 1,479,600 | 3,990 | 1,757,614 each |
| Absent | 1 | 14,089,976 | 1,519,058 | 1,519,058 | 9,851 | 1,760,299 each |
| Absent | 0 | 14,089,976 | 1,519,056 | 1,519,056 | 9,786 | 1,760,293 each |
