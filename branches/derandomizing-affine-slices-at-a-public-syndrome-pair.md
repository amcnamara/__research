# Derandomizing affine proposals for one verified pair

A uniform address on an affine space of dimension $2t$ can pass both of the prescribed physical checks with probability above $0.46$. The positive construction needs a small set containing the repeated support of a genuine selection. The placement of the space matters.

Here is a converse for the public input. Give a deterministic polynomial list of directions. Suppose a uniform affine proposal with one of these directions hits even the two **reachable** balls with inverse-polynomial probability on every YES. The center and the successful index can be unknown. If every listed direction has rank at least

```math
 2t-\frac{cN}{16(b+1)}
```

for any fixed integer $`c\ge0`$, there is a deterministic polynomial SAT algorithm. Here $b$ is the residual nullity defined below. In fact the proof finds a light normalized word from the directions. The public case at rank $2t$ needs only linear systems, with no guesses of nonzero entries. The converse follows from witness search and the positive construction. This characterizes the difficulty of finding such a list. **No procedure obtaining it on all satisfiable formulas is known here.**

## Which addresses count

Use the [one-percent order-twenty print](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#paying-for-all-physical-positions) with [the two-promise formula and a fresh forced input](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair). Keep $`M,p,\sigma`$ and the indexed dense checks public. No normalized representative is given. Let $I$ contain addresses $s$ such that $s$ and $`s+\sigma`$ each have a physical preimage of weight at most $t=N/8$. Let $J$ require both statuses to be `verified` in [the original field reader](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md#a-decision-transfer-on-the-same-print), using [the two calls](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) at `5ce4818e`. Each affirmative call constructs a word, checks the equations and weight and reads $p$. A default zero has no such force.

The NO case has $`I=\varnothing`$. On YES the conditional fraction of $I$ missed by $J$ is exponentially small. This does not give the unconditional hit probability. In fact [equal fills and missing form information](when-public-prism-shifts-miss-the-paired-address-verifier.md) can keep a proposal inside $I$ and miss $J$. That comparison at `52b62597` uses the point decisions of the actual verifier. Its independent line sources with even one overlooked binary form per residual law give probability at most $`\exp(-\Omega(Q^{39}))`$ of a joint hit, under the stated fixed-cut and independence conditions. The rank argument here prices $I$ itself.

The parameters are $`Q\ge65536`$, $`Q\ge64L`$, $`B=Q^{80}`$, $k=B^2$, $`D\le3000B^2`$ and $N=kB+8D$, with $`8D/(kB)<1/3200`$. Delete one twin from each equal-column pair in the five-column packets, giving $M'$ on $n$ sites. Merge by XOR and extend by zero. These maps preserve every syndrome and cannot increase weight, hence preserve minimum weight at each address. We use [the reduced nullity bound](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#the-quotient-and-the-two-ball-calculation)

```math
 b=\dim\ker M'\le L^{20}+2=O(N^{1/12}).
```

This use of minimum cost does not require preservation of counts or of individual solutions. A solution of $`M'z=\sigma`$ is called normalized. On NO every such solution has at least $21kB/64$ ones by activation of an absent label. On YES a genuine selection has a canonical lift of weight at most $`\eta kB+D`$, where $`\eta=649/2^{20}`$. Solutions can include the period-three pad.

## An information set outside the difference

Let $`A=s_0+V`$ lie in the image of $M'$, $`r=\dim V`$, $`H=(M')^{-1}(V)`$ and $h=r+b$. For each normalized $z$ of weight $`j\le2t`$ write $Z$ for its support and define

```math
 a_z=j-\dim(H\cap\mathbb F_2^Z),\qquad
 u_z=h-j+a_z.
```

The intersection uses vectors supported entirely on $Z$. Thus $`u_z`$ is the rank of the projection of $H$ onto the complement. For a uniform address on $A$,

```math
 \Pr[I]\le
 2^b\sum_{\substack{M'z=\sigma\\ |z|\le2t}}
 \Pr\!\left[\mathop{\mathrm{Bin}}\nolimits(u_z,1/2)\le t-\lceil j/2\rceil\right].
```

Indeed choose a uniform word $x$ in the preimage of $A$. The address is uniform and the conditional distribution at it is uniform on $2^b$ words. At each successful address at least one such word and one $z$ have both $`|x|,|x+z|\le t`$. Their weights sum to $`j+2|x_{\bar Z}|`$. An information set on the complement of $Z$ has $`u_z`$ independent fair bits under the preimage distribution, even at nonzero center. This proves the bound by addition over the possible differences. It grants arbitrary choices of both witnesses and works for a joint affine draw of the two lifts by projecting to its address space.

Let $P$ be **any one** information set of $H$ computed without $z$. Restriction to $P$ is injective on $`H\cap\mathbb F_2^Z`$ and supported on $`P\cap Z`$. Consequently

```math
 |Z\setminus P|\le a_z .
```

Set $`\gamma=\lfloor N/(128(b+1))\rfloor`$ and $`e=2t+\gamma-h`$. If no normalized $z$ in the sum has $`|Z\setminus P|\le e`$, every summand has $`u_z>2t-j+\gamma`$. The fair binomial lower tail gives

```math
 \Pr[I]\le 2^{2b}\exp(-\gamma^2/(2N))
       =\exp(-\Omega(N^{5/6})).
```

This includes negative $e$ and the empty sum. Uniform blind addresses on the image, or any direction with $`h>2t+\gamma`$, therefore fail. At rank $2t$ even changing the center cannot repair extensive misplacement. The argument concerns uniform affine draws. Conditioning, bias or a procedure with many candidate directions requires its own cost analysis.

## Recovering a light normalized solution

Suppose $`h\ge 2t-cN/(16(b+1))`$. Compute $P$ by elimination, reject this direction if $`e<0`$, and otherwise parameterize all normalized solutions. Every coordinate is an affine function of at most $b$ free bits. Regard it as a linear form in those bits and the extra constant one. The preceding bound makes it enough to handle the case that **some** solution has at most $e$ ones off $P$.

Use disjoint systematic sets of decreasing residual rank, as in [Bouyuklieva and Bouyukliev, Sections 2–3](https://www.mdpi.com/2227-7390/9/19/2354). Here the objective is a one-sided budget in an affine fiber. On unprocessed coordinates outside $P$, choose a basis of their forms. For every pattern with at most $c$ ones on that basis, solve the corresponding equations with the constant fixed and take any completion if consistent. Check $`M'z=\sigma`$ and the weight. Remove the basis and continue, trying at most

```math
 1+q,\qquad q=\lfloor e/(c+1)\rfloor
```

bases. Include the empty basis if reached. This search uses $O((1+q)(1+b)^c)$ linear solves for fixed $c$, uniformly on both signs. The subset construction and termination bound are deterministic.

For the hypothetical witness, at least one of these bases contains at most $c$ ones. At that iteration, trying its restriction recovers every value on the still unprocessed coordinates by linearity. Earlier discarded bases together have at most $(b+1)q$ entries. Charge the entire information set, all discarded entries, and the remaining witness weight. We obtain

```math
 |z|\le h+(b+1)q+e
       \le \frac{33N}{128}+\frac{N}{16}
       =\frac{41N}{128}
       <\frac{21kB}{64}.
```

Indeed $`h+e=N/4+\gamma`$, and $`16(b+1)e\le(c+1)N`$ follows from the rank window. The last inequality uses $`8D/(kB)<1/3200`$. [Lean](../lean/PublicPairSystematicSets.lean) checks the first affordable restriction, the transfer of the weight budget assuming agreement on the remainder, and the window arithmetic. The linear algebra and the binomial bound are separate arguments.

One can now use [the greedy descent](from-a-first-verified-public-syndrome-pair-to-an-ordinary-sat-witness.md#greedy-descent) at `be265cdd` and [the implementation](../experiments/extracting_a_selection_from_a_verified_public_syndrome_pair.py) at `0b2e84c0` directly on this normalized lift. Its repeated dense part has weight below $21B/64$. To recall the reason, before the line encoding, at any order down to two, a nonzero rank-one first flattening of a symmetric legal tensor yields a selection. Otherwise two independent columns force at least $3(63/128)/2$ of the first-axis encoded slices to be nonzero, by counting the columns and their sum. Recurse on a nonzero slice of minimum encoded weight. Failure through order two would give the lower bound $`(63/128)(3(63/128)/2)^{19}`$ before amplification and at least $21/64$ after [the affine line bound](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#every-active-contraction-pays-again). Check the resulting selection, construct its [half-chain split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance), and run both physical calls. Alternatively, the weight test alone decides SAT under the list promise, and the usual self-reduction then gives a witness.

Thus a polynomially enumerable list with some uniform affine hit probability at least inverse polynomial on every YES suffices. For sufficiently large inputs that probability exceeds the displayed exponential bound. The finitely many smaller instances admit direct search. The argument also works when a polynomial number of trials adaptively choose centers and directions from the deterministic list, with each address conditionally uniform given the previous trials and that choice. Without a good direction the union bound still applies. A randomized generator of directions with no deterministic list is outside this derandomization. The unrestricted [public-pair decision transfer](verifying-a-public-pair-without-a-supplied-lift.md#clocks-and-the-decision-reduction) remains in force.

## Placing a space of rank exactly twice the budget

Let $C$ be the active repeated coordinates of one genuine selection and $S$ any supplied superset among the nonomitted coordinates with $`|S|\le0.00065B`$. The following procedure uses $S$ alone. For the proof write $v$ for the canonical normalized lift of that selection, zero on the extra pairs and pad. Choose $2t$ physical positions as follows.

* Take both unpadded cores in full, including the running and mark bits.
* Include every layer on $S$.
* Spread the remaining positions as evenly as possible on the other nonomitted chains.

This is possible since the first two steps cost at most $D+0.00065kB$. The other chains number at least $(1-1/Q-0.00065)B$, so even with rounding they receive at most $0.26k$ sites each. No extra packet or pad coordinates are taken. The support of $v$ is entirely included.

The selected columns have full rank. A supported homogeneous word has zero pad and no free packet choices. A nonzero one therefore has a nonzero dense word supported on $S$, since outside chains are only partly included. Its dense part, that of $v$, and their sum are all nonzero encoded tensors. The normalized and homogeneous dense words differ by their tensor total. By [the line distance estimate](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#every-normalized-difference-costs-linearly-many-positions), valid also for nonzero homogeneous tensors, each density is above $0.00044$. Indeed with $`a=(63/128)^{20}`$ the lower bound is

```math
 (1-648/Q)\frac{649a}{1+1296a}.
```

Their weights sum to twice the union weight. The union thus exceeds $0.00066B$, impossible inside $S$.

Draw fair bits independently on these positions, zero elsewhere, to get $x$. Submit $s=Mx$. This is uniform on a space of rank $2t$. Put $`j=|v|`$, $u=2t-j$. For independent $X,Y$ with respective binomial laws on $j,u$ fair bits, both $x$ and $x+v$ have weight at most $t$ when

```math
 Y\le u/2-|X-j/2|.
```

By symmetry and the maximum fair binomial atom bound $`\sqrt{2/u}`$, this event has probability at least

```math
 \frac12-\left(1+\frac{\sqrt j}{2}\right)\sqrt{2/u}>0.463.
```

For the atom bound the central probability at $2a$ is at most $`1/\sqrt{a+1}`$ by induction using ratio $(2a+1)/(2a+2)$, and the next odd maximum is no larger. Moving the cutoff loses at most the shift rounded up times that atom. The average shift is at most $`\sqrt j/2`$ by variance. Here $`j\le\eta kB+D`$, $`399j\lt u`$ and $`u>10^8`$.

To reach $J$, outside an event of probability at most $`2B\exp(-k/32)`$ all full chains have majority gap below $k/4$ by the fair tail estimate. Outside $S$ the majority is zero with gap at least $0.48k$. Adding $v$ preserves absolute gaps and the outside values. At either syndrome the [computed representative](../experiments/decode_a_received_marked_regular_syndrome.py) differs from the desired short lift by a homogeneous word. On repeated chains this only complements whole chains. The [margin sweep](../experiments/decode_affine_prism_by_all_incident_lines.py) at the largest full-chain gap erases exactly $S$ and sees the true homogeneous word elsewhere. Omitted forms are zero. The erasure cost $0.00065$ is below the certified field radius $`\lambda>0.00070991`$. Re-encoding and adding the homogeneous correction restores a passing representative, with the free packet and pad costs minimized. Both statuses therefore verify with probability above $0.46$. The two probability bounds are combined by subtraction without assuming independence.

This proves the converse for deterministic lists if SAT is in P. Use self-reduction to obtain a genuine selection, then set $S=C$. The public input by itself has not supplied such a placement. For comparison a much smaller guess $G$ with $`|C|+|C\triangle G|<\lambda B`$ already suffices via the half-chain split. The rank argument allows a different certificate, a much larger set with a shrinking number of missed positions.

## What ran

* [Exact census](../experiments/check_affine_slice_ranks_for_the_public_pair.py) at `5bfdd7ca`. All 20,224 finite comparisons on eight-site cubic matrices with nullities zero and two obey the bound. On the invertible three-consecutive circulant at $N=1024$, a difference of weight 64 gives reached-pair probability 0.35931548 at rank 256 when included, and $`2.44856\cdot10^{-16}`$ or less at the same rank when disjoint, both at center zero. Real parameter arithmetic used label lengths 123 and 63,366.
* [Sparse restrictions](../experiments/derandomizing_high_rank_affine_proposals_for_the_prism_pair.py) at `8bcdd460`. The 3,240 small trials with independently enumerated normalized fibers all met the predicted cap, with 69 equalities. The zero-pattern test at $N=128,256,512,1024$ recovers the aligned example and declines on the disjoint proposal. A decline can occur even for a satisfiable input.
* [Complete physical replay](../experiments/check_rank_two_t_masks_on_actual_paired_addresses.py) at the same commit. This is the shortened, off-product, two-axis control of `5ce4818e`. It has 3,144,952 rows and budget 393,119. From just these rows in public layout and the normalized shift, elimination leaves one free dense bit, which permits enumeration. Each selected placement has 786,238 independent columns, 1,056 full chains and 52 or 53 sites in each remaining nonomitted chain. The fixture generator knows the difference, the proposal routine receives only its syndrome. Both complete equations and weights were checked literally.

| Shortened target | Normalized lift weight | First and second verified costs | Returned bits |
|---|---:|---:|---|
| $(0,1)$ | 576,576 | 392,776 and 392,986 | 0 and 0 |
| $(1,1)$ | 576,576 | 393,086 and 392,672 | 1 and 1 |
| $(1,1)$ | 576,578 | 393,086 and 393,008 | 1 and 0 |
| $(2,3)$ | 786,240 or 786,242 | Both differences exceed $2t$ | no address |

Each displayed success occurred on the first draw. An initial assertion of the same XOR across all addresses for the middle target failed. The two different differences both fit $2t$, even though a **single** address has a protected bit. The order-twenty forced input excludes this ambiguity by the absent-label bound. The full-size placement and its probability are analytical. The original finite checks compare to [the ignored-form tests](when-public-prism-shifts-miss-the-paired-address-verifier.md#public-shifts-and-explicit-checks) on their own rank-one targets.

The signed archive reproduced the physical output byte for byte. At `4382a8d1` Lean 4.19 checked `cheap`, `transfer` and `window` with trust zero using `propext` and `Quot.sound`. Run the following from the repository root with Python 3, NumPy and that Lean version.

```sh
python3 -B experiments/check_affine_slice_ranks_for_the_public_pair.py
python3 -B experiments/derandomizing_high_rank_affine_proposals_for_the_prism_pair.py
python3 -B experiments/check_rank_two_t_masks_on_actual_paired_addresses.py
lean --trust=0 -DwarningAsError=true lean/PublicPairSystematicSets.lean
```
