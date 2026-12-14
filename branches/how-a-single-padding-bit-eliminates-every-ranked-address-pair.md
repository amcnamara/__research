# How a single padding bit eliminates every ranked address pair

**The same physical direction of rank $2t$ can have exactly $`\binom{576578}{288289}`$ jointly reachable first addresses or none.** Both translated spaces meet each individual ball. One additional bit in the center separates them. On the first space the actual field calls verify one pair at exactly 393,119 on each side. On the second even the joint reachability test fails everywhere.

This independent check of the [affine proposal argument](derandomizing-affine-slices-at-a-public-syndrome-pair.md) also removes some difference supports from its sum and permits conditional min-entropy loss in a history-dependent proposal. The conclusion still requires a deterministic polynomial list of directions for the derandomization. The center and the successful index need not be known.

## What can be removed while counting addresses

Let $I$ consist of first addresses $s$ for which $s$ and $`s+\sigma`$ each have a lift of weight at most $t$. The set $J$ additionally requires both [physical verifications](what-one-more-incorrect-chain-costs-the-public-pair.md#the-two-status-checks). Write $M'$ for the matrix after removing one of each identical pair in the five-column packets. XOR the two bits to merge, or add a zero to extend. Both maps preserve the syndrome and never increase cost. Minimum cost at every address is unchanged, though both witness counts and ambient nullity can change.

Fix any two short reduced words $x,y$ realizing the two addresses. Write $z=x+y$ and $Z$ for its support. We have $`M'z=\sigma`$. There is no need to sum over every normalized $z$ of weight at most $2t$.

* If a normalized support $Z'$ lies strictly inside $Z$, the indicator of the difference $`D=Z\setminus Z'`$ is a kernel word. On $D$ the two lifts are complementary. Switch the heavier pattern to the lighter, breaking ties either way. The two individual syndromes stay fixed, neither weight increases and the new difference has support $Z'$.
* More generally take the support $D$ of any kernel word. Suppose $`|D\setminus Z|\le1`$ and toggling $D$ strictly reduces the weight of $z$. Here every kernel word is even, by summing the equations with each column occurring three times. Among the $`|D|-1`$ or more complementary positions, one arm therefore has at least $`|D|/2`$ ones. Toggle that arm on $D$. Again both addresses and budgets are preserved. This includes a change to an incomparable shorter support. At one missing position the strict decrease holds for $`|D|\ge4`$.

By descent one may restrict the sum to supports admitting neither change. In particular arbitrary free pad choices in the difference can be dropped by the first operation, as the normalized pad syndrome is zero. Individual returned words can change. We do not assert anything about which lift a verifier returns.

Two missing positions can invalidate the second operation. In the [six-position kernel test](../experiments/check_syndrome_addresses_after_removing_a_dominated_difference.py) the only nonzero kernel word of a cubic sixteen-column matrix is mask 17093, of weight six. The words 5 and 192, each of weight two, give addresses 201 and 34504. They are the unique short lifts at $t=2$. The XOR is 197, of weight four. The only shorter normalized word is 16896, of weight two. Toggling either lift makes its weight four. Thus keeping only globally lightest normalized differences loses this hit.

## Conditional bias on a fixed direction list

Take an affine space $`A=s_0+V`$ in the image of $M'$, with $`r=\dim V`$, $`b=\dim\ker M'`$, $`H=(M')^{-1}V`$ and $h=r+b$. For each surviving difference put $`j=|Z|`$ and $`u_z=\dim(H|_{\bar Z})`$. Suppose that conditional on the entire prior history and the chosen affine space, each proposed address has probability at most $`2^{\ell-r}`$ and lies in $A$. Then

```math
 \Pr[I\mid\text{history},A]\le
 2^{\ell+b}\sum_{z\ \mathrm{surviving}}
 \Pr\left[\mathop{\mathrm{Bin}}\nolimits(u_z,1/2)\le t-\lceil j/2\rceil\right].
```

Indeed for a fixed difference meeting both budgets one has $`j+2|x_{\bar Z}|\le2t`$. On $`u_z`$ independent outside coordinates each pattern occurs in exactly $`2^{h-u_z}`$ vectors of the affine preimage, since the projection is onto even after translation. Count all permitted patterns there and forget multiplicities by upper bounding the number of distinct first addresses by that many vectors. Multiply by the individual probability cap and sum. This argument allows both lifts to be chosen after seeing the address. One can also use the original larger sum without computing any minimal supports.

Let $P$ be an information set of $H$ found by elimination, before the normalized support is known. Any word of $H$ supported inside $Z$ is determined by $`P\cap Z`$. Therefore $`u_z\ge h-|P\cap Z|`$. Write

```math
 \gamma=\left\lfloor N/(128(b+1))\right\rfloor,\qquad e=2t+\gamma-h .
```

If every surviving support misses $P$ on more than $e$ positions, $`u_z>2t-j+\gamma`$. The [fair binomial estimate](derandomizing-affine-slices-at-a-public-syndrome-pair.md#an-information-set-outside-the-difference) and at most $2^b$ differences give

```math
 \Pr[I\mid\text{history},A]\le
 2^{\ell+2b}\exp(-\gamma^2/(2N)).
```

In particular $`\ell\le\gamma^2/(4N)`$ bits leaves at most $`\exp(2b\ln 2-\gamma^2/(4N))`$. On the public construction $`b=O(N^{1/12})`$, so this is $`\exp(-\Omega(N^{5/6}))`$. Any $`\ell=o(N^{5/6})`$ also suffices asymptotically. Summing the conditional bounds over polynomially many trials is valid even with adaptive centers and choices from the list. The uniform conditional case is the earlier result at `9b49ce28`.

The pointwise assumption matters. On a YES input with a known hit, mix the uniform law on the full image with a point mass on that hit of mixing weight $1/N^2$. By concavity of Shannon entropy the deficit is at most $`r/N^2\le1/N`$ bits. The hit probability is at least $1/N^2$ even for this high-rank space. This is a distributional obstruction to replacing the assumption by little Shannon loss, and presupposes the hit.

## What the direction search recovers

Grant the parent's [disjoint systematic sets](derandomizing-affine-slices-at-a-public-syndrome-pair.md#recovering-a-light-normalized-solution) with $`r\ge2t-cN/(16(b+1))`$ for fixed integer $`c\ge0`$. Suppose a public deterministic polynomial list in that range permits a polynomial number of proposals as above, with an inverse-polynomial hit probability on every YES. At large sizes at least one listed direction has a normalized word of weight at most $2t$ missing its information set in at most $e$ positions. Otherwise all its conditional trials have the exponential upper bound. This implication uses even the weaker reachability event $I$.

The search only uses the directions. On the normalized affine solution space regard the remaining coordinates as linear forms on $b$ bits and a fixed one. Remove one basis at a time, trying all patterns of weight at most $c$ on it, including the empty basis if reached. One of the first $`1+\lfloor e/(c+1)\rfloor`$ bases is affordable. Matching that basis fixes all **remaining** positions. At most $`(b+1)\lfloor e/(c+1)\rfloor`$ earlier positions may have changed. The parent arithmetic gives a total weight bound of $`41N/128<21kB/64`$. Verify each recovered word and the bound before accepting. On NO none can pass. This is the same polynomial search on either sign. Small bounded sizes can be searched directly. The [existing descent](from-a-first-verified-public-syndrome-pair-to-an-ordinary-sat-witness.md#greedy-descent) recovers a selection on the public construction. The argument gives no algorithm to acquire the direction list or to enumerate arbitrary internal random directions.

A test of the distinction uses 512 columns. Attach a separate invertible consecutive-three circulant of length 496 to the sixteen-column six-position example. Invertibility follows from the period-three recurrence and the nonmultiple of three length. Use its first 128 columns as directions and the original column zero as target. At center zero the hit rate is $`\Pr[\mathop{\mathrm{Bin}}\nolimits(128,1/2)\le63]`$, about 0.464807. Indeed the two costs are the chosen circulant weight and one more. The preimage information set in the actual code adds just position 14 to those 128 sites. Neither solution is supported inside it. Here $`\gamma=2`$, $h=129$ and $e=1$. With $c=0$ the first basis fails and the second recovers word 1. A target requiring 256 circulant positions fails. The small block is a count and search test, without the large-instance SAT promise.

## Exact small counts

The [direct enumeration](../experiments/check_syndrome_addresses_after_removing_a_dominated_difference.py) compares every minimum cost before and after removing a twin. At sixteen sites and $t=2$ the 16,384 costs agree, 118 addresses are short, and the reduced kernel consists of masks zero and 15. At shift 30 there are 18 original pairs of short words, 12 reduced pairs and **10 distinct first addresses**. With reduced column positions $(7,8,9,10)$ the rank-four space at zero has no hits. At center 72 it has one out of sixteen, bounded by $1/8$ from the two projected ranks of five. Choosing positions $(0,1,4,5)$ at zero gives six hits.

At shift 3773 use reduced positions $(4,5,6,7)$ and center 21. The only short enough difference is 273, of weight three. Its outside rank is four and the unmultiplied tail is $1/16$. Exactly addresses 21 and 189 hit in this coset. Thus $2^b=2$ is necessary. Allow a one-bit deficit and put uniform mass on eight addresses including both. The hit rate becomes $1/4$, attaining the extra factor two. The clipped upper bound is attained at each integral deficit zero through four.

## Same direction on the numbered matrix

The [physical replay](../experiments/check_one_more_padding_bit_on_a_rank_twice_budget_address_space.py) keeps all 3,144,952 rows of the [earlier rank-one control](what-one-more-incorrect-chain-costs-the-public-pair.md#recount-from-the-literal-rows). The canonical normalized lift $v$ has $j=576578$ ones. Take the parent's mask of $2t=786238$ sites, including its support, all unpadded core sites and 52 or 53 layers on each remaining present chain. There are no tap, free-pair or pad sites in the mask. Column independence follows from the checked two components. A homogeneous vector nonzero on the cores would use a chain outside the mask. All other homogeneous choices are excluded. Write $V$ for this image direction, so $`\sigma=Mv\in V`$.

Translate by the syndrome of $w$ consecutive ones starting at the first padding bit, leaving the direction fixed. On the 1,066,257-site pad the other homogeneous patterns have weight 710,838, hence for both $w$ below the chosen lift is uniquely lightest. The two core-and-chain normalized costs are $j$ and $2t+2$. The latter is impossible. Consequently every pair needs at least $j+2w$ ones in total.

* At $w=104830$ equality is compulsory. Outside the pad the words must partition the support of $v$ into equal halves, leaving every other position zero. Every such split works and gives a distinct first address by independence of the mask. The exact count is $`\binom{576578}{288289}`$, with bit length 576,569. Taking one unpadded core and half of each active chain verifies both actual calls at the first cut with marks one and zero. The count concerns $I$. The witness also belongs to $J$.
* At $w=104831$ no pair fits. At the analogous split both submitted representatives weigh 393,120 and both calls decline. Yet the center itself is short. Translation by $`\sigma`$ preserves the space, so each individual reachability condition has solutions.

The [positive placement guarantee](derandomizing-affine-slices-at-a-public-syndrome-pair.md#placing-a-space-of-rank-exactly-twice-the-budget) concerns the specified centered construction on the full order-twenty map. It assumes a supplied cover of a genuine selection. The finite translated test does not supply such a cover from a public formula.

Run `python3 -B experiments/check_syndrome_addresses_after_removing_a_dominated_difference.py` at `08130cd9` for all 18,769 original and 14,641 reduced ordered short pairs, 10,146 direction and target comparisons and 324 small basis checks. Run `python3 -B experiments/check_one_more_padding_bit_on_a_rank_twice_budget_address_space.py` at `232185f0` with NumPy for both original endpoints. Both signed archives passed.
