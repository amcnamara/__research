# When public prism shifts miss the paired address verifier

The [public SAT reduction](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair) has a large set of valid address pairs on YES. Public shifts can even be chosen so that **every** pair they propose is valid on YES. There is still a failure mode. For an equally filled version of those shifts the [field-anchor verifier](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md) declines the translated end every time. The obstruction occurs before the final weight test.

More generally, at order twenty, a successful proposal needs information about **each of nineteen binary form arguments** in the field table. If even one is missing from the single-point laws described below, independent randomness by line gives probability at most $`\exp(-\Omega(Q^{39}))`$ of passing both calls. This includes the independent subset ranks in the public construction with a common ordering of the slots within each block. The result is specific to these proposals and the archived verifier. Neither a general lower bound for finding a pair nor a public generator follows.

## The test and two different sets of addresses

Fix the public formula, the forced sign and the registered one-percent parameters in [the affine print](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md). In particular $d=20$, $m=649$, $`Q\ge64\max(L,m)`$ is a power of four, $`B=Q^{80}`$, $k=B^2$ and $t=N/8$. Write $I$ for first addresses $s$ for which both $s$ and $`s+\sigma`$ have lifts of weight at most $t$. Write $J$ for first addresses on which the two actual [reader calls](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) both report `verified`. On NO even $I$ is empty. On YES the [field bound](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md#a-decision-transfer-on-the-same-print) gives exponentially small relative size of $`I\setminus J`$ inside $I$. The task asks for an inverse-polynomial probability of hitting $J$ on every YES using only the public formula, with polynomial time on both sides.

Let $x$ be the proposal word with $s=Mx$. The argument applies whenever the stated process generates such a word. It requires no weight bound on $x$. We also allow adding a fixed tensor encoding on its chains before setting $s$. For a syndrome outside the image the first call already fails.

## Translating through the two sweeps

The field table before line sampling has positions

```math
 p=((a_1,h_1),\ldots,(a_{19},h_{19}),z)\in V=\mathbb F_Q^{39}.
```

Each $`h_i`$ indexes one of all binary linear forms, including zero. The last coordinate $z$ is a field evaluation without a binary form. At each fixed $z$, applying any binary linear functional to the symbols of a tensor table gives a word in the nineteenth binary tensor power. It is linear in each $`h_i`$ separately. For each of the $`Q^{38}`$ positions of a column the symbol is a polynomial of degree below $L$ in $z$.

Take any fixed encoded tensor table $U$, including zero. Fix it before drawing the independent seeds. Measure the chain counts of $x$ relative to its line encoding, by toggling all $k$ copies at each encoded one. Use the two numerical cuts of the actual algorithm.

1. Compare the absolute chain margins to an integer from zero through $k+1$, erasing at equality. Use the prescribed zeros at omitted forms until those are erased too.
2. Decode each line and accumulate its weighted votes at the incident points. Compare each winner's gap to an integer from zero through $`m|V|Q^2`$, again erasing at equality. Denote the resulting word of field symbols and erasures by $Y$.

For any **fixed** cuts $Y$ is a common residual observation for both arms, even though the accepted trials may use different cuts. Indeed let $`r_0,r_1`$ be the representatives computed in the two calls. On the chains, $`r_0+x`$ repeats a homogeneous encoded direction. Likewise $`r_1+x`$ repeats a normalized encoded direction, as its syndrome is $`\sigma`$. This uses the actual duplicated checks and the complete dense equations. Free tap pairs and the pad have no chain differences. Add the corresponding tables to $U$ to get $`U_0,U_1`$. Their difference is a normalized encoding because $U+U=0$. The two representatives differ from the common residual by the encodings of $`U_0,U_1`$ respectively.

Toggling a whole chain preserves its absolute gap and translates its surviving bit. In the [inner decoder](../experiments/decode_affine_prism_by_all_incident_lines.py) adding an encoded line polynomial translates the returned coefficients with exactly the same confidence. The reason is that the row decoder accepts exactly within its strict errors-and-erasures radius. For each inner Hadamard block, two distinct symbols cannot pass its strict radius. The common reliability sweep passes a correct polynomial to the outer unique decoder whenever total cost is strictly below the concatenated distance. Indeed a uniform threshold below the inner distance charges a correct symbol its relative cost, charges a wrong one at most the true relative cost by the distance inequality and charges abstention one. Some threshold therefore has outer cost below the outer distance. The final recheck excludes all other outputs. Thus abstentions also commute with translation. At a point all votes shift by its one reference symbol. Tied winners have zero gap and disappear. Consequently the two actual words at the cuts are $`Y+U_0`$ and $`Y+U_1`$, preserving erasures.

A returned table from [the anchor code](../experiments/field_anchors_for_incident_prism_lists.py) must interpolate its retained columns and then pass the homogeneous check before any mark can be returned. Since $`U_0+U_1`$ has the nonzero normalized syndrome, at least one verified table differs from its reference. This argument also covers a reference selected using prior trials. The comparison is made before conditioning on this trial's success.

## The cost of overlooking one form

At the successful cuts of an arm with a differing table, at least $Q/32$ distinct field positions passed the simultaneous anchor check. At most $L-1$ of them can agree with the reference, by applying the root bound at one differing coordinate. Choose $Q/64$ disagreeing columns. At each, choose a nonzero binary projection that distinguishes its retained column from the reference. Their projected difference $v$ is a nonzero binary product word. In a column of length $`n=Q^{38}`$ it has relative weight at least

```math
 \delta=(63/128)^{19}.
```

This follows by the scalar distance and induction on the number of axes. A nonzero line activates at least the scalar fraction of slices, to which the preceding distance applies. The [projected list check](../experiments/deterministic_tensor_lists_for_affine_prism_votes.py) requires the projected observation of $Y$ to be within half-cost

```math
 Rn=\frac{27}{64}(63/128)^{18}n=\frac67\delta n
```

of $v$. Here a wrong bit costs one, an erasure one half and a correct bit zero. Subtracting the reference preserves this cost.

Fix an axis $i$. Inside each fiber varying just $`h_i`$, $v$ is identically zero or is balanced. On an active fiber pair the zeros with the ones by adding a fixed pivot where the linear function is one. If the residual observation law is constant along that fiber, the two expected half-costs sum to one including erasures. Inactive fibers incur nonnegative costs. Hence the mean total cost in the column is at least the weight of $v$, at least $`\delta n`$.

In particular a deterministic residual constant along that axis cannot succeed. More precisely put $b(p)=1,-1,0$ for a projected observation of zero, one or erasure. On each active pair ordered by the value of $v$, the cost is $`1-(b(p_0)-b(p_1))/2`$. Thus at successful cuts the **average** difference in these votes over the active pairs must be at least $2/7$, separately for every axis of the same word. The requirement concerns the observed field votes. A proposal may create this dependence indirectly.

## Random masks and common cut choices

Suppose that for every fixed pair of cuts the residual symbol law, including erasure, is unchanged on varying one binary form axis. One missing axis per column suffices. Suppose also that these point observations are functions of independent random seeds, each used at at most $a$ distinct points. A useful sufficient condition is to sample a separate independent pattern for each ordered line, with the law unchanged by translating its origin in one form coordinate. The law can depend on the direction, every other origin coordinate and the formula. All chain counts within that line may be dependent. Translation permutes the incoming lines at a point and preserves their slots. Each seed affects at most $a=m$ points, including zero directions with repeated slots. Mixtures that satisfy these conditions after fixing an initial choice are covered by conditioning.

For completeness the following exponential moment calculation gives the needed bounded-cost version of the read-$`a`$ [concentration argument of Gavinsky, Lovett, Saks and Srinivasan](https://arxiv.org/pdf/1205.1478#page=2). Fix all cuts, the $Q/64$ columns and their projections and words. Let $`X_p`$ be the half-costs and $`D=Q^{39}/64`$ their count. Their expected sum is at least $`\delta D`$. For nonnegative functions $`f_p`$ of the same seeds,

```math
 \mathbb E\prod_p f_p\le\prod_p(\mathbb E f_p^a)^{1/a}.
```

Integrate out one independent seed at a time. Apply Hölder to at most $a$ affected factors, inserting unit factors as needed. The new factors are their conditional $a$-norms, so iteration gives the display. Use $`f_p=\exp(-X_p/(7a))`$. The chord bound for the exponential on $`[0,1]`$ and $`1-e^{-1/7}\ge13/98`$ give

```math
 \Pr\!\left[\sum_p X_p\le(6/7)\delta D\right]
 \le\exp\!\left(\frac{6\delta D}{49a}-\frac{13\delta D}{98a}\right)
 =\exp\!\left(-\frac{\delta D}{98a}\right).
```

Union over two arms, at most $`(k+2)(m|V|Q^2+1)`$ pairs of numerical cuts, at most $2^Q$ column sets and at most $`(Q\,2^{L^{19}})^{Q/64}`$ choices of projected forms and product words. This covers adaptive cut selection and every interpolation branch, with no union over physical representatives. Its natural logarithm is below $`Q^{20}`$ since $`Q\ge65536`$, $`L\le Q/64`$ and the two cut factors together are at most $`Q^{204}`$. For $a=m$, even half the exponent dominates it there. In particular the success probability is at most

```math
 \exp\!\left(-\frac{\delta Q^{39}}{128\cdot98m}\right).
```

Polynomially many adaptive trials with the stated conditions given the entire past still have negligible success since the print length is polynomial in $Q$. The proof does not give this conclusion from one-point marginals alone when the randomness can affect arbitrarily many points.

## Public shifts and explicit checks

In the [public rank construction](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#counting-the-reached-set-and-the-two-arms), index each block identically with the $k$ chain slots first. The remaining $2R$ positions are the core copies. An omitted block uses its assigned pad positions in place of the chain. Independent ranks in the same lexicographic subset list satisfy the line hypothesis, even though the chain weights can vary. On YES the two words $x$ and $x+e$ are within budget for every rank, where $e$ is a real selection used only in the proof. Thus every trial is in $I$, yet the probability of $J$ has the bound above. There is no contradiction with near-complete verification inside $I$, since these proposals concentrate on a small subset.

For a deterministic example put the prescribed number of ones in the first chain slots of every block. This is fewer than half the chain. Before the common gap is reached the residual is zero, and afterwards each line has only omitted forms or nothing. Those lines abstain. The untranslated call verifies the public shift. On the translated call the first cut can give only the normalized table, which fails the homogeneous test. The erased cuts give no projected list. This also applies to the all-zero shift.

The [replay](../experiments/check_public_pairs_after_omitting_one_binary_form.py) checks 4,096 line translations, 245 point cuts, 243 projected word comparisons and 358 deterministic cuts with one missing form. It checks the rate arithmetic at the first registered field size. The following finite controls use the shortened field of four elements, two modes and the original decoder. They test the mechanism separately from the growing probability bound. Each target is a **single duplicated check** with dense normalized table $W$ represented by the bottom-right diagonal entry one. The dense homogeneous space is spanned by the identity table $H$. Group equal pairs of encoded bits $`(W_i,H_i)`$ by chain equalities, force zeros, impose the three-way relation and prescribe the $10$ class to one. This gives exactly $W$ and $W+H$ on the normalized side.

* On 1,769,464 checks the marked functional vanishes on $H$. Both fixed orientations have valid lifts of weights 24,576 and 178,752 or 178,754, below 221,183. The flat shift verifies only the first endpoint. On the same matrix and shift difference, tying half the chain on the support of $W$ verifies both endpoints, at 67,584 and 103,488 or 103,490. The marked bit is fixed by linear equations on this control.
* On 3,144,952 checks the mark changes on $H$, whose lift weighs more than twice the 393,119 budget. The known-support tie verifies both endpoints on both orientations at weights 270,336 and 306,240 or 306,242. Using **one fewer** one per selected chain gives weights 269,280 and 307,296 or 307,298. Now the second call needs the next margin cut. These examples distinguish a flat profile from a structured profile even when every chain has a strict zero majority.

The support-aware calls are controls. In these finite matrices the candidate weights given here are the weights of the explicit lifts checked against the written rows. The public calls receive only the layout, syndrome and decoder parameters. Obtaining such information from an arbitrary public formula remains open. [Lean](../lean/OneMissingFormAtThePair.lean) checks the paired cost, necessary vote bias, moment arithmetic and column count with integer masses. The probabilistic argument and the translation through the decoder are on this page. To replay from the repository root with NumPy and the pinned Lean version, run

```sh
python3 -Bu experiments/check_public_pairs_after_omitting_one_binary_form.py
cd lean
lean -t 0 -DwarningAsError=true OneMissingFormAtThePair.lean
```
