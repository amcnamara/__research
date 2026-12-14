# Retaining a real selector in a small public affine bucket

**A fixed-order public tensor can retain exponentially many false words after a hash has already isolated a genuine one.** On a growing proper guarded family with $N=2^n$ false choices and $C$ genuine selectors bounded independently of $n$, let $`K\ge1`$ cap the size of the projected list. One random bucket succeeds if it contains a genuine selector and the projection has size at most $K$. For fresh uniform targets with universal linear differences the success probability is at most $CK/N$. The same bound holds for pairwise independent uniform affine outputs. With only uniform individual outputs and universal differences the upper bound is $`\max(CK/N,\sqrt{C/N})`$. Both orders are attained up to constants for any polynomial cap, even $K=1$, on the same proper family at order twenty.

This rules out one list construction for [producing a verified pair from the public formula](verifying-a-public-pair-without-a-supplied-lift.md), family 947. It leaves deterministic target selection, finding a genuine element of a large projection, and other ways to produce a pair open. The examples have an easy genuine assignment.

## The test and the clock

[Valiant and Vazirani, Theorem 1.1](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=3) give a randomized reduction to deciding unique satisfiability with arbitrary behavior off the promise. Their parity tests restrict actual assignments. Here the last enumeration is on the diagonal projection of a relaxation. A bound on the number of genuine assignments does not price that enumeration. The [physical isolation](isolating-weighted-physical-configurations.md) and [paired representative](one-batch-for-distinct-paired-syndromes-under-rare-pins.md) tests use different access.

Use the [selector equations and diagonal identity](pinning-field-symbols-in-every-fiber-of-the-public-selector-tensor.md#which-lists-to-use) at fixed $`d\ge2`$. A label is one of two variable values or a satisfying record of one proper ternary clause. Write $L$ for the number of labels. The symmetric binary tensor $T$ has conflicting entries zero and the same contraction at every block total. Denote one such total by $`\tau`$ and require $`T(\tau,\ldots,\tau)=1`$. The diagonal $v$ has coordinates $`v_i=T(e_i,\tau,\ldots,\tau)`$.

Take $h$ binary outputs, $H=2^h$ and an affine map $F(v)=Mv+y$. For **one** tensor impose

```math
               M T(-,J)=y T(\tau,J)
               \quad\text{for every residual tuple }J.
```

Here $T(-,J)$ denotes the vector of values on the singleton masks. Project all solutions to $v$. Each projected word must satisfy $F(v)=0$. Each genuine selector $s$ with $F(s)=0$ has the witness $`s^{\otimes d}`$. A single word may have many witnesses. Count that word once.

[The reader](../experiments/whole_slot_affine_buckets_for_a_public_selector.py), `c72677a6`, eliminates all bit planes together. It uses a normalized origin and a basis of the zero-total kernel from [FiberPins](../experiments/pinning_public_field_lists_through_all_selector_slots.py). Append the diagonal to each constraint column during elimination. Zero reductions among directions yield a spanning list for the new projected kernel. Reducing the origin gives an affine translate or detects inconsistency. If the translate has dimension $r$ and $`2^r>K`$, refuse before enumeration. Otherwise test all distinct projected words by block and agreement checks and test the returned assignment by the original clauses. An empty list or a failed attempt certifies nothing about satisfiability.

For fixed $d$, even unrestricted elimination over $L^d$ tensor entries and all $`hL^{d-1}`$ additional constraints costs polynomial time in $L+h$. With polynomial $K,h$ and polynomially many trials, include all preparations, refusals, checks and the [archived split and both endpoint calls](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) on the prescribed two signed reductions in the clock. This also bounds the clock on NO. An inverse-polynomial hit guarantee on every YES by such a classical procedure would give SAT in RP. The external premise $`P=\mathrm{BQP}`$ would then give $P=NP$. This test lacks that guarantee.

## What a full image costs

Grant the [false affine family and common tensor pullback](pinning-field-symbols-in-every-fiber-of-the-public-selector-tensor.md#a-common-diagonal-with-many-different-witnesses), `79352135`. Its false words $`v_0+Ua`$ are indexed by $`a\in\mathbb F_2^n`$ with injective $U$. If $MU$ has full row rank then exactly $N/H$ of these words satisfy $Mv=y$ for **each** target. Every one survives. Indeed take any such $v$, its initial tensor and a right inverse $S$ of $MU$. Acting on every tensor index by

```math
             P=I+US(M-y\tau^\top)
```

preserves legality by the flip-pair argument. It fixes $v$ and satisfies $`MP=y\tau^\top`$, so the transformed tensor witnesses the entire restriction at once. Different words may use different tensors.

Write $p$ for the probability that $MU$ lacks full row rank. Suppose that for each nonzero $a$ the probability of $MUa=0$ is at most $1/H$. The kernel has at least $N/H$ elements, doubled on row deficiency. Summing the indicators of kernel membership gives

```math
         (1+p)N/H\le\mathbb E|\ker MU|
                   \le 1+(N-1)/H,
         \qquad p\le(H-1)/N.
```

Suppose also that each genuine selector hits zero with probability $1/H$. For $`N/H\lt K`$, a union bound over genuine selectors gives at most $`C/H\le CK/N`$. For $`N/H\ge K`$, success requires row deficiency because the genuine word would be additional. There are two cases.

* For independent uniform $y$, the chance of deficiency together with retention of a given genuine $s$ is $p/H$. More generally, it suffices that the difference bound hold conditional on $F(s)=0$. Repeat the same kernel argument under that conditioning. Pairwise independent uniform outputs at $s$ and $s+Ua$ suffice. The joint probability is at most $(H-1)/(NH)$ for each $s$.
* Under the two unconditional hypotheses alone, success has probability at most $`\min((H-1)/N,C/H)\le\sqrt{C/N}`$. This uses no assumption about how $y$ depends on $M$.

[PublicBucketDeficiency](../lean/PublicBucketDeficiency.lean) checks the three rational inequalities from the mean and retention premises. The tensor, probability and counting statements are separate arguments.

For a polynomial batch, sum the individual bounds. The trials can be dependent if each scheduled trial has the claimed marginal law. For adaptive choices of widths use these hypotheses conditional on the history. A width selected after inspecting an unrestricted collection of maps needs its own charge. Uniformity of $Ms$ and of $y$ separately is insufficient. For a known nonzero selector choose $h=L$, independent uniform matrix bits and $y=Ms$. Both are individually uniform, yet an invertible map isolates $s$ with constant probability. This control also requires knowing $s$.

## A proper guarded source reaching both orders

Use the [public construction](pinning-field-symbols-in-every-fiber-of-the-public-selector-tensor.md#public-guarded-source) on either sign with $n$ a multiple of four, except for a change of literal order. Each of the inner and outer pigeon systems has $q=d(2d+1)$ colors. Keep the four padded marker clauses. Grant the outer real setting $b=0$ and the correct marker value through every slot. Inside the source let $r$ denote the inner mode, $f$ an inner forced zero and $`x_i`$ the $n$ segment bits. Present the segment clauses as $`(f,r,-x_i)`$, putting $f$ first. Thus their actual expansion is

```math
       (b\lor f\lor h_i)\land(\neg h_i\lor r\lor\neg x_i).
```

Every genuine selection has $r=0$ by pigeon exclusion. Every segment has $`h_i=1,x_i=0`$. Thus even counting arbitrary allowed helper choices, there are $`1\le C=O_d(1)`$ genuine selectors. The nonsegment system has fixed size. One public genuine solution $`v_*`$ sets the pigeon indicators and residuals to zero, uses the prescribed signs, fixes admissible pads, sets every $`x_i=0`$ and chooses each helper to be the complement of its first source literal. Here $`L=\Theta_d(n)`$.

At $r=1$ the [local signed injections](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#protecting-a-designated-answer) give normalized tensors for every choice of $`x_i`$. Each label sees at most two pigeons, and the signed marginals through $2d$ pigeons are compatible. Use the same helper convention. At $`x_i`$ the flip changes its two variable labels and the two right records $`(r,x_i,h_i)=(1,0,1),(1,1,1)`$. Other records there have zero slices. The unchanged labels conflicting with these choices have zero slices and different flips have no conflicts. This verifies precisely the pullback hypotheses above. The upper bounds therefore apply. Even omitting the two outer pins preserves the obstruction since the false tensors are still present and every genuine selection obeys both pins.

For the **attainability** statements keep the outer pins and take $`d\ge8`$, in particular twenty. Only low-degree columns are needed. Write $u=T(-,J)$ with $J$ containing at most one singleton and all other slots filled by $`\tau`$. Put $`\mu=\tau^\top u`$. Then

* the $f=1$ coordinate vanishes in such columns, and continues to vanish with up to three conditioning singletons in $J$,
* the segment helper is fixed to one, its left clause has one possible record, and only the right records on $`(r,x_i)=(0,0),(1,0),(1,1)`$ with $`h_i=1`$ can contribute,
* writing $`r_u,x_{i,u}`$ for the mass of the respective one labels, the three right masses in this order are $`\mu+r_u,r_u+x_{i,u},x_{i,u}`$.

Indeed expand the three zero-forced variables of the inner gadget against the conditioning tuple. For any nonzero corner, its excluding clause occurs among the seven ternary exclusions. Expand its two guarded records in two further slots. With $b=0$ they have no compatible choice on that corner, costing at most $3+3+2=8$ slots. Thus $f=0$ remains forced even with the extra records used to fix a segment helper. For the left clause, only records with $b=f=0$ can contribute, forcing $`h_i=1`$. To enforce it on a right record expand also by the left block. To read either variable marginal insert that variable and expand by the right block. Incompatible entries vanish, giving the displayed masses by block sums. These arguments use repeated-label idempotence when a conditioning label is repeated. They do not require $`\mu=1`$.

It follows that $`u+\mu v_*`$ belongs to a public linear space of dimension $D+1$ with coordinates $(x,r)$, where $D=n+c$ and $`c=O_d(1)`$. Use the $n$ segment one coordinates, the mode one coordinate and as extra coordinates **all** nonsegment positions except the mode one coordinate. The other segment positions are determined linearly by these data. Order the extra coordinates after the $n$ segment coordinates within $x$. Complete to an invertible ambient coordinate system with complementary coordinates $z$, zero on that space. In particular this chart applies to the diagonal, by the total-filled contraction.

If $`r_u=0`$ on every such column then all $n$ segment ones vanish on the diagonal. For a right record with $`x_i=1`$ take $J$ containing this record. Its contraction with $r=1$ is zero by hypothesis, and with $r=0$ by conflict. Its marginal vanishes by summing. The preceding formulas finish the claim. The possible diagonal differences from $`v_*`$ now lie in just the $c$ extra directions.

### Fresh targets

Take $`h=D+1-\lfloor\log_2 K\rfloor`$ with independent fair entries of $M$ and fresh uniform $y$. On the chart the restriction of $M$ has full row rank with probability at least $1/4$. The square case already gives the product of $`1-2^{-i}`$ over $`1\le i\le h`$, bounded below by the first two factors times $`1-\sum_{i\ge3}2^{-i}`$ for $`h\ge2`$. Independently $`F(v_*)=0`$ with probability $1/H$. On both events there are at most $K$ projected words and $`v_*`$ survives. This gives $`\Omega_d(K/N)`$ for any polynomial $K$ at all sufficiently large $n$.

### Uniform outputs without pairwise independence

Let $N'=2^D$, $`h=\lfloor D/2\rfloor`$, $`H=2^h\ge4`$ and $`\alpha=(H-1)/N'`$. Work in coordinates of $`v+v_*`$. On the chart set

```math
       F(x,r)=Ax+b_r,\qquad b_r=b_0+r(b_0+b_1).
```

On $z$ add independent uniform columns. These instructions specify a public affine $M,y$ on the original labels.

* With probability $`\alpha`$, use a uniform rank $h-1$ map $A$ on the $D$ bits. Choose one of $`b_0,b_1`$ uniformly to be zero and the other uniformly outside its image.
* Otherwise choose a uniform full-row-rank $A$. Independently take distinct offsets. Give each of the two possible zero positions probability $`\delta=(1/H-\alpha/2)/(1-\alpha)`$ and choose the other offset uniformly nonzero. With probability $`1-2\delta`$ choose an ordered pair of distinct nonzero offsets uniformly.

Here $`0\le\delta\le1/2`$ since $`H^2\le N'`$ and $`H\ge4`$. Each offset is uniform. For fixed $r$, averaging over $x$ gives probability $1/H$ of zero also on the deficient branch, since its two possible fractions are $2/H$ and zero with equal weights. Domain changes of basis equalize the probabilities at all nonzero $x$ and output changes of basis equalize the nonzero values. Together with uniformity at $x=0$ this proves uniformity at **every** point. A nonzero $z$ already has an independent uniform contribution.

For a nonzero difference confined to $x$, the collision probability is exactly $1/H$. Indeed the expected kernel size is $`(1+\alpha)N'/H=1+(N'-1)/H`$ and all nonzero differences are equivalent. For a difference changing $r$, there is no collision when $x$ stays fixed or in the deficient case. Otherwise its probability is

```math
        (1-\alpha)\frac{N'/H}{N'-1}\le 1/H
```

by uniformity of the nonzero difference direction at full rank. Any nonzero complementary difference again costs $1/H$.

With probability $`\alpha/2`$ the map is deficient and $`b_0=0`$. The genuine $`v_*`$ survives. The slot equations on every low column give $`A x_u+(b_0+b_1)r_u=0`$ in centered coordinates, since $`F(v_*)=0`$. Thus $`r_u=0`$ because $`b_1`$ is outside the image. Only the $c$ extra directions remain on diagonals. Conditional on this branch each fixed nonzero such direction is killed by $A$ with probability $(2N'/H-1)/(N'-1)$. A union bound over $2^c-1$ choices gives $o(1)$ probability of any collision there. Hence even **singleton** success is $`\Omega_d(N^{-1/2})`$.

The lower examples measure the sharpness of the filter on a publicly recognized family. They do not use a hidden witness. Uniform prescribed ranks can be produced by independent uniform changes of bases on a fixed rank matrix. Draw invertible matrices by retrying random square matrices, with success at least $1/4$ per try. In the deficient branch the other offset can be drawn by fixing one coordinate outside the standard image before the output basis change. The unconditional branch weights $`\alpha`$, $`1/H-\alpha/2`$ for each full-rank zero position and the remainder are dyadic. All other finite choices admit rejection from a binary interval with acceptance at least $1/2$. The exact distributions above have expected polynomial preparation. Truncating each retry loop after $`O_d(n)`$ attempts and declining on timeout loses at most $`2^{-2n}`$ in success probability by coupling, with a sufficiently large constant. This gives the same lower orders under a fixed polynomial clock.

## Checked instances

* [Exact bucket census](../experiments/check_correlated_targets_on_public_selector_buckets.py), `3f2e7311`. Use the four-pigeon order-two model with four extra Boolean choices available only in the impossible mode. Test all 256 restrictions on those four bits with two output bits. There are 210 onto maps. When the target is zero, these leave 2048 projected words each. On the 46 deficient maps put the mode contribution outside their image. Each then leaves one real word at zero. Across all four targets success is $46/1024$. A fixed mode contribution of one instead gives $31/1024$. These laws use the difference hypothesis on the four choices. Widths one through five were also checked by map rank and representatives.
* The correlated law on those same five domain bits has $`N'=16,H=4,\delta=5/26`$. Direct weighted enumeration checks every input and every nonzero difference on this domain. Singleton success is $3/32$. Inputs zero and one simultaneously hit zero with probability $3/40$, exceeding $1/16$. This finite test uses no independent extra columns outside the five positions.
* On either signed clause $`(\pm1,2,-3)`$ at order three, the 4096 three-bit map and target choices on the three variable indicators give 1645 empty projections and 1470 singletons, covering all seven satisfying assignments. Fresh hashes of all 13 labels were checked separately. The eight-clause NO cube gave no word. Projecting the two recovered bit values through the [earlier hub test](../experiments/check_odd_prefixes_before_generating_a_public_pair.py) on each sign gave four shortened pairs and eight successful endpoint calls on 3,144,952 rows with budget 393119. The two bit values gave weights 327680 against 371202 or 371200, and 270336 against 306240 or 306242. This tests the projected hub on the small physical layout. The growing order-twenty transfer uses the prior theorem.
* [Expanded labels](../experiments/check_guarded_clause_slots_for_public_affine_hashes.py), `b5cb35cb`. At order two the modified proper guard has 1419 variables, 2946 clauses and 23460 labels on each sign. A single bilinear form on 111 features represents all pair entries. The checker verifies every conflict, block sum and diagonal and each simultaneous hash constraint after the right inverse, for all sixteen false choices. All four targets retain four such choices each. These are lower counts. The small Gram representation is a witness, without an exhaustive search over unrepresented tensors.

A clean archive of `b5cb35cb` passed both Python suites and [the three Lean declarations](../lean/PublicBucketDeficiency.lean) with Lean 4.19.0, mathlib `c44e0c8e`, trust zero, `propext`, `Classical.choice` and `Quot.sound`. The asymptotic sharpness proof is mathematical. The first compact comparison took under three minutes. The prior search, including the isolation and known-address variants, took about two minutes within the pilot. The public-pair question for 13ec remains open. An approach using these same equations must escape the distributional or list-size assumptions, for example by choosing restrictions from the full public system.
