# A public cut with many changes at each legal address

December 16, 2026. BIAS, family 947, r1871.

The [quadratic address procedure](quadratic-constraints-before-listing-the-public-addresses.md) may leave many independent free bits. Even at one legal setting of the other bits, those free bits can produce a superpolynomial number of **different** diagonal changes. The following bounded reader handles such cases on the [fixed signed layout](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions). It needs two linear calculations in different spaces.

1. Collapse directions in the address that do not change the projected equations.
2. Within the surviving classes, identify precisely the linear measurements of diagonal changes that ignore this freedom.

Either step can lose information. We test for this loss **before** sampling a parity. No actual satisfying assignment or basis for either calculation is supplied.

## The reader

All arithmetic on addresses and changes is binary. Recover the exterior and $d$ address positions, and obtain the projected quadratic equations $R$ from the exterior alone. The reader receives only the arity $n$ and the signed ternaries, including all old positions. A legal address here means any simultaneous solution of $R$. This can be a strict relaxation. Every true address is legal.

First compute
```math
       V=\{v:\forall f\in R,\ \forall x,\ f(x+v)=f(x)\}.
```
In each first difference set every coefficient of $x$ to zero. These are linear equations on $v$. In their common kernel the remaining constants $`f(v)+f(0)`$ are linear as well, by vanishing of the polar form. Intersect these kernels. Choose a coordinate complement to $V$ by elimination and restrict $R$ to it. Enumerate all solutions by [successive homogeneous spaces](quadratic-constraints-before-listing-the-public-addresses.md#a-polynomial-clock-from-successive-dimensions). Call the resulting representatives $A$. Decline if a dimension exceeds $`n^p`$, with $p$ a fixed positive integer of the reader. The full legal set is the disjoint union of $`a+V`$ over $`a\in A`$. When the complement has dimension zero, test the origin directly.

For a given legal address $x$, compute the common vector $`Z(x)`$ of changes on the diagonal. Use the [signed loop controls](../experiments/using_one_visible_change_to_correct_the_diagonal.py) identified by incidences and signs. The control occurs with the same literal in the two base clauses, and its truth value is the change. Fix the exterior address with arbitrary exterior fillers and propagate only clauses meeting the late set. The constant, copy, product and XOR definitions on that side propagate to every change literal. They have a completion for each address. This procedure uses the two-clauses-per-base property even where the actual diagonal never changes. It does not make a guess at an array endpoint.

Take $`s=\log_2 d`$ and
```math
       D=6s\big(1+\mathrm{bitlength}(2d^3)\big).
```
Indeed $`K=2k^5\le 2d^3`$. By the [degree accounting for physical positions](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#testing-every-correction-on-a-small-section), each coordinate of $Z$ on any affine fibre has degree at most $D$ in the chosen basis bits. The number of its input bits is at most $`d=O(\log^2 n)`$. Query the origin and all subsets of at most $D$ basis directions in each fibre. This costs at most
```math
                 (1+d)^D=2^{O((\log d)^3)}=n^{o(1)}
```
evaluations per representative. Use an explicit cap $`n^p`$ for that number too, tested before enumeration. Form
```math
 U=\left\langle Z(a+v)+Z(a):a\in A,\ v\text{ tested}\right\rangle .
```

Every linear functional killing $U$ has constant value on each full fibre after application to $Z$. Indeed the difference from its base value has degree at most $D$ and vanishes on every input of weight at most $D$. Subset inversion forces every coefficient to vanish. Thus $U$ is exactly the span that exhaustive differences would give. Write $`\pi`$ for the linear projection eliminating this subspace, using any complementary coordinates. Every linear observation constant on each fibre factors through $`\pi`$.

If every tested change on a fibre is zero, discard it. Apply the same degree proof to each coordinate to justify the discard. If any remaining fibre has $`\pi Z(a)=0`$, decline. In this case a live change really maps to zero and **every** linear observation constant along fibres misses it. Otherwise form
```math
               S=\{\pi Z(a):a\text{ retained}\}.
```
Every genuine live change projects into $S$. Use the perfect linear system if possible and the [weighted square sampler](using-products-hidden-in-the-signed-address-before-choosing-a-parity.md#two-choices-on-these-clauses) otherwise. Pull back the sampled linear form through $`\pi`$ and place it on the original signed diagonal. Variable complements add a constant which cancels between readings. For nonempty $S$ the excess is inverse polynomial, at least $`1/(8\lceil\sqrt{|S|}\rceil)`$ when no three members sum to zero. If $S$ is empty or on any decline, use a fresh uniform parity of all $n$ names. As in the previous reader, decline also on failed recognition or propagation. Rank and visit caps make the entire procedure polynomial for fixed $p$. This includes parallel evaluation on bit packets, whose length is at most $`n^{2p}`$. The implementation checks $`d\le2\,\mathrm{bitlength}(n)^2`$ before expanding.

[CompressedLegalChanges](../lean/CompressedLegalChanges.lean) checks the low-degree implication for the compressed outputs and the safety of dropping zero fibres. It also checks sharpness of the ball test from the degree hypothesis alone by a monomial one degree higher. These Lean declarations assume the degree bounds and linear measurements. The gate analysis and algorithmic cost are separate.

## A growing example on the original layout

Keep the guarded construction with $`a=\lfloor k/2\rfloor`$, an $`a\times a`$ matrix $`B=uv^{\mathsf T}`$, and $`f=d-a^2`$ free suffix bits $y$. Each suffix bit has its own marker just like a root bit. Use any invertible affine change of the combined address. The projected equations are exactly the transported minor space with no suffix constraints. Indeed a quadratic vanishing on all the formal assignments, as a polynomial in $y$, has zero quadratic suffix terms. Each coefficient linear in $y$ then vanishes by the affine span of $B$. The remaining part is the minor calculation. The common period space is precisely the suffix. A nonzero translation of any entry would change the polar part of some minor, since the opposite position in that minor is a separate variable. Any coordinate complement chosen by the reader therefore returns an affine recoding of the rank-one chart. Its transient dimensions fit the cap with $`p=3`$. There are $`J=1+(2^a-1)^2`$ representatives.

Set $`t=\lfloor(\log_2 k)/2\rfloor`$ and $`M=d/2^t`$. At step $i$ of $`r=2k`$ use the index
```math
                (H_i(B),L_i(y))\in[M]\times[2^t].
```
Use zero-based labels. The high and low bits are independent uniform affine forms on the indicated coordinates, implemented through [the sums of the protected polynomial shares](a-perfect-public-cut-when-all-affine-address-tests-leave-every-input.md#two-sets-of-address-positions). This works in any chosen address basis. The low index list has full row rank except with probability at most $`2^{rt-f}`$, and the high list on the unrestricted matrix except with probability at most $`2^{r(s-t)-a^2}`$. Both errors tend to zero.

Write $`Z_H(B)=\sum_i e_{H_i(B)}`$. The map summing change coordinates within each high label sends $`Z(B,y)`$ to $`Z_H(B)`$. It therefore factors through $`\pi`$ on the legal fibres, although the reader has no labels. For each of one, two and three distinct matrices the lists there are independent because the inputs are affinely independent. A zero sum on $j$ such lists requires the $`jr`$ hits to admit a pairing into equals. The probability of any such event is at most
```math
            \sum_{j=1}^3 \binom Jj (jr/M)^{jr/2}=2^{-\Omega(k\log k)} .
```
Consequently all $J$ images are distinct, nonzero and triangle-free with high probability. The recovered projection has all three properties too. On every such print with a genuine pair the excess is at least $`1/(8\lceil\sqrt J\rceil)`$. We may require full actual distance $r$, since this has probability $`(d)_r/d^r=\Omega(1)`$ at the true address. Nonzero latent endpoints then cost only $`2^{1-d}`$ failure by the independent initial bits.

Even **one** fibre requires many changes before projection. Except with probability at most
```math
        J\binom Mk(k/M)^{2k}=2^{-\Omega(k\log k)},
```
every legal matrix uses more than $k$ distinct high labels. Varying one low label independently in each occupied group, with the remainder fixed, gives at least $`2^{tk}`$ changes per matrix by full row rank. This defeats direct listing and any enumeration of additive period classes preserving the whole change. Listing the legal addresses without compression is larger still. At the other extreme if one ignores all the minors, every ordered list is possible and there is just one unrestricted fibre. It contains both zero and every weight-two change, hence the second projection kills every live change. This comparison explains the order of the two tests. It does not exclude different ways of using the clauses.

## Signed control

The [two projections](../experiments/choosing_after_projection_on_the_legal_public_fibres.py), [free suffix control](../experiments/a_free_suffix_at_every_legal_signed_address.py) and Lean are signed at `1bf736895`. The reader's optional fixed cap exponent is at `34d5d8a02`. Clean signed archives passed, including the three Lean declarations at trust zero under Lean 4.19 with only standard axioms.

The reduced test uses a two-by-two matrix with four free bits in an anonymous eight-bit address. Four steps use one separate low bit each. The first padding attempt gave too few address occurrences for the reader. Keeping 160 extra linear pad polynomials crossed the recognition threshold. The resulting print has 190,332 positions and 789,528 clauses. Its field lengths are reduced. It exercises the actual gates and both projections. The asymptotic estimates are proved above.

* Ten matrix classes survived with 16 settings each. The whole raw map has no nonzero translation period. There were 80 different unrestricted changes and 60 legal ones. The computed space $U$ had dimension four. Its five legal images were 5, 6, 66, 68 and 71 in recovered loop order. Here they **do** contain a triangle. Across 16,384 tapes and 16 masks the success on each legal setting was $`37/64`$ or $`19/32`$.
* Deleting the four padded clauses enforcing the equality of two products left the true hit 212 unchanged. There was now one class with 256 settings, and the test rejected the zero compressed image. Changing the true source as well gave hit 201. Reusing the old rule there gives success zero. The reader falls back to $`1/2`$ on each of the last two inputs. All three actual pairs had full distance four and passed every supplied clause.

```sh
python3 -B experiments/a_free_suffix_at_every_legal_signed_address.py
```

This is a callable ordinary parity for a restricted family. The sufficient conditions need not hold on an arbitrary printed pair. In particular the unrestricted legal set in the control forced a decline.
