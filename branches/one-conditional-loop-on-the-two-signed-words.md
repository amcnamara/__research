# One conditional loop on the two signed words

December 17, 2026. Family 947, BIAS, r1875.

A one-sided score is useful even if its genuine separation probability is exactly one half. On the [fixed public family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), guess one exterior literal and one of the projected high images. If a sound test excludes that image under the literal, change just one loop of a random parity, under the same literal. **This never changes the genuine probability.** Every erroneous image on which the literal still holds can pay a signed loss in the substituted experiment. There is no requirement that the literal itself be readable.

The test below gets a positive difference on the signed instance with pinned old inputs. I give a growing family where its conditional affine calculation leaves no useful difference. The unrestricted genuine comparison stays open.

## The cut

Use the [signed projection](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights) at $`c=1`$. Obtain the common exterior names, the period subspace of the legal chart, the legal representatives modulo these periods, and the loop groups. Use the extra checked condition that the recovered within-fibre differences span the kernel of those group sums. Work with distinct nonzero group images. Fall back to a uniform unrestricted parity if the reader declines. The computation uses the same polynomial caps on arbitrary inputs. On the prescribed random generator the failure cost is covered by the earlier public checks.

Let $V$ be a proposed group image and $D$ be the difference of the actual or substituted diagonal, with group sums $W$. Choose a signed exterior literal $a$. A certificate can use any uniform polynomial test proving that $a$ true on a genuine word implies $`W\ne V`$. If there is no certificate, use a fair parity. Otherwise pick a group $i$ with $`V_i=1`$ and choose one physical loop $j$ uniformly in that group. Draw an independent fair mask $A$ on groups, expand it to a parity on whole groups, and add the Boolean table
```math
              (A\cdot V)\,a(X)\,X_j
```
on the physical word $X$. This uses just two positions. Permuting positions and complementing loop names cause no change in the difference calculation.

The literal is common to both endpoints, including in the substituted experiment. At fixed endpoints the separating bit is
```math
              A\cdot\bigl(W+a(X)D_j V\bigr).
```
For $`W\ne0`$ this has probability one half except when $`W=V`$, $`a(X)=1`$ and $`D_j=1`$ simultaneously. Then the probability is zero. The exception is impossible on a genuine pair. Under the first two conditions at least one loop in that group changes, so the expected loss for this proposal on a substitution is at least $`1/(2L)`$ for group size $L$. This uses the sign of $a$ as printed, with no oracle for its value. It is important that the gap is in the direction of **lower substituted separation**. The product of the two output signs uses the opposite convention.

Choose among all exterior names and all images by independent bounded binary draws, rejecting overflow to the fair parity, and pay one sign bit. If the exterior size is $e$ and the image count is $N$, the mass of any particular signed proposal is
```math
                 2^{-1-\lceil\log_2 e\rceil-\lceil\log_2 N\rceil}.
```
Discarded masks need no change. On dormant trials keep the zero-score convention. On the random generator, actual and substituted distinctness have the same mean. Fix the support and its reserve as in the one-row argument. The **whole substituted address** is uniform conditional on the printed data and the tape, whatever the selected reserve. Thus averaging the one-half baseline on distinct trials is legitimate. A support selected only when $`A\cdot V=1`$ can always be enlarged to the same two positions on the other masks, with a zero table there, before the reservation. No mask-dependent change of the proposed readings is needed. The loss calculation uses the literal **after** substitution on the same support. Public checks, illegal endpoints and other generator failures cost $`O(m^{-4})`$ in the cited sufficient comparison. For smaller signals one must control these failures at the smaller scale. One can instead make a sound test on all prints where the projection is exact and score zero elsewhere if this check is implementable.

Consequently a polynomial frequency of one compatible forbidden proposal, with all exceptional terms paid, can be enough by the [one-row reduction](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word). No improvement to the calibrated absolute constant is asserted.

## Which proposals are excluded

Keep only the ternaries internal to the exterior. Group by the unordered triple of names and retain the actual local table of allowed patterns. Intersect each such table with the literal if present, and impose all its affine implications plus the literal itself. For each representative producing $V$ impose membership of the active boundary in its coset modulo the free periods. Exclude $V$ only when **all** these linear systems are inconsistent. Every satisfying word with the literal true would give a point of one of the systems. The reader needs neither an identified guard nor an old solution.

The [signed program](../experiments/an_excluded_address_on_one_signed_literal.py) at `d12b801ce` first eliminates the common affine consequences and then adds only the equations for scopes affected by the literal. This yields the same equations after substitution, since intersecting a table only adds consequences. Direct elimination at both guard signs is a control.

- The [reduced circuit](../experiments/checking_eight_equal_gains_on_the_signed_public_diagonal.py) used seed 400 and shuffle 847. Both actual assigned words passed all 4,614,867 signed clauses on 1,110,940 names. The reader took only those clauses and arity.
- The exterior had 42,128 positions, including raw prefixes and copies beyond the 512 source positions. The eight images were 120, 135, 142, 163, 184, 201, 202 and 204. All 84,256 signed trials kept the true 142 whenever the literal held.
- Signed literal 464450 was the negative guard in this printing. It excluded exactly the other seven. Its opposite excluded none. Each group had one loop. At this literal the exact separation probabilities were $`1/2`$ and $`57/128`$ over target and mask. The substituted readings keep the guard. Only that literal and the signed change of the diagonal enter the test. All four suffixes give the same group changes. This single trial contributes $`7/16777216`$ after the draw of the literal. This is a finite calculation on a pinned payload, without a tail estimate for large inputs.

## Why one local affine test fails

Use the [six-name core](../experiments/testing_unequal_private_dimensions_on_two_signed_words.py) with zero-based clause 3 removed, as an **old** instance. Enumeration gives just word 43. Each unordered scope occurs once. After fixing a literal on any one name there are either three or four permitted patterns on the remaining pair, with full affine hull. Untouched scopes have seven patterns. Thus every word satisfying that literal passes the old table equations. All twelve pin trials in the program give 32 words each. Take disjoint copies, giving any remaining old names direct pins. Keep the old triples disjoint from the padding names. This leaves a unique old word for all sufficiently large lengths. The dummy padding and later copies impose no additional old ternary on those scopes.

Put $`t=b+l`$, let $`R=t(s+2)`$ count the private raw measurements of the old word, and let $u$ count the unpinned old coordinates in those copies. The random binary coefficient rows on them are independent. Except with probability $`O(n2^{R+2-u})`$, where $n$ counts all printed names, the following test works simultaneously at every single exterior tap. Full row rank fails with probability below $`2^{R-u}`$ by the union bound on nonzero sums. A tap at an old bit can fix a unit vector first. For a tap internal to raw row $i$, expose that row and its prefix vector first. Even if dependent, their required readings are compatible, since the reserved row avoids $i$ in this case. The remaining independent rows have full rank modulo the exposed span except with probability at most $`2^{R+2-u}`$. Copies and signs have the same guarantee.

Now take the actual raw outcomes with each reserved outcome replaced as in the score experiment. Solve for fake old bits giving that entire list and respecting the one extra tap if needed. Set the outer guard, private core and markers to zero. Recompute the gates. Aggregate prefix taps beyond the individual measurements are correct automatically, as are the odd powers, their redundant constraints, all further address gates and their copies. All local affine consequences pass, including the old scopes where we applied the literal before taking the affine hull. Thus each tested image still has a feasible trial whenever that literal is true after substitution. The local mechanism has no loss there. The probability cost above is superpolynomially small. Even with the public failure allowance removed, the conditional affine test alone therefore misses the needed uniform signed signal. Directly solving each six-name block recovers the old word immediately.

```sh
python3 -B experiments/an_excluded_address_on_one_signed_literal.py
```
