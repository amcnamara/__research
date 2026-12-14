# Matching the same graph edge through two unlabelled pad orders

December 14, 2026. The [scattered-coordinate reader](restoring-old-demand-zeros-when-graph-coordinates-are-scattered.md) obtained both answers in public edge order. That order can be lost. **The old cover verdict on a supplied pair is still determined if the arms share the physical permutation of graph coordinates.** In a reduced test the alignment uses exactly one shared name per edge. When even this physical correspondence is dropped, the same checks and words have distinct interpretations giving opposite answers.

## Information supplied

Use the [generated family](certifying-linear-check-support-at-both-demand-primes.md). At each prime give the physical checks and word, the public parameters and the collection of old-zero pad blocks, each as an unordered set of column indices. Give **no matching** of these sets to their public evaluation addresses. Give no other block boundaries. Allow arbitrary signs and coordinate permutations. Require that the physical names of all coordinates within true graph blocks are the same at the two primes, down to the internal slot. The signs may differ. Even the padding permutations need not agree.

The [reader](../experiments/common_old_zeros_from_unlabelled_scattered_coordinates.py) decides whether the two **old components** have no common zero. It also recovers the paired graph zero indicators indexed by physical supports. It does not find either supplied word, certify that the input was generated, or require a graph description. In particular one must distinguish an old cover from a current cover by the supplied words at every physical coordinate.

## Match before trying any evaluation address

At prime $q$ shorten the kernel to zero on the union of the given pads. This leaves $W$, consisting of private local rows and old words. Use the [systematic pair and annihilator calculation](restoring-old-demand-zeros-when-graph-coordinates-are-scattered.md#detecting-the-private-subspace-without-a-grouping) to obtain the private part and a systematic basis of its annihilator, on coordinates outside that union. Each basis functional $f$ lives in one true block. Its restriction to $W$ vanishes or is a nonzero multiple of one old symbol. In the latter case scale it so the first nonzero restriction coefficient is one. Group equal normalized restrictions. These groups correspond to individual graph edges, and to one repeated scalar across the free padding blocks.

For a group take the union of the supports of its basis functionals. A graph group lies in its edge block, of size $m$. In fact each active block contributes at least $`m/10`$ different functionals to its group. To see this, work in that block and let $I$ be the information coordinates of the systematic annihilator, one per basis vector. Adjust the signed old unit word by a private vector so it is zero outside $I$. Such an adjustment exists because the complementary coordinates form an information set for the private space. Indeed a private word supported on $I$ pairs to zero against every systematic row and hence vanishes. On $I$ the nonzero positions of the adjusted word correspond exactly to the functionals in the group. The earlier local zero bound gives the claimed size. The repeated scalar therefore has more than $`2m`$ functionals and a support larger than $m$. It is uniquely recognizable.

On a graph edge undo its two sign patterns and common permutation in the proof. The two adjusted words are constants 1 plus private vectors. The inner common-zero condition gives an internal coordinate where both private vectors vanish. Thus both adjusted words are nonzero there. The two support unions intersect in the same physical name. Different graph blocks have disjoint names. This proves a unique bijection, computable by `physical_signatures` and `match_supports` with just the **unions** of the zero pad columns. The individual pad sets enter only when reading the evaluation terms.

## An arbitrary accepted order suffices

Denote the two extension degrees by $`s_1,s_2`$, the lower degree count by $k$ and the upper row count by $`Ks_2+r`$ with $`0\le r\lt s_2`$. Read the latter from the full pad projection rank as before. On that projection alone enumerate assignments of at most twelve public seed addresses and use [two shortenings](recovering-evaluation-addresses-from-a-shortened-set-of-zero-pads.md) to extend each to the other pads. Both sets of $`K-3`$ frozen pads can be chosen there. All possible positions of a remaining pad are among the remaining public pad addresses. The genuine order is among the trials.

For a candidate bijection solve the two block-map systems on the pads as in [the labelled calculation](restoring-old-demand-zeros-when-graph-coordinates-are-scattered.md#recovering-two-separate-messages). Require that the two lists of images with the private rows form a basis of the same projected space. One genuine trial always does. The next argument concerns **every** candidate passing this basis test.

First work modulo private directions. Candidate lower symbols produce no true upper contribution. Indeed interpolate a lower input arbitrarily at a chosen pad and vanish at $`K+1`$ others. The actual upper polynomial then vanishes. The candidate lower image has full lower dimension, so equals the true lower space. Each block map on the lower symbols is therefore invertible, by surjectivity at that site. Express the lower component of a candidate upper lift through these inverse lower maps. This would be a map from the candidate upper to the candidate lower polynomial evaluations in the **same candidate order**. The [three-shift calculation](restoring-old-demand-zeros-when-graph-coordinates-are-scattered.md#no-mixing-from-the-upper-alphabet-to-the-lower) kills it. Now the upper lift also acts invertibly within its own alphabet. Thus both changes are separately invertible, with no cross term.

### What happens to off-pad evaluations

Semilinear fractional transformations already occur in the classical [Reed–Solomon automorphism problem, Dür, page 1](https://mat.univie.ac.at/~slc/opapers/sc14Sduer.pdf#page=1). Here each block initially permits a separate base-linear map, and the upper list can be clipped. Use the [surviving-power calculation](when-evaluation-orders-disagree-on-a-zero-pad.md#a-surviving-field-twist) in each layer separately. Its hypotheses hold on this complete public pad set at either prime. Write $b$ for the number of complete coefficients, $`n=b-1`$, and $E$ for the alphabet. For a candidate message $f$ on the complete degrees the true polynomial has the form

```math
 g_f(X)=C(X)\sum_{j=0}^{n}\sigma(f_j)V(X)^{n-j}U(X)^j ,
```

where $`U/V`$ is fractional linear and $`\sigma`$ a field automorphism. This follows from the polynomial identities at the pads alone. They determine the polynomial, so the formula applies at all true points, including those outside the observations. Only one power can survive since two would compare a nonidentity power with a fractional map on the public pad set minus at most two points.

On a complete list, $C$ is a nonzero constant by the degree bound using a nonconstant one of $`U,V`$. On the clipped upper list $C$ has degree at most one. For every allowed $`a\ne0`$ at the final degree, interpolation from the pads gives

```math
 V g_{aX^b}=C U^b\sigma(a).
```

If $V$ were nonconstant it would divide $C$. The complete input $f$ constant would then give an arbitrary leading coefficient at degree $b$, violating the proper prefix. So $V$ is constant. A nonconstant $C$ is ruled out by the complete input $`aX^n`$ with unrestricted $a$. The change is affine on the evaluation points in this case.

Consequently each true position acts on the fitted coefficients through a single projective point at each layer. Different true positions give different points within that layer. At a pole on a complete list use the last coefficient as evaluation at infinity. Allow the entire projective line at each prime and layer, even when the recovered point is outside the printed address list. The two layers need no mutually consistent point names.

## Recover one reading by two cancellations

Choose a normalized basis functional $f$ from a graph group. On any physical word it reads its old value plus two unknown base-linear contributions from the corresponding evaluations. Find two triangles through this edge sharing only the edge, using dependencies among normalized restrictions, as in the [labelled test](restoring-old-demand-zeros-when-graph-coordinates-are-scattered.md#locating-each-measured-direction). In each relation the coefficient of $f$ is one. The resulting functional kills $W$. Evaluate it on arbitrary lifts of the fitted coefficient basis, obtaining its linear form separately on each layer.

Within each layer this form is supported at at most three projective points. Its splitting there is unique, since six evaluations are independent by interpolation. A projective point common to the two splittings can only belong to the chosen edge. If the contribution there is nonzero, it occurs identically in both splittings. Otherwise the intersection is empty. Subtract both recovered contributions from the reading of $f$ to obtain its old value up to a fixed nonzero scale. This uses the same observed $f$ in both relations. The two arms can choose different functionals using their already matched groups.

For the repeated scalar, choose $f$ in that group. For any $`2m+1`$ distinct group members $h$, split the difference $`f-h`$ in each layer. At each possible point take the majority contribution as an entire linear form, counting absence as zero. At most $m$ of the chosen functionals come from the block mapping to that point. Hence this majority equals the contribution of $f$ everywhere. This step avoids a correspondence between the padding layouts. With shared pad blocks it also suffices to use differences from representatives of two other owners.

The verdict requires both padding scalars nonzero and at least one nonzero reading in each matched graph pair. This procedure uses the two supplied words and empirical supports only. It is invariant under all admissible choices of pad order.

### Splitting a linear form

The usual syndrome calculation uses an error-locator polynomial, for example [Zeh, Gentner and Augot, Section III.A](https://arxiv.org/pdf/1110.3898#page=2). Here is the exact homogeneous version used by `splitter`. Work first on the complete part of the list. Regard it as homogeneous binary forms of degree $n$. For the measured base-linear functional $v$, solve over the base field for all homogeneous cubics $p$ over $E$ such that

```math
 v(p h)=0\quad\text{for every homogeneous }h\text{ of degree }n-3.
```

Since $`b\ge6`$, these multipliers $h$ interpolate freely at three projective points. At any nonzero contribution one must have $`p=0`$ there, because multiplication by a nonzero field value is invertible. Conversely these vanishings suffice. Their common roots are exactly the support. Indeed a product of the corresponding linear factors can be completed to degree three without vanishing at any specified extra point. The zero functional has empty support.

Evaluate the cubic basis over the entire projective line, then solve once for the contributions on the full coefficient list. At a clipped degree a contribution cannot be hidden solely on the prefix, since the point is finite and constants already realize all field values. This also proves uniqueness on that list. The alphabet enumeration costs $`q^{O(m)}`$, polynomial in the displayed length for the given logarithmic block size. The at-most-twelve-label enumeration, block-map solves, pair and triangle enumeration and scalar majority are polynomial as well.

## Signed checks

The [implementation and checker](../experiments/check_scattered_common_zeros_across_a_pad_automorphism.py) at `375b9cc9b`, `ead593df3` and `cfb435c5c` use the six oriented edges of a four-clique, fifteen zero and fifteen nonzero-eligible padding positions per arm, and ten coordinates per position. Both layers have six complete coefficients. The reader obtains only unordered pad sets and a supplied word at each prime. The finite permutation places successful seed choices first to keep the run short. In the final version the quinary free pads are scattered even across different ternary zero pads.

Before fitting any address, the graph groups have four visible coordinates each. The two private rows vanish on internal positions $`\{6,7,8,9\}`$ and $`\{2,3,4,9\}`$, respectively. Each of the six matches has exactly one common physical name. Shifting the second zero set to $`\{2,3,4,5\}`$ destroys the simultaneous-zero hypothesis. No support then meets its partner. This defeats this matching rule, leaving other uses of the checks open.

The fitted ternary order is translated by a unit step relative to truth. The quinary order is unchanged. All 50,625 old coefficient pairs with sampled new terms returned the correct verdict, including 17,472 covers. The separate locator controls verify 192 decompositions, including clipped final coefficients, absent contributions and poles on complete lists.

**If the graph permutations too are independent**, the ternary translation is a genuine alternative on this reduced instance. Use the directed edge order

```math
 (01,02,03,12,23,31).
```

Cycling vertices 1, 2, 3 acts by adding 1 to the low ternary address digit. Each padding run is also closed under this translation. Rotate the local rows and multipliers, and substitute $`X+1`$ in both ternary polynomials. The measured check basis remains identical, and the checker regenerates every one of the 81 ternary words exactly. The quinary input stays fixed. The alternative changes 8,832 of the joint verdicts on the same measured inputs. This counterexample concerns the reduced construction. It makes no assertion that the full parameter schedule admits the same independent ambiguity.

[Lean](../lean/CommonSupportInScatteredOldMeasurements.lean) at `98e069e5f` checks the intersection from the two adjusted representatives, the resulting edge identity and the intersection of two separated supports. The remaining arguments above use the generated-family promises. The signed archives passed the Python tests and Lean 4.19.0, Mathlib `c44e0c8ee` at trust zero with warnings as errors.
