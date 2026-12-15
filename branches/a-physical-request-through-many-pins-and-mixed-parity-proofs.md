# A physical request through many pins and mixed parity proofs

December 15, 2026. Family 947. On the [three-site selector construction](after-every-singleton-and-selector-test-the-word-can-still-encode-sat.md) there are satisfiable inputs with a **specified wrong physical bit** that survives a linear budget of joint local tests, even after the triangles and all original signed clauses are supplied. The linear scale is the number of old signed variables. This grows as the cube root of the physical dimension. One selector retaining both signs suffices to span. The actual Horn deletion budget grows linearly on the same old scale.

There is a further proof-size comparison. Assuming [Pang v2, Theorem 1.1 and Remark 1.2](https://arxiv.org/pdf/2610.00837v2#page=2), even adding separate tests by syntactic resolution over fixed-degree polynomials with exponentially many nodes at a sufficiently small rate does not eliminate that bit. We specify what such a test may report. This bound includes arbitrary affine changes of the physical inputs in characteristic two, with the requested coordinate carried along. An arbitrary change may turn that request into a dense affine equation. To keep an actual bit simply preserve its coordinate or its complement.

This concerns particular means of ruling out a choice. The other choice really extends, and there is a direct structural comparison on finite measured instances. There is no hardness conclusion for general decision procedures.

## Comparing the available information

Use the [switched alphabet of order 29](preserving-each-witness-on-cubic-matching-expanders-of-prescribed-girth.md#a-constant-gap-or-one-wrong-triple) followed by the [one majority literal comparison](a-false-majority-bit-on-the-original-signed-matching-clauses.md) at `901b904ee`. At fixed girth let $n$ count letter groups and $M$ count the signed Boolean variables. Then

```math
 M=\Theta(n),\qquad h=\lfloor n/2^{40}\rfloor,\qquad H=\lfloor h/8\rfloor .
```

For arbitrarily large such inputs the marked majority must be one in every solution in its original orientation. On the switched branch, every local section for the colour of the switch instead gives zero. Grant the [real and integral closure kernels, projections and dynamic field vectors](one-false-pin-for-local-real-and-dynamic-field-tests.md#closed-sets-and-two-way-elimination). A signed name has a declaration on at most three letter groups. This includes a gate with a constant answer whose verification needs its inputs. Fix a simultaneous filling section for all colours. Each original clause holds on every legal assignment of the closure of the declarations it uses. Every real-supported choice has a legal preimage. This is an existence family, with no algorithm assumed to find the hostile targets.

Apply the [one paid selector reduction](after-every-singleton-and-selector-test-the-word-can-still-encode-sat.md#exact-cost-one) to those proper signed triples. Use two idle old positions, a common guard, two complementary ports per old signed variable, two helpers for each such site, and a triangle per resulting clause. With $r=1+2M$ guard and port sites and $m$ resulting clauses, there are $b=2+3r+3m$ old coordinates in the activation map. Each port pair is forced complementary even though the guard is free. The first port of an old variable is on when that variable is zero. Hence its required value or its complement expresses the specified false majority. It is a single bit. Name it $`p_0`$ in the physical construction below. The true matching and any compatible colour filling give the other answer by the old section. The optimum sign cost is one and the deletion cost is $r+m$.

For clarity, the two helpers of a path correspond to the **two signs of its middle**. In the section set the guard and idle sites to zero, the ports to their actual values, and each helper to its triggering literal. In each triangle with its three false-literal indicators $`h_1,h_2,h_3`$ use

```math
 (u,v,w)=((1-h_1)h_2,h_2,0).
```

Thus every old coordinate of the activation map uses at most two signed variables. The [monomial section](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) adds pairs, triples, fixed anchors and free slack. Choose slack zero unless specified. Every resulting coordinate is a function of at most six signed variables, hence at most $18$ groups. For a row whose value claims a clause holds, include the signed input triple needed to check it. The four products for one occurrence vanish on this section on a legal domain by the clause itself. Each of their forbidden indicators then vanishes separately. Consequently the entire activated input, including the original signed rows if revealed, vanishes on the corresponding legal records. This uses the switch branch and its local records throughout, without claiming a global assignment.

### When a physical column is too large

A short forward description need not give that same bound. In the [previous two-term shear](../experiments/check_dependent_parity_squares_on_mixed_quadratic_rows.py), the physical bit after the first $r$ old source positions, with the first two old idle bits fixed, equals their entire XOR plus an offset. The [inverse check](../experiments/check_the_same_requested_pin_in_masked_triangle_equations.py) reaches $512$ columns. On independent inputs this function depends on all $r$ arguments, and its multilinear representative over any odd prime has degree $r$ by the product formula for parity. This is a limitation on charging the full-cube representation. It does not assert independence of complementary ports or of the legal source records.

Use the following actual mixing for a joint test of **all physical names**. Set

```math
 N=3+b+\binom b2+9\binom b3 .
```

Keep the two anchors, the center bit and the marked port unchanged. Use one inactive slack from an idle triple as a bit $s$. For every other old site, helper, pair, triple and slack add $s$ to the corresponding physical bit to obtain its hidden value. This invertible shear is its own inverse. Set $s=0$ on the chosen section. Randomly permute all physical positions and all equations. Each physical bit has the same dependency bound on the section. Every quadratic input equation reads at most $12$ positions, including the mask, the center, a slack and at most eight monomial names. We may therefore supply its exact violation indicator over every field. The same file also admits a different hidden parametrization where the inactive slack equals $s$ plus an arbitrary sum of old sites. Its only occurrence is multiplied by the center. Adding the corresponding star equations restores the same row. A long inverse for that particular slack convention is immaterial because the choice of free slack in a section is ours.

For arbitrary input mixing, each physical coordinate on the zero-slack section still has a binary polynomial of degree at most six on the $M$ signed bits. It can have many terms. For this generality we permit the original physical names and equations in the **binary** proof systems, and keep the other tests on the signed and recovered local names. A physical name whose section is known to depend on at most six signed bits can be used locally too. Keep the transferred equations explicit when giving the recovered names. Dense binary combinations of true canonical equations have zero field vector by linearity. A global field conversion of a dense binary parity is outside this model.

## A joint budget

Fix $`P\ge2`$ bounding the primes used by the additional resolution tests. Use the following deliberately loose budgets, for sufficiently large $n$.

```math
 T=\left\lfloor {H\over4096P}\right\rfloor,\qquad D=256PT.
```

1. Grant the [joint rules](one-false-pin-for-local-real-and-dynamic-field-tests.md#the-proof-rules-and-the-common-budget) on the local names just specified. Allow consistent probabilities, consistent mass-one signed integer tables supported there, pruning, real positive semidefinite moments tested by functions of at most half the table width, multilinear polynomial calculus in any fields, and their local exchanges. Allow table width, interface width, field degree and extra cumulative pins up to $T$ each. Give the initial wrong bit for free. As there, require tables to cover interfaces, and charge the actual degree of imports used within a proof. Allow all binary physical names as above.
2. Also allow fresh attempts to delete a local tuple on at most $T$ positions by refuting it in a single prime's syntactic polynomial resolution. Such a call gets the inputs, current pins and local exclusions already made. It can receive earlier equations in that prime at the allowed bottom degree. Its only exported information is a refuted local tuple, with the empty tuple expressing contradiction. Each call may have fewer than $`\exp(cn)`$ nodes for a sufficiently small constant $c$ determined by the family, $P$ and the fixed bottom degree. The same bound holds for a joint DAG counted as one call. We allow repeated calls. No new long derived disjunctions are passed for free between calls.

### Why local messages keep the same support

Use the signed source's legal records, fixed filling section and [common vector construction](one-false-pin-for-local-real-and-dynamic-field-tests.md#a-shared-target-for-all-degrees). Retain exactly the projections of legal assignments extending the current fixed base. A supported pin has some legal preimage on the enlarged closure. Fix such a preimage for all subsequent operations. Consistent real and integral tables and moment positivity follow by evaluating the actual local functions there. No conditioning on a nonzero signed mass is required.

For field lines, work on the $M$ original signed bits. For each named bit use its Boolean polynomial on the section. Interpret monomials termwise in the closed-set vector space. Every product involving at most $d$ names expands into a sum of monomials on at most $6d$ signed bits apiece. In the binary case this applies even to a product of long parities. Each term uses at most $18d$ groups. After a cancellation the next line uses its actual degree. To multiply a vector-zero line by a name, use its polynomial term by term. Each term brings at most six extra signed bits. For each common tag the intersections of the enlarged closed domains contain that tag, the pinned base and the extra groups. Thus the products of each tag entry have identical vectors in either domain. All cancellations persist, precisely the [source multiplication argument](a-false-majority-bit-on-the-original-signed-matching-clauses.md#why-the-bounds-do-not-change). Boolean reductions are legitimate because the maps are Boolean functions on the entire cube. Initial binary equations under arbitrary input and output mixing have vector zero by cancellation to the original equations before testing.

For a field line supported on the local interface, all its terms can be evaluated in one closed domain. Injectivity there forces it to vanish on every retained tuple. Thus local communication preserves the same witnesses. A consequence learned before additional pins is valid on the restricted support, and the derivation can be replayed there. For a separately tried tuple of width $w$, with $a$ previous pins, the two bounds needed for table width $k$ and field cap $d$ are

```math
 \begin{aligned}
 18(a+w+\max\{k,d+1\}) &\le H,\\[0pt]
 18(a+w)+3(D+1) &\le H .
 \end{aligned}
```

Both follow from the chosen constants. The first covers the ordinary joint test and transfer of already learned lines. The second will apply to a proof **over the signed variables** after all auxiliary names are eliminated.

### Adaptive binary probing

For the binary subroutine alone, a branch on any affine form, including an arbitrary parity, costs one degree to combine. More generally if both values of a probe $g$ of degree $j$ derive the same line at degree $d$, multiply the proof on the zero side by $1+g$ and the other by $g$. The extra axiom vanishes in each case. All other inputs can be multiplied within degree $d+j$. Multiplication in a derivation commutes with this extra factor in the Boolean quotient. Adding the two outputs gives the result. This uses degree after simplification, including at a degree fall. Consequently binary nested case proofs of depth $t$ using affine tests and ordinary lines of degree $d$ suffice only if a degree $d+t$ proof could work. Conclusions within the cap can be reused. In particular $d+t$ at most $T$ does not refute the false request even when the forms involve every physical name. This does not allow an unrelated real or integer oracle at a leaf conditioned on a dense parity.

[Lean](../lean/JoiningTwoProbesOnTriangleWitnesses.lean) proves the binary one-step rule, then composes it with the [bounded substitution theorem](../lean/QuadraticGuardSubstitution.lean) at degree six, given the projected input axioms. It also checks the arithmetic bounds above and the next input-width comparison. The asymptotic source and proof-size theorems are separate.

### A larger binary proof can reuse earlier lines

Use the [global syntactic substitution](shared-gate-names-in-native-polynomial-resolution.md#removing-the-dependence-on-the-number-of-gate-names) for a different class of axioms. Fix a purported deletion of a supported tuple. Enlarge the pinned base by its legal preimage. The previous argument still applies. Let $p$ be the chosen prime and $s$ a fixed bound on each individual displayed polynomial's degree. Keep ordinary polynomial representatives for the section, and substitute **formally** into a syntactic $`\mathrm{Res}(\mathrm{PC}_s/\mathbb F_p)`$ proof. In characteristic two every physical name has degree at most six by affine mixing. For another prime we use only local names, including all physical names in the stated mask construction. They also have degree at most six over the signed bits since they use at most six bits each.

Syntactic side clauses, linear combinations and products are preserved with degree $R=6s$. With multiset lines this is direct. With set lines restore at most two side disjuncts colliding with the distinguished premises by weakening. The node count goes from $S$ to at most $3S$. Give the projected Boolean disjunctions for the eliminated variables as input axioms. Their product is zero after multilinearization even when the ordinary polynomial product is nonzero.

For the rest of the projected input use actual equations, pin literals, the local tuple exclusions as disjunctions, and any already certified equations of degree at most $s$ in this field. To specify a bounded local predicate one may exclude each forbidden tuple separately. A raw binary row may be supplied as a single degree-two equation, or under the bounded mask as exclusions. The total degree of the disjuncts in any one input, before substitution, is at most $T$ for all sufficiently large sizes. Thus the input parameter in Pang's Remark 1.2 satisfies

```math
 W\le6(p-1)T,\qquad 8W\le D .
```

Each projected input product after multilinearization has zero vector on the enlarged base. This follows from truth on retained local tuples for an exclusion or pin, and vector cancellation for an already derived field equation. It need not be a formal identity on all signed inputs. The projected system, now on just $M$ variables, admits no ordinary polynomial calculus refutation at degree $D$. Indeed each ordinary line can be reduced modulo the Boolean axioms for the vector argument. Multiplication by **one** signed bit uses the second budget bound, and one has nonzero vector. For large sizes $`D\ge32(p-1)^2R`$. Apply [Pang, v2, Theorem 1.1](https://arxiv.org/pdf/2610.00837v2#page=2) to obtain

```math
 \log(3S)\ge {D\over32p^2R}\space
 \left({D\over16M}\right)^{(p-1)R}=\Omega(n).
```

The constant is uniform over the declared prime range for fixed $s$. Choosing a smaller positive rate for the oracle size cap contradicts this inequality. Therefore every new deletion preserves all the local witnesses. No bound on the number of prior local exclusions enters this calculation. Using the physical dimension $`N=\Theta(n^3)`$ instead of $M$ on the right would lose the exponent. The extra step beyond the earlier gate comparison is that even nontrivial imported facts, pinned after earlier learning, have zero vector in the **new** projected input.

This proof uses the syntactic rules of the cited preprint. It does not bound semantic resolution, unrestricted changes of field, repeated introduction of arbitrary new predicates, or an algorithm that reconstructs a different tractable structure from the public equations. For the comparison against multivariate cryptanalysis grant [ElimLin, linear span extraction and multistep guessing](affine-projections-pay-for-two-hidden-parity-selectors.md#comparisons-that-fix-the-decision). Combining two low-degree child proofs is distinct from excluding a branch by unguided search or by a separate structural argument.

## Original inputs and a structural bypass

The [mask reader](../experiments/reading_triangle_components_before_a_physical_pin.py) receives just $N$, the sparse unordered coefficient rows and the requested physical literal. It assumes the shared-mask family above. The sole equation with a constant gives the two anchors. Exactly one of the two has a one-product star edge to the center. Among products through the center, its unique most repeated partner is the mask. The remaining single bare edge besides the anchor and mask edges identifies the requested port. The two anchor equations force the center to zero. Removing the mask terms in each definition now reads a monomial wire as the product of two preceding wires, checked back against its full expansion. The old names are the inputs without definitions. Each nonempty star tail has exactly one triple, with parent submonomials ranging over all supersets of the positive positions of the forbidden corner. Intersection reads those positions. The code checks the entire tail. This argument can equivalently set the mask to zero by preserving all old hidden bits and changing the free slack.

The receiver considers both data and pin. It finds the middles of paths in the endpoint graph and exhausts the other middles. Three activated edges of an odd triangle exclude a trial. On a surviving trial the two helpers on each path can follow their signed variables, and the remaining equations are affine. It checks the lifted physical word against every input row. This enumeration is exponential in the number of paths.

[Two complete inputs](../experiments/check_the_same_requested_pin_in_masked_triangle_equations.py) forbid seven out of eight source assignments, leaving either $7$ or $6$ in binary order. They have the same shuffled coordinates and seed $71591$. Their $80$ old sites give $`742{,}683`$ physical bits, $`828{,}002`$ rows and $`1{,}827{,}861`$ nonzero coefficients each.

| Surviving source word | Physical site | Request zero | Request one |
| --- | ---: | ---: | ---: |
| $7$ | $100138$ | YES in $45$ trials | NO after $64$ |
| $6$ | $100138$ | NO after $64$ | YES in $21$ trials |

The same masked layout at $108$ physical bits was checked against the general full-polar recovery on all $256$ combinations of source assignments and one forbidden corner on a fixed scope.

### Both signs of the marked majority

There is a much cheaper method on the finite examples from the signed comparison. For this test the [second receiver](../experiments/unpacking_the_false_matching_pin_from_three_site_components.py) gets **only the measured signed corner triples**, the count of sites and the requested literal there. Names, signs and row and slot orders are scrambled. No source clauses, squares, pairings or role lists are given.

Pair corners by identical support. Their common bit names the trigger. The path middles are the original ports and guard. In a triangle each edge has one incoming trigger from a path middle. The three triggers taken together demand an inconsistent parity cycle. Read this single forbidden triple of path middles. This works under arbitrary site flips because the parity around a cycle is invariant. The universal guard has strictly highest occurrence count on these sources, $4M$ against at most nine at a port. After dropping its position, its clauses group into four per complementary pair with both guard signs present on each forbidden port assignment. Each pair has exactly two forbidden assignments with the same parity, so collapse the pair by the other parity. This recovers the ordinary signed source up to flips and permutations, with the original request. For the return, set the guard arbitrarily, restore ports and helpers, and change an inactive edge of each odd triangle to make the constraints consistent. Verify every corner.

Apply the [previous matching reader](../experiments/reading_three_girth_ports_from_the_signed_rare_rows.py) to those clauses. For each cover, fixing the rare names leaves one legal filling on each occupied triple. The cyclic clause then forces the requested majority. Unit propagation from the rare bits alone need not find those internal two-bit consequences. The check uses the actual legal triples before propagating. All twelve covers force the opposite of the request on each input, while a full lift of every cover passes all the measured corners.

| Incidence girth | Signed clauses | Measured sites | Corner triples per input | Two wrong requests |
| --- | ---: | ---: | ---: | ---: |
| $8$ | $28665$ | $395582$ | $2339064$ | $-13588$ and $290615$ |
| $10$ | $65520$ | $904181$ | $5346432$ | $-240308$ and $497104$ |

These [four measured inputs](../experiments/check_one_majority_bit_after_all_activation_names_are_scrambled.py) use seeds $37,38$ from the [signed test](a-false-majority-bit-on-the-original-signed-matching-clauses.md#checking-the-premises-and-the-original-rows) followed by the fresh scrambles in the checker. Their physical dimensions would be $92853418413525696$ and $1108807381542684204$. These ambient lists were not materialized. The numerical upper comparison concerns the finite capped instances. It gives no such reader for every switched expander. The asymptotic lower concerns the inference systems above, independently of the finite cap sizes.

### Reproduction

From the repository root with Python 3 and NumPy, run

```sh
PYTHONPATH=experiments python3 -B experiments/check_the_same_requested_pin_in_masked_triangle_equations.py
PYTHONPATH=experiments python3 -B -c 'from check_one_majority_bit_after_all_activation_names_are_scrambled import run; run(8); run(10)'
```

For the Lean check use Lean 4.19.0 in the companion checkout with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Put a temporary output directory on `LEAN_PATH`. Compile `BinaryPinSubstitution`, `DoubleGuardReadout` and `QuadraticGuardSubstitution` in order with `lake env lean --trust=0 -DwarningAsError=true --root=/absolute/path/to/lean -o /temporary/output/Module.olean /absolute/path/to/lean/Module.lean`, replacing `Module` each time. Run `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/lean/JoiningTwoProbesOnTriangleWitnesses.lean`. The declarations `under`, `both` and `transfer` use `propext` and `Quot.sound`. The arithmetic lemma `jointPinBudget` also uses `Classical.choice`. No priority or class conclusion is asserted.
