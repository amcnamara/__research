# Localizing the original affine residue before a parity split

December 15, 2026. Family 947. **Restrict the original affine support once.** A single forced bit can create arbitrarily many further independent equations. The [public word search](../experiments/one_initial_affine_support_before_public_parity_search.py) needs no charge for their ranks. In particular the [zero-affine restriction](one-hidden-deletion-along-a-long-parity-path.md) can be dropped at a parameter cost in the original rank.

## Input and theorem

Take the [single mixed quadratic input](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision). Among its [at most six readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md), require one satisfying the following hypotheses.

* Each occurring scope in the maximal list $H$ of cubic corner indicators has two forbidden settings. They differ on the two endpoints $u,v$, agreeing only on the trigger of selector $i$. The sum of their indicators is the product $`[x_i=b](x_u+x_v+e)`$ on Boolean bits over $`\mathbb F_2`$.
* Some $`F\subseteq H`$ spans the same cubic functions. There are low values $z$ and a deletion set $B$ of at most $k$ sites such that each corner of $F$ agrees with $z$ at most once outside $B$. Each component on sites with endpoint edges $uv$ has at most one deletion. Include isolated sites.
* The second graph joins monomials $`x_i x_u`$ and $`x_i x_v`$ for every product. Its connected components, called blocks, have at most $d$ monomials each. Let $Q$ be the span of the products, $A$ its full affine subspace of equations and $r$ the dimension of $A$. Let $U$ be the union of supports of the variable parts in $A$, and $`h=|U|`$.

Given the physical dimension, any spanning list of the mixed rows and bounds on $k,d,r$, `public` returns a checked zero or exclusion in deterministic time at most

```math
 2^{rd}(4d+6)^k\mathop{\mathrm{poly}}\nolimits(L),
```

where $L$ is the input length. The algorithm requires neither the generating clauses, deletion sites and orientation nor a cap on selector count. A consistent individual reading needs only $`2^{h-r}`$ initial assignments, using its actual $h,r$. Unsupported cases may return OPEN. The bound is a witness tool on a promise.

I compared local versus global affine consequences, signed coordinate identification, ElimLin and multistep guessing. Grant Courtois et al., [FSE 2012, Corollary 2 and Theorem 7](https://doi.org/10.1007/978-3-642-34047-5_18) as used in the [earlier projection test](affine-projections-pay-for-two-hidden-parity-selectors.md#comparisons-that-fix-the-decision), and Gaspers and Szeider, [Lemma 1, Claim 1](https://cgi.cse.unsw.edu.au/~sergeg/papers/backdoor-survey.pdf#page=13) for explicit deletion. The [affine alias test](the-hidden-horn-budget-after-merging-affine-copies.md#local-rank-and-global-cancellations) uses the sum of the local affine spaces per clause scope. Here those spaces are zero because the only same-scope difference has a nonzero quadratic part. The excess of the separate nonlinear ranks over their joint rank can still be large, even at $r=1$. Grant the explicit depth, enumeration and prior substitution comparisons from the [parent calculation](one-hidden-deletion-along-a-long-parity-path.md#public-information-and-cost). The issue after the first restriction is to find a charged branch without assuming that the remaining quadratic space has zero affine part. No priority claim.

## Restrict once and retain the original blocks

As in the parent calculation a product is hidden if both its corners belong to $F$. Cancellation of each cubic monomial requires taking both of the available corners or neither. Hence the hidden products span $Q$. On a hidden product, an undeleted selector triggers high, since otherwise both endpoints would have to be deleted. With both endpoints undeleted, their low values satisfy the required parity, since otherwise one forbidden corner agrees at both.

Each block touches at most $d+1$ sites. A sum of products is affine only when all quadratic contributions cancel separately within each block. Thus $A$ has a basis of single-block sums, giving $`h\le r(d+1)`$. Reject if $A$ contains one. Otherwise enumerate all solutions on $U$ by elimination, keeping the constants. There are exactly $`2^{h-r}`$. When counting the support take the union over the basis, even if other bases have much longer rows.

For each measured product $f$ in block $W$ there is a representation

```math
 f=g+a,\qquad g\in\mathop{\mathrm{span}}\nolimits\{\text{hidden products in }W\},\qquad a\in A.
```

Indeed in a hidden expansion, all terms outside $W$ sum to an affine function. Thus local vanishing of the hidden products implies local vanishing of every measured one **on assignments satisfying** $A$. Away from those assignments, comparing two inputs with equal values on $U$ still cancels the residue. No computation of $g$ is needed.

**A free endpoint identifies the disabling value.** Consider a measured product with selector in endpoint component $C$. Suppose the sites in $C$ touched by its block are undeleted. If either endpoint $u$ is outside $U$, the measured trigger is high. Compare the full low word $z$ with the word obtained by flipping just $u$. Here $z$ may be arbitrary on deleted sites. A block sees one unordered pair of endpoint components, possibly equal, since adjacent monomials share this pair.

* In a crossing block, all hidden selectors in $C$ are disabled at both words. Every hidden target pair in $C$ is aligned at both, since the flip is in the other component.
* In a block internal to $C$, a single flip cannot both activate an initially disabled selector and break its initially aligned target parity. The three sites of each product are distinct.

Thus $g$ vanishes at both words and $a$ is unchanged. A measured low trigger would change $f$ between the two words. This argument requires no solution and even allows $z$ to violate $A$. [Lean](../lean/FreeEndpointInALocalAffineTransfer.lean) checks the two gate cases and this last comparison in `crossing`, `internalBlock` and `highFromFreeEndpoint`.

## Search on one initial assignment

Keep a union $P$ of paid endpoint components, initially empty. The progress invariant is that every paid component has one deletion and that bit has been fixed. Other fixed sites can lie anywhere. Propagate all measured clauses to unit closure, including the initial pins and all later guesses. If an active selector has one fixed endpoint, the other is fixed too. A free selector with both endpoints fixed can only remain free when their parity holds. Use these facts throughout.

Make two kinds of requests on the **free unpaid** sites.

1. For each free unpaid selector, request that its trigger be disabled whenever at least one of its two endpoints remains free.
2. For every fixed active selector, paid or unpaid, request the target parity if the endpoints are free and unpaid.

An inconsistent block of requests offers all unpaid sites of that block, including already fixed ones. At least one is a deletion. For otherwise put every free site at low and keep every pin. All hidden products of the block vanish. A free hidden selector is undeleted, since a paid deletion would be fixed. A fixed active selector has either two free undeleted endpoints or two fixed endpoints satisfying the parity. The word respects $A$, so all measured products of the block vanish. The second requests follow. The first follow separately by the free-endpoint comparison. This contradicts block inconsistency.

If all local tests pass, take the components of the requested parity graph, including singleton free unpaid sites. A cycle of odd total offset refutes this branch because the selectors activating the edges are fixed. Otherwise each such component $X$ has two settings. In a conflict between two disabling requests on $X$, offer the sites of both end blocks in its endpoint component $C$ together with any one site of $X$.

If neither end block touches the deletion of $C$, the two requested values are low by the free-endpoint comparison. Suppose $X$ contains no deletion. For each requested edge in $X$, take a solution to just its block's requests. Keep all fixed bits. Assign the free unpaid bits of the block by that solution, overwriting $X$ at low. Set free paid sites low and complete unused bits arbitrarily.

Every free hidden selector in the block is now disabled or has both its targets fixed at a satisfying parity. This uses the invariant on paid sites, absence of deletions in $X$, and the local disabling requests everywhere else. Every active fixed selector has either fixed targets, two free paid targets at low, two targets in $X$ at low or two free unpaid targets outside $X$ satisfying the local request. There is no requested edge leaving $X$. Therefore the hidden products vanish. All bits of $U$ are still fixed, so the measured edge holds at low too. Doing this separately on each edge contradicts the opposite requests. Thus the deletion is in an end block or in $X$. In the latter case pinning one representative determines it on both branches by propagation, however long the path.

For each offered site try its possible values, moving its endpoint component to $P$. An already fixed proposal has just its current value. Return NO only after contradiction or NO on all values for a single proposal. Return any verified word. A cutoff on an unresolved conflict gives OPEN. At least one proposal preserves the invariant on every surviving child while paying one further deletion. The local list has size at most $d+1$, the path list at most $`2(d+1)+1`$. Depth $k$ suffices.

If all requests are consistent, choose any simultaneous solution on the free unpaid sites. All deletions are now fixed, either by these choices or by the invariant. The remaining free paid sites have a solution at low. Their hidden selectors are disabled, the unpaid free selectors from before the choice honor every disabling request, and the previously fixed active selectors have their parities satisfied as above. To find a solution without knowing $z$, try the remaining bits in order, keeping any value surviving unit propagation. On the promised branch, each such survivor extends because a residual unsatisfied hidden clause would still need at least two free literals, which cannot all be forbidden at low. Verify every returned word. The same argument as in the [path search](one-hidden-deletion-along-a-long-parity-path.md#completion-and-sound-exclusion) now proves soundness of every verdict and completeness on the promised reading, with one exclusion needed per initial assignment.

## Why a fresh support budget fails

Here are [the test families](../experiments/check_affine_cycles_on_the_hidden_monomial_blocks.py). Each implication is represented by both forbidden corners unless specified. All edges of a displayed parity triangle use the same selector.

First let $x=1$ require $`a=b,b=c,a+c=1`$. The sum of the three products is $x$. At $x=0$ require equality on each of $m$ disjoint fresh pairs. Delete $a,x$ and use reference zero. Each block has order at most three. The original affine rank is one, and substituting the single forced value leaves $m$ independent equalities. At $m=101$ the ElimLin stages are $1,101$ and it solves the whole input. Enumerating all solutions on the **new** support would cost $`2^{101}`$ trials for a full scan. The new algorithm needs one initial assignment.

Next make a triangle on $a,b,c$ with the first two equalities required for $s=0$ and $a=c$ required for $s=1$. The sum is $a+c$. For each fresh selector $t$ use a private middle site $w$ and require $`a=w,w=c`$ at $t=1$, then $a=c$ at $t=0$. Omit just the corner $`(t,a,c)=(0,1,0)`$ from the generating list in every copy. Delete $a,s$ at reference zero. The two products at $t=1$ sum to $t(a+c)$, so the product at $t=0$ is available by importing $a+c$ from the first triangle. It is unavailable from just the local hidden products. There are two initial assignments on $a,c$ for every number of copies, checked through $101$. One fully affinely mixed print with one copy returned a word of weight $30$ checked against all $238$ equations on $204$ physical bits.

## A connected comparison on the measured rows

Take the [odd chain with the two verdicts](one-hidden-deletion-along-a-long-parity-path.md#a-long-conflict-and-a-failure-with-two-deletions). Use its selectors $a,b,c$ and length $m$. Append $t$ disjoint fresh target triangles, each requiring two equalities and an inequality round the cycle at $a=1$. All force $a=0$, already the setting in the old witness. Keep all corners of the first and delete the first endpoint of its inequality from the Horn test, putting the other fresh bits low at zero. This brings the hidden budget to five. In every later triangle omit the inequality corner having both endpoints zero. Its product is recovered using $a$ from the first triangle. All reference requirements hold. In contrast, the full measured list requires at least one target deletion per odd triangle, since aligned low values would otherwise satisfy all three edges even if $a$ were deleted.

For the extended chain, continue each private command $`a=w_j`$ from leaf $`y_j`$ by $`w_j=p_j`$ under that same trigger, with $`p_j`$ fresh. The repeated pairs $`y_j w_j`$ are disjoint over $j$. Hence the prior repeated-pair cover needs at least $m$ sites. With $24$ triangles and $m=101$, the extended chain has $499$ old sites. The two trials both use four search nodes. The [substitution reader](removing-components-before-guessing-hidden-parity-sites.md) has residual ranks $`103,0,1,1`$ and declines at cap eight. ElimLin leaves unresolved quadratic rows after affine ranks $1,54$. A cheaper control succeeds here. Fix the forced $a=0$ and the earlier explicit deletion test succeeds with four further sites.

To preserve an obstruction **after** that substitution, use six triangles and attach the [equal-span comparison](how-many-horn-exceptions-can-the-hidden-cubic-span-conceal.md#prime-clauses-and-identical-public-coefficients) at the $m$ sites $`p_j`$. In each copy let $X,Y,Z$ be fresh, and let $E$ be shared among the copies. Add

```math
 X=1\ \Longrightarrow\ Y+Z=1,\quad Y+E=1,\quad Z+E=0,\qquad\space
 p_j=1\ \Longrightarrow\ Y+Z=0 .
```

Use zero reference on the new bits. Delete $E$ in the Horn test and omit the corner $`(X,Y,Z)=(1,0,0)`$ from each generating list. The other two products with selector $X$ sum to that first product. The endpoint component of $E$ is fresh. Each $`p_j`$ is an endpoint on the previous private path and a selector here. There is still at most one deletion per endpoint component, with six in total. On YES use $`X=p_j=0`$ and the old witness with $`w_j=a=0`$. NO persists by restriction. Even after fixing $a=0$, the full measured list needs a deletion at $Y$ or $Z$ in every copy by the two opposing target equations.

The block cap stays nine. In the chain each new path edge extends a block by one private monomial. Each added triangle has three monomials and a single quadratic dependency. On an odd triangle this dependency gives $a$, on a triangle with selector $X$ it gives zero. The products selected by $`p_j`$ have private monomials. Thus the excess of separate nonlinear ranks is $m+6$ in the joined case, yet $A$ is generated by $a$ alone. There are no extra measured corners. On every scope only the two monomials of the intended product are together in a block, and a difference of two distinct triple indicators on that scope determines its varying positions from its quadratic terms. In particular once those terms agree with the intended product the second corner is unique. An unlisted scope cannot supply its cubic term. The same check applies to the earlier isolated triangles.

The [sparse mixed entrance](../experiments/reading_triangle_components_before_a_physical_pin.py) received only dimensions and rows. It recovered the indicator lists before computing the maximal span list, then lifted and checked every YES on every original equation. The columns give counts of search nodes on NO and YES and the earlier [local affine alias reader](../experiments/reducing_aliased_coordinates_of_hidden_horn_constraints.py) at the actual hidden budget. The earlier substitution reader at cap eight left all eight open.

| Mixed trial | Physical bits | Rows | NO nodes | YES nodes | Prior alias decisions |
|---|---:|---:|---:|---:|---|
| Length five, one triangle, original private sites | 96,804 | 108,283 | 3 | 3 | Both |
| Length five, six triangles, extended private sites | 325,804 | 363,623 | 5 | 5 | Neither |
| Length seven, joined comparison | 1,097,554 | 1,223,133 | 5 | 4 | Neither |
| Shared passive ring from `56cf3d36c` | 6,276 | 7,091 | 63 | 6 | Both |

On the two joined arrays the earlier alias reader still declined at six after the one forced bit. Both ElimLin runs on the recovered products also stayed open. The two SHA-256 digests on the received integer arrays in NO and YES order are `8cf093e7af7b63650062d39a28e8173eafc3fa74f81dcb0ed96338906e584c6b` and `96c736c9e8b2910541e24749815f53b4e0020d341400540df54512666ade7ba8`. These checks distinguish specific tests. Explicit component depth after preprocessing and other algorithms could still be cheap.

At `782d8038f` a signed archive ran the new and parent Python checks. The new fixed-seed control retained $2552$ nonzero-rank lists, including $202$ with inconsistent affine equations. All $2194$ YES and $358$ NO agreed with exhaustive truth. It compared all $5621$ initial support assignments with direct enumeration and tested every certified charge on both branches where possible. The three new Lean declarations passed at trust zero without axioms on Lean 4.19.0. The unrestricted hidden witness question and the conditional class objective remain open.
