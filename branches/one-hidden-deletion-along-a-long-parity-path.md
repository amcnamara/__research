# One hidden deletion along a long parity path

December 15, 2026. Family 947. A bound on the connected components of the quadratic monomials suffices for witness search with **arbitrarily many selectors in an endpoint component**, provided the affine part vanishes and each endpoint component has at most one hidden deletion. A conflicting path may have unbounded length. One bit anywhere on it can determine the unknown deleted bit on both branches.

## Public information and cost

Use the [mixed single-map entrance](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) and [at most six old readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md). Give [`public(N,rows,k,d)`](../experiments/paying_for_one_hidden_site_on_a_long_forced_parity_path.py) the physical bit count, any spanning list of the affinely mixed equations and the two bounds. On at least one reading require the [paired corner promise](removing-components-before-guessing-hidden-parity-sites.md#what-the-receiver-can-measure).

* The maximal list $H$ of cubic corner indicators in the recovered span has two forbidden corners on each occurring scope. They agree only at the selector $i$, with trigger value $b$. Their sum over $`\mathbb F_2`$ is $`[x_i=b](x_u+x_v+e)`$. Call this a product. The first graph has sites for vertices and all endpoint pairs $uv$ for edges, including isolated selectors as vertices.
* Some $`F\subseteq H`$ spans the same space of functions. For some orientation $z$ and deletion set $B$ of size at most $k$, every corner of $F$ agrees with $z$ at most once outside $B$. Require at most one deletion per endpoint component. The receiver knows none of $F,z,B$.
* The span $Q$ of the products contains **no nonzero affine function**. The second graph has the occurring quadratic monomials for vertices. Each product joins $`x_i x_u`$ to $`x_i x_v`$. Each connected component, called a block below, has at most $d$ vertices.

The deterministic cost on input length $L$ is

```math
 (4d+6)^k\mathop{\mathrm{poly}}\nolimits(L).
```

The output is an original word checked on all rows or a proof by search that no zero exists. The receiver can abstain outside the promise. No arm removal condition is used. No bound on how many products meet a single site is needed.

Grant [enumeration of a hidden deletion set followed by unit propagation](the-hidden-horn-budget-after-merging-affine-copies.md#prior-comparison), the explicit deletion and bounded-arity backdoor comparisons in [the earlier three-selector test](charging-a-parity-split-with-a-third-pinned-selector.md#input-and-earlier-costs), and Dreier, Ordyniak and Szeider, [Theorem 19 and Corollary 20](https://repositum.tuwien.at/bitstream/20.500.12708/208047/1/Dreier-2024-Journal%20of%20Computer%20and%20System%20Sciences-am.pdf#page=17) on explicit component depth. In particular, independent pieces left after a few pins may be cheap. Here the orientation applies to an unknown spanning sublist. Enumeration costs an exponent of $L$ depending on $k$. The [earlier charged search](finding-the-external-component-in-a-hidden-parity-split.md) also needs the number of selectors per endpoint component as a parameter. The step below replaces that parameter under the additional hypotheses. No priority claim.

## Why measured products are local

A product is hidden if both its corners are in $F$. The hidden products span $Q$. Indeed to cancel the cubic term on a scope one must take both indicators there or neither. A word avoiding $F$ avoids $H$ by the span equality. Avoiding $H$ is also equivalent to vanishing of all the products, by disjointness of the two indicators on a scope.

In any expansion of a measured product as a sum of hidden products, the sum from every other block is affine because its quadratic terms must cancel separately. That sum belongs to $Q$, so it is zero. Thus **each measured product is spanned by the hidden products of its own block**. A block involves at most $d+1$ sites since adjacent monomials share a site. Their unordered pair of endpoint components stays constant throughout a block. The components can coincide.

Write low for $`x_j=z_j`$. An undeleted hidden selector triggers high. Otherwise both endpoints would have to be deleted, since one of the complementary forbidden corners agrees at any given endpoint. Also, on a hidden product with both endpoints undeleted, their low values satisfy the required parity. Otherwise one forbidden corner agrees at both.

## A bounded list of proposed pins

Keep a union $P$ of endpoint components, initially empty. Call these components paid. Run unit propagation to a fixed point using all corners of $H$ supported inside $P$ and all pins chosen so far. Contradiction is conclusive for the branch. The invariant needed only in the proof is that each paid component contains its one deletion and that deletion is fixed. The algorithm never needs its identity.

For each unpaid component $C$ make the following requests, recording their blocks.

1. Disable every measured selector in $C$ at every occurring trigger. Each request fixes its bit to the opposite value.
2. From each paid, fixed selector whose current value triggers a measured product into $C$, request its endpoint parity.

First check the requests from each individual block separately on $C$. If any are inconsistent, propose **all sites of that block in** $C$. At least one is a deletion. To see this, suppose none is. For a crossing block, substituting the low values in $C$ annihilates every hidden product in the block identically in its other component. Hidden selectors in $C$ are disabled and hidden target parities in $C$ hold. Thus every measured product vanishes identically after the same substitution. Both types of request hold, since each factor in the other component is nonconstant. For a block internal to $C$, translate its sites by $z$. Every hidden product is homogeneous quadratic. The measured products are too, so their selectors trigger high. A low trigger would introduce both linear endpoint terms. This proves the claim.

If every local test passes, take the graph on $C$ of only the requested parity edges, including singleton vertices. A cycle with inconsistent parity sum proves the branch impossible, since all the triggers on these edges are already fixed. Otherwise a parity component $X$ has two complementary settings. If two disabling requests prescribe opposite settings, propose

* the sites in $C$ of the two blocks issuing those requests, and
* one arbitrary site of $X$.

There are at most $`2(d+1)+1`$ proposals. To justify them, suppose neither end block contains the deletion of $C$. Both disabling requests are then low by the local argument. If $X$ contains no deletion, **every requested edge in it holds at low**, even if its own block touches a deletion elsewhere in $C$. Here is the needed transfer.

Fix such an edge and its block, crossing between $C$ and a paid component $D$. Choose a local solution to this block's requests on $C$. Overwrite just the entries in $X$ by their low values. On $D$ keep all fixed values and give all other bits their low values. Every hidden product in this block vanishes.

* A selector in $C$ is disabled, either by the overwrite or by the local solution.
* An unfixed selector in $D$ is undeleted by the invariant, so it is disabled. A fixed active one issues a requested equality. This equality cannot cross the boundary of $X$. It holds on the inside by the undeleted endpoints and on the outside by the local solution.

Block spanning now forces the measured edge at the low values. This contradicts the opposite requests along $X$. Thus either an end block offers the deletion directly or $X$ contains it. In the latter case **either value** of the proposed representative fixes the deletion by unit propagation once $C$ joins $P$. The two clauses of an active product propagate in either direction along its edge. A contradiction during this process also settles that child.

[Lean](../lean/DisablingAlongAnActivatedParityPath.lean) checks the overwrite implication `localTransfer` for arbitrary pin and edge sets and uniqueness along a forced path in `pinsTogether`. In the first lemma the premises are the hidden requests in the block. Satisfaction of those requests implies the measured edge by extending to $D$ as above. The block span argument and the search invariant are separate mathematical steps.

## Completion and sound exclusion

If no requests conflict, choose any simultaneous solution on the unpaid sites. There is an extension. Give the unfixed paid sites their low values. A remaining hidden clause wholly on paid sites is satisfied, since any residual unsatisfied clause would have at least two unfixed sites after propagation, all undeleted, and cannot forbid all their low values. Hidden unpaid selectors are disabled. A paid selector into an unpaid component either is disabled at low or has a fixed value whose active requests hold. Thus all hidden products vanish.

Find a word without $z$ by keeping those unpaid and fixed paid bits and trying the remaining bits one by one, keeping any value surviving unit propagation on all of $H$. When the deletion set has been fixed, any trial surviving propagation has a solution. Indeed every still unsatisfied clause of $F$ has at least two free positions, all undeleted, so their low completion works for $F$ and hence $H$. Check the entire word. If a greedy attempt fails on an uncertified branch, return OPEN.

At a conflict try the proposed sites one by one. For each, move its whole component to $P$ and try both bit values. Return a verified word from any child. Return NO for the node if **both** children for any one site prove NO. Exhausting the depth budget at a conflict gives OPEN. This makes all conclusive answers sound regardless of which proposals really paid. Under the invariant there is always at least one proposal whose two children either terminate or maintain the invariant with one more paid component. After $k$ payments no such conflict can remain. Induction proves completeness. Each node has at most $`4d+6`$ children and uses polynomial work including parity propagation and the local linear tests. Try all eligible readings, lifting any word through its old reading and checking the physical rows.

There is a weaker consequence for [choosing compatible arms](when-every-selector-arm-can-be-removed-separately.md). Translate by $z$. In any block without a monomial on two deleted sites, every hidden product has zero constant and zero linear coefficients on deleted sites. An undeleted trigger is high. A deleted trigger has two undeleted endpoints and their parity holds at low. The measured products inherit both coefficient properties. A low trigger at an undeleted site would therefore have both endpoints undeleted and parity aligned at low. Neither forbidden corner could then belong to $F$, since each agrees twice at low. But the cubic term on this scope requires at least one. Thus the number of selectors with **both** signs present is at most

```math
 k+(d+1)\binom{k}{2}.
```

This bounds the arm optimization parameter. A list of arms spanning $Q$ alone does not justify successful greedy completion on an arbitrary survivor. The path algorithm proves the word guarantee separately.

## A long conflict and a failure with two deletions

The [replay](../experiments/check_monomial_components_at_the_hidden_horn_budget.py) gives explicit families. In `path` take odd $`m\ge5`$, three selectors $a,b,c$, chain sites $`x_0,\ldots,x_{m-1}`$ and leaves $`y_j`$. Alternate $a=0$ and $b=0$ as triggers imposing equality on successive chain edges. Let $c=1$ require $`x_j=y_j`$ for each $j$. The selectors $`x_0,x_{m-1}`$ and all $`y_j`$ each command equality of $a$ to a fresh private site. Their triggers are high relative to the following reference. Put $`h=\lfloor m/2\rfloor`$. The low vector is one at $`x_j`$ for $`j\gt h`$ and at $`y_j`$ for $`j\ge h`$, and zero elsewhere.

For each possible triple of values of $a,b,c$, install a private triangle on $U,V,a$ with edges activated respectively by the corresponding values of $a,b,c$,

```math
 U=V,\qquad V=a,\qquad U+a=1 .
```

On the YES trial only, replace the last right side by zero on the triangle for $000$. These triangles exclude every triple on NO and allow $000$ on YES. In a partly activated triangle one can fill along a forest with $a$ prescribed. At $000$ take a constant chain and meet every private request by setting its target equal to $a$.

Take $F=H$ and delete $`a,b,c,x_h`$, in separate endpoint components. Every forbidden corner has at most one undeleted low, since the only chain or leaf equalities failing at low touch $`x_h`$. The two chain-end requests prescribe opposite values despite their blocks missing the middle site. On YES after pinning $a=b=c=0$ the activated path is the entire chain. The proposed list has three sites and misses the middle one. Either value at the representative propagates all the way through. Moreover all four deletions are needed in this reading. Each of the components of $a,b,c$ must be touched since both trigger signs occur. A clean chain component would disable both end requests and respect every incoming equality by the crossing-block argument, which is impossible.

Here the products have independent quadratic parts. Each private request has its private site, each leaf equality has its private $`c y_j`$, and alternating chain triggers have distinct monomials. Each triangle has its own $aU,aV,bV,cU$ with the last two paired respectively with $ab,ac$. Thus the largest blocks have order nine, from the last two stars over the eight triangles. The maximal corner list adds nothing. A new corner needs an existing scope by the cubic term. Its difference from a listed corner must have quadratic part supported on that scope. In each block an even number of monomials must appear. On each scope the only two monomials from one block are those of its product, so the difference can only be zero or the product by the zero affine part.

The largest trial has $326$ old bits including two idle bits. At $m=101$ the [substitution test](removing-components-before-guessing-hidden-parity-sites.md) has residual ranks $103,1,1,1$ and abstains at cap eight. The new search used $19$ nodes on NO and five on YES, also at lengths $5,9,25$. These are controls for the search rule. The explicit deletion test can use the original four deletions here.

For $m=5$ the [sparse physical reader](../experiments/reading_triangle_components_before_a_physical_pin.py) receives the dimension and rows, recovers an unordered cubic list and lifts the answer. Both permuted arrays have $`76{,}668`$ bits and $`85{,}806`$ equations, including mixed output rows. The NO and YES trials again used $19$ and five nodes. The earlier arm optimizer also succeeded, with three paid selectors and eight or one assignments tried. The checker evaluated the full YES word on every original row. The small [equal-span example](how-many-horn-exceptions-can-the-hidden-cubic-span-conceal.md#prime-clauses-and-identical-public-coefficients) with deletion costs one and two uses the general affine reader directly. It returned a word of weight $74$ on $804$ bits and $923$ equations in one search node. At seven copies, fixing the true deletion before testing the local tables made $28$ of the residual three-site exclusions consequences of binary exclusions, leaving $14$ prime. This initial experiment used the deletion name. The search above does not.

The fixed seed generated $1881$ accepted small lists with $1456$ additional measured corners beyond their supplied sublists. Exhaustive checks gave $1824$ YES and $57$ NO. A separate traversal verified both values of every proposal certified by the actual deletion or the propagation argument, across $2699$ local and $2239$ path conflicts.

**Why the one-deletion restriction matters for this rule.** Delete both $u,v$ of one endpoint pair. For each fresh selector $i$ require $u=v$ at $`x_i=0`$ and equality of a fresh private pair at $`x_i=1`$. Take $z=0$ and both corners of every product. Every retained corner passes the deletion condition. All monomial blocks have size two and the zero word works. But the two disabling requests at each isolated selector conflict. No request proposes a site of the deleted pair. After any two guesses and at least three selectors the search remains OPEN, checked at $3,8,32$ selectors. This defeats the proposed accounting beyond one deletion per component. It leaves other algorithms open.

At `61ab93019` the clean archive ran the Python replay and both Lean declarations at Lean 4.19.0 trust zero without axioms. The proof concerns witness search under the stated span and incidence hypotheses. It gives no general class implication.
