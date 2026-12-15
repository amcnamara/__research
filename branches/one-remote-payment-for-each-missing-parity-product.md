# One remote payment for each missing parity product

December 15, 2026. Family 947. **One extra search step per missing dimension suffices.** A hidden presentation can omit the only forward implication inside a long conflict chain, even though neither end block loses anything. The search can pay for that implication by fixing just one of its two remaining sites. A local conflict may instead need a joint pin on two sites.

## Public decision

Take the [mixed quadratic equations](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) and their [at most six readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md). The [new reader](../experiments/charging_one_hidden_corner_per_missing_product.py) takes the physical dimension, spanning rows and bounds $k,d$. Require one reading on $n$ old sites with these properties.

* Every scope in the maximal list $H$ of cubic corner indicators has two forbidden corners with just the selector value in common. Their sum is the product $`[x_i=b](x_u+x_v+e)`$ over $`\mathbb F_2`$. Its vanishing enforces both clauses.
* A sublist $F$ spanning the same functions has a low word $z$ and deletions $B$ with $`|B|\le k`$. Every forbidden corner of $F$ agrees with $z$ at most once outside $B$. None of these data are supplied. **Any number** of deletions may lie in an endpoint component.
* Join the two quadratic monomials in each product. Each connected block $W$ has at most $d$ monomials. Allow arbitrary affine rank.

Write $`Q_W`$ for the local span of the full products, including constants, $`T_W`$ for the span of those with both corners in $F$ and $Q$ for the sum of the measured spaces. There is a public deficit $t$ and a potentially smaller hidden loss $s$,

```math
 s=\sum_W(\dim Q_W-\dim T_W)\ \le\ t=\sum_W\dim Q_W-\dim Q .
```

Indeed each measured product expands through $F$ with cubic coefficients cancelling on every scope separately. Only pairs can appear. Hence $`\sum_W T_W=Q`$. The [local rank calculation](one-missing-parity-product-on-a-cycle-of-measured-blocks.md#what-the-ranks-certify) computes $t$ by elimination. Discarding affine terms before this calculation would always give zero for the monomial partition.

On input length $L$, deterministic witness search or exclusion costs at most

```math
 (8d+2+2\lfloor\log_2(2n)\rfloor)^{k+s}\mathop{\mathrm{poly}}\nolimits(L).
```

One can replace $s$ by $t$. The logarithmic factor still gives fixed-parameter time, since $`(\ln(2n))^r\le r!(2n)`$ for nonnegative integer $r$. Run all eligible readings by increasing allowances $`k+j`$, skipping those with $`j\gt t`$. The first valid reading finishes by $`j=s`$ or earlier. A budget of $n$ suffices even by counting free sites, since each offered split fixes at least one. Return a verified lift, a sound refutation or, for an insufficient cap or unsupported input, possibly OPEN.

Grant [Gaspers and Szeider, Lemma 1, Claim 1](https://cgi.cse.unsw.edu.au/~sergeg/papers/backdoor-survey.pdf#page=13) for an explicit clause list and [Aspvall, Plass and Tarjan, 1979, Theorem 1](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf#page=2) for explicit binary implications. The [prior comparison with multivariate quadratic algorithms](recovering-choice-paths-after-every-parity-is-eliminated.md#why-the-usual-algebraic-comparisons-give-different-costs) and the [hidden entrance](bisecting-the-remaining-implications-on-a-hidden-parity-presentation.md#input-output-and-comparison) are unchanged. The earlier single double-payment and arbitrary multiplicity searches required zero affine rank. The positive-deficit search at `d631786a8` used one deletion per endpoint component. This is a tool for the combined promise. Priority is open.

## Completing the proof basis

For the proof only, extend a basis of $`T_W`$ to a basis of $`Q_W`$ using measured products of that block. A chosen new product already has **one** corner in $F$, since its scope's cubic coefficient must occur. Add its other corner. Write $P$ for the set of added scopes and $`F^+`$ for the supplemented list. We have $`|P|=s`$. Every block now has full local span. No sign promise is made for a new corner. It may agree at all three sites.

For a set $U$ of fixed sites count

```math
 R(U)=|B\setminus U|+\left|\{C\in P: |C\setminus U|\ge2\}\right|.
```

A pin followed by propagation cannot increase this count. A new deletion pin, or reducing even one counted scope to at most one free site, decreases it. [Lean](../lean/OneChargeForAnExtraParityCorner.lean) checks the strict inequality in `strictCredit`. This strengthens the single-site measure in `PinningTheEndpointsOfAnUnknownParityLink.pinCredit` by charging the surviving scopes only once each.

Use [the previous node computation](bisecting-the-remaining-implications-on-a-hidden-parity-presentation.md#what-can-be-requested-locally). Propagate every measured clause to unit closure. In each block keep the residual binary clauses $`E_W`$ and request units $`D_W`$ disabling all triggers of three-free-site products. An inconsistent binary system alone proves exclusion. A failure upon adding the local units produces a local split. Otherwise save all locally forced literals as requests, recording their issuing blocks. Remove local arcs touching a forced site. The remaining graph has genuine implications valid without the units. Satisfying the requests together with this graph gives a word.

Two facts suffice to reuse the conflict proof.

1. In a block with no free deletion and no counted added scope, the current pins and the lows on free sites satisfy the local system. All unresolved clauses have at least two free sites, so the original hidden ones hold at low. Added clauses here are settled. This kills all products by **supplemented** local spanning. A three-free-site trigger at low would now have aligned targets at low, so both forbidden corners would agree at the trigger and one endpoint. At least one belongs to $F$, impossible.
2. In every block reaching the graph step, the binary clauses from products complete in $`F^+`$, together with $`D_W`$, imply $`E_W`$ by local spanning. All their three-free-site products are disabled. Thus [the two-model splice](bisecting-the-remaining-implications-on-a-hidden-parity-presentation.md#which-paths-survive-the-hidden-presentation) replaces a retained arc by a path of retained binary arcs from those complete products. The endpoints are locally unforced, so all intermediate literals are unforced as well. The splice is applied to a **full** span throughout. Applying it to the original deficient $`T_W`$ could give a false conclusion.

## Where to spend one unit

A local split names one block. Otherwise, if the retained binary graph is consistent but the requests conflict, there are two issuing blocks, possibly equal, and a saturated chain of strongly connected components from a request to the complement of the other. Successive components have no strict intermediate component in the reachability order.

**Local offers.** In the named blocks offer the free sites of each quadratic monomial jointly, omitting empty offers. Try every setting of these one or two bits. If any named block meets a free deletion, some offer pins it. If a named block has a counted added scope, use a monomial joining its selector to one endpoint. Fixing the free sites of this monomial leaves only the other endpoint possibly free. Every surviving value therefore pays for the scope. This covers a local conflict by fact 1, and also covers either exceptional end of a chain.

**An interior charge.** Otherwise both end requests hold at low. Travel between their literal vertices using retained arcs within each component and across each cover. Replace arcs by the paths of fact 2. Each replacement stays in the same component or the same two consecutive components, by saturation. At least one binary clause on the resulting path fails at low because the path ends opposite the other request. If it belongs to $F$, one of its two free sites lies in $B$. Otherwise it comes from $P$, with exactly two free sites, **both on this chain**. Fixing either one pays. No bound on the union of sites of deficient blocks is needed.

One can also see a weaker direct charge without supplementing. A retained arc from any deficient block has both free ends in that block. On a chain avoiding those sites only full blocks are used. This charges up to $`d+1`$ sites per deficient block, whereas the scope count above charges just the missing dimensions.

**Middle trials.** Use the [same midpoint procedure](bisecting-the-remaining-implications-on-a-hidden-parity-presentation.md#paying-at-the-middle-or-the-ends) before trying the local offers. For a remaining budget $r$ each trial uses $`r-1`$. In the interior case one value of the midpoint literal forces the relevant site, since truth forces successors and falsity forces predecessors by contraposition. Propagation along the measured arcs suffices. By induction that child is conclusive or immediately contradictory. A word finishes the search. If both values refute, exclude. If only one remains open, retain its pin and test the still unforced half at the original parent budget. Any needed charge is on that half, since otherwise the open trial would have been conclusive. Thus at most $`1+\lfloor\log_2(2n)\rfloor`$ midpoint tests are needed. If both are open or the chain runs out, revert to the original pins for the local offers. Those suffice in the exceptional-end case. Only a complete exclusion for an offer, or a valid direct contradiction, proves NO.

With $`R(U)=0`$, fact 1 supplies a consistent global low setting for the trial system. This proves completeness by induction. There are at most $`2d`$ local offers with at most four children each, giving the stated bound. At zero deficit the code retains the original single-site trials. More generally the argument allows **any given partition** of the products, counting all dimensions in that partition and bounding the number of distinct quadratic monomials in each part by $d$. Use the full rank difference for $t$ if the parts share monomials. Finding a favorable partition is a separate operation.

## An indispensable missing implication

The [test](../experiments/check_one_internal_affine_loss_on_a_parity_chain.py) uses a path of $m$ site bits, with a distinguished consecutive pair $x,i$. Set the auxiliary bits $h,g$ to zero for the first comparison. Consecutive pairs $u,v$ through the distinguished link use $`v=0\Rightarrow u=h`$. The remaining pairs use $`u=1\Rightarrow v\ne h`$. Thus all edges point forward at the specified pins. Add the other three products in the identity

```math
 (1+i)(x+h)+(1+x)(i+g)+h(i+g)+g(h+x)=x+i+h+g .
```

Omit exactly the corner $`(i,x,h)=(0,1,0)`$ of the first product. Obtain the right side from three outside squares giving the affine equations $`x+y=0`$, $`y+i=0`$, $`h+g=0`$. For a pair $u,v$ each square uses two fresh sites. Matching triggers at $u,v$ require the fresh sites unequal, and either fresh bit at one requires $u=v$. Summing the four products gives $`u+v`$. Use zero triggers for the first square and one triggers for the others.

The first path bit at zero requires equality of a private pair, as does the last at one on a second pair. At $h=0$ use two links through a separate private site for each pair to require the first unequal and the second equal on YES or unequal on NO. The first bit must be one, so all bits are one. This settles both verdicts. On YES take $y=1$ and satisfy each square independently. All auxiliary pairs admit the prescribed parities.

The low word has ones through $x$ and at $h$ only. Delete $h,y$, the first fresh bit of each square and both private intermediates. Only $h,y$ share an endpoint component among those deletions. The omitted corner triggers at low. On paths of $15,31,127$ sites, at three internal locations and both signs, the tests reconstruct the maximal list and check every hidden corner. There is one missing dimension. The whole chain of $`m-1`$ components and both issuing blocks avoid the free deletions. Both issuing blocks are full. Inside the chain the forward arc from $x$ to $i$ and its contrapositive disappear upon removal of that corner. Even the union of the remaining retained arcs has no forward path there. The opposite direction survives. Every prospective midpoint sign whose forced half contains that class fixed both sites by propagation. This tests a proof failure in the unsupplemented graph.

For unpinned files, the [eight triangles](one-hidden-deletion-along-a-long-parity-path.md#a-long-conflict-and-a-failure-with-two-deletions) force $h$ and two new deleted selectors to zero. The last square then forces $g=0$. Attach more squares on fresh pairs sharing just one previously deleted fresh bit. Each adds an independent affine equality and one free affine support bit. On a $15$-site path the measured ranks were $3,7,34$ with $2,6,33$ free support bits. Order stayed $9$, deficit one and deletion budget $9$. Visits stayed at seven for YES and eleven for NO. A separate $13$-site test has an omitted corner with **all three** agreements outside the fixed deletion set. At that orientation adding one deletion would leave two agreements. This does not exclude other orientations.

## Original row checks

On two sparse mixed files with $177678$ variables and $198502$ equations apiece, the observed lists each gave $122$ corners and selector width $12$. The new kernel took eight visits for a checked word and $37$ for exclusion. Both also finished without the extra allowance. The prior width search, explicit deletion and positive-deficit rule all finished here. The zero-affine readers rejected the input. The affine assignment comparison used all $16$ settings on NO.

The decisive change in the earlier refusals uses $8$ selectors sharing one deleted pair at zero and separate targets at one. Attach two squares on the same new pair, using one of the deleted bits as the first fresh bit of each square, a different one in each. Omit a single corner of the last square. On the resulting $59538$-bit mixed input with $66677$ rows, the single-payment positive-deficit and original affine-support readers returned OPEN in $4797$ and $14$ visits. The supplemented rule found a verified word in six visits. The width and explicit deletion readers also succeed.

These large tests use the [sparse observation entrance](../experiments/reading_triangle_components_before_a_physical_pin.py) and check each returned physical word directly. The two original linked-path and two original missing-cycle files also passed. The generic mixed-row entry separately recovered a word from $204$ variables and $238$ equations. These comparisons establish neither general superiority over other algorithms nor a resolution of the class question.
