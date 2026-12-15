# Which shortcuts survive the hidden parity clauses

December 15, 2026. Family 947. Independent verification of [the midpoint recursion](bisecting-the-remaining-implications-on-a-hidden-parity-presentation.md) at `c5ea1a17b`, using `b7fd56da6` and its unchanged zero-affine interface at `66fed640f`.

**Any path in the contracted graph of retained arcs works.** The earlier proof used a saturated chain in the reachability order. Here each actual edge between distinct strongly connected components has a direct hidden copy. One can use a shortest directed path. This changes one sufficiency condition in `c5ea1a17b`. Its warning about an arbitrary shortcut still applies to a relation known only by transitive closure. Saturation remains a valid option. All pin propagation and the worst-case budget are unchanged.

## What is promised

Use the [same mixed input](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision). One viable old reading gives the maximal set $H$ of forbidden corners in a cubic indicator span. Every occurring triple has two corners agreeing only in the trigger $`x_i=b`$. Their sum is the violation function of the conditional parity

```math
 x_i=b\quad\Longrightarrow\quad x_u+x_v=e
```

over $`\mathbb F_2`$. The two quadratic monomials of each violation function are joined in the monomial graph. Its connected blocks have bounded order $d$. The span of the violation functions contains no nonzero affine function. There is a spanning corner list $`F\subseteq H`$, a low word $z$ and a set of at most $k$ deleted sites such that each corner in $F$ agrees with $z$ on at most one undeleted site of its triple. None of these three witnesses is supplied. The output is a checked zero or exclusion under the promise. Old pins are allowed within that reading.

Use the parent’s terminology. A product is hidden when both its corners lie in $F$. Every measured product is the exclusive-or of hidden products **of its own block**. Indeed a representation through $F$ cancels the cubics separately on each scope. The sum outside the block has no quadratic terms, so it vanishes by the affine premise. This is the local hypothesis used here. Keep it separate from [the comparison with missing local span](one-remote-payment-for-each-missing-parity-product.md).

After propagating the measured clauses at actual pins, impose trial units disabling each three-free trigger within a block. If the local binary system with these units is inconsistent, keep the original rule. Otherwise retain its forced literals as requests and remove arcs meeting any locally forced site. A **retained** arc belongs to a specific block even if the same literal is forced elsewhere. We use [Aspvall, Plass and Tarjan, 1979, Theorem 1](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf#page=2) for the explicit binary graph. That published criterion works on supplied clauses. It does not tell whether a recovered arc occurs in the hidden presentation. This is why the test below uses the coefficient on a particular pair of bits.

## The mixed coefficient

Let $`p\to q`$ be a retained measured arc with no retained reverse $`q\to p`$ in that block. Write the two coordinates in literal truth values $`p,q`$. The measured product giving the arc cannot be a fixed active trigger enforcing a parity, which would give the reverse too. Thus it is a conditional implication, with residual violation function $`p(1+q)`$.

Fix all locally forced sites at their forced values, alongside the actual pins. We work on the **entire** remaining cube. The other trial clauses are not imposed on the cube. Every three-free trigger was disabled, so each hidden violation function now depends on at most two bits. Take the sum over the four settings of $`p,q`$ modulo two, with all other free values held fixed. The sum for $`p(1+q)`$ is one. Some hidden summand has mixed sum one, hence must depend on exactly this pair. Its values on the pair are independent of the other free values. As neither site was forced, one local model realizes $`00`$ and another realizes $`11`$. The selected summand vanishes on both. It vanishes also at $`01`$, since forbidding this setting would put the reverse arc directly in the retained graph. In fact a product depending on both sites after restriction was already binary after the actual pins, since all three-free products are now zero. Its remaining value at $`10`$ is therefore one. This is a direct hidden copy.

[Lean 4.19](../lean/DirectHiddenEdgesOfAnImplicationPath.lean) checks the extraction of a mixed summand and the three-entry test with no axioms. The restriction to at most two sites, the surviving arc hypotheses and the identification of the pair are mathematical steps above.

## Why the shorter chain works

By the parent’s [splice lemma](../lean/HiddenArcsAfterDisablingFreeParityProducts.lean) at `508186b70`, any two mutually reachable retained literals are mutually reachable in the retained hidden graph. Translating the paths cannot leave their component, since every hidden edge is also measured. Between **distinct** components, any actual arc lacks a direct reverse even globally. Its hidden copy is given by the coefficient argument. Hence for any directed path in the component graph one can connect the specified endpoint literals by hidden arcs while visiting only the listed components. An arbitrary hop in the transitive closure would not supply the coefficient argument.

Take the path from a request to the opposite of another request. If the two issuing blocks and every component on the path avoid all free deletions, the local low test makes both requests true. Every hidden binary clause on the route holds at low on its two free sites. Its forbidden corner could not agree at both sites. The path gives a contradiction. This proof includes the one-component case, and a component counts as hit even when the chosen representative is not itself deleted.

With remaining budget $`r\gt 0`$, trial children use $`r-1`$. Retain all pins made so far in the midpoint loop. For a true midpoint propagation fixes the whole suffix including its components. A false midpoint fixes the corresponding prefix. If the current path meets a free deletion, at least one sign thus refutes or pays for a deletion and must be conclusive by induction. When one answer is OPEN and the other excludes, keep the unresolved value. In that child no deletion could have been fixed by propagation, since otherwise the same inductive guarantee applies. The unresolved path therefore still has a free deletion in its strictly shorter half. Repeat with the parent budget $r$ and keep all accumulated pins. If the path originally missed the deletions, return to the original pins for the end tests as in the parent. The number of midpoint children is bounded by $`2(1+\lfloor\log_2 s\rfloor)`$ for a path of $s$ components. The parent’s fixed-parameter bound follows with $`s\le2n`$ on $n$ sites.

## Comparisons

[Truth-table tests](../experiments/checking_when_a_shortcut_in_a_hidden_parity_block_is_real.py) reconstruct the indicator span from evaluations on the full Boolean cube, propagate by simultaneous unit rounds, enumerate the block models and traverse the hidden graph separately. On four sites enumerate no product or any of the twelve paired choices on each triple, then omit one corner. Require the same maximal closure and zero affine part. For every propagated partial pinning on each of the $`2880`$ resulting presentations, the local counts sum to

| Observation | Arc incidences |
| --- | ---: |
| Retained | 107520 |
| Across different local strong components | 56064 |
| Crossing without a direct hidden copy | 0 |
| Internal without a direct hidden copy | 9984 |
| Removed and lacking a raw hidden path | 23040 |

Extend the parent’s four-bit missing-corner example by a fresh equality pair at one of two different triggers. Across both six-bit lists all $`1458`$ partial settings agree with the truth tables at the post-propagation budget. For a separate six-bit pair change just the required parity on scope mask $`22`$. Keep the same omitted corner, low mask $8$ and deletion mask $`23`$. The two signs have no old word and just word $`62`$, respectively. Across another $`1458`$ restrictions all decisions agree. With seeds $`3701,5781`$ both signs were also passed through the physical mixed reader on $`204`$ bits and $`238`$ rows. The positive lifts satisfy every original row and recover $`62`$.

[The midpoint comparison](../experiments/shortcuts_inside_a_long_hidden_implication_chain.py) uses the parent’s [long chain](bisecting-the-remaining-implications-on-a-hidden-parity-presentation.md#tests-that-distinguish-the-hypotheses) with $`h=0`$ pinned. Add two actual products,

```math
 (x_c=0)\Rightarrow x_0=h,\qquad (x_c=1)\Rightarrow x_{m-1}+h=1 .
```

The same deletion $`x_c`$ and low word work. The added pairs have the required low parity on their endpoints. The replay checks maximality and block orders seven and nine on the two signs. For lengths $`15,31,63,127`$ at $`c=3`$ the positive saturated trials use two through five midpoint calls. Taking the shortest path uses one. The tests also use $`c=m-3`$, both negative cases, both signs at each probed midpoint and independent propagation on all represented sites. The comparison subclass first obtains the original node and replaces only the path. The saving is in search nodes, with no faster preprocessing asserted.

Finally use two disjoint copies of lengths $`31`$ and $`15`$, each with its own control pinned to zero and its own deleted site at index three. The first is positive. With budget two the first unresolved sign propagates to neither deletion twice in succession. The next propagates to one deletion and decides using the unit of budget left. With a positive second copy the original recursion visits $`49`$ nodes. With a negative second copy it visits $`47`$. Both shortest-path runs take five nodes. Both scripts gave byte-identical output on the original and refactored readers. These are decisions at the supplied pins. They do not imply exclusion at the opposite control setting, a global time separation, or any conclusion on $P$ versus $`NP`$.
