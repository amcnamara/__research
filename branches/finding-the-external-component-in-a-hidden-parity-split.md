# Finding the external component in a hidden parity split

December 15, 2026. Family 947. On a paired reading of the public equations, let $s$ be the maximum number of selector sites per endpoint component. If some generating list allows deletion of $k$ sites to a renamable Horn list, the [public search](../experiments/charged_components_from_public_cross_dependencies.py) returns an original zero or rules out every zero in time

```math
 \bigl(2(s+1)^2\bigr)^{sk}\mathop{\mathrm{poly}}\nolimits(L).
```

Here $L$ is the input length. The receiver gets the mixed rows and $k$. It computes $s$ and uses no generating list, deletion sites or signs. The [three-selector rule](charging-a-parity-split-with-a-third-pinned-selector.md) had to justify an indirect rank gain from a local bit. With four selectors, every proposal local to the conflict can leave some surviving child without that gain. We can instead identify at most $s$ **other** components to search. Retaining one arbitrary nonzero signal would fail.

## Input and cost comparison

Use the [single-map promise](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) and the [at most six ordered readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md). On at least one reading the maximal list $H$ of cubic corner indicators in the measured span must satisfy the following conditions.

* Each occurring three-site scope has exactly two forbidden corners. They agree only on the selector $i$, at a value $b$. The sum of the indicators over $`\mathbb F_2`$ is $`f=[x_i=b]p`$ with $`p=x_u+x_v+e`$ on the two endpoints. The arm at $b$ comprises all such equations $p=0$ triggered by that value of $`x_i`$. Use the connected components of the endpoint edges $uv$, including isolated selectors. Count a selector once in its own component.
* Some $`F\subseteq H`$ spans the same cubic space. There exist a bit vector $z$ and a set $B$ of at most $k$ sites such that each corner of $F$ agrees with $z$ on at most one position outside $B$.

Try all paired readings in increasing order of their measured width $s$. An early full verdict is sound without the cost promise for that reading. On a legal map every reading gives the same existence question. An empty list needs no search. We need only bound costs through the first promised reading, so its width suffices.

Grant [affine elimination in multivariate cryptography, ElimLin and multistep guessing](affine-projections-pay-for-two-hidden-parity-selectors.md#comparisons-that-fix-the-decision), including Courtois et al., FSE 2012, Corollary 2 and Theorem 7. Grant the [explicit strong backdoor and deletion tests](charging-a-parity-split-with-a-third-pinned-selector.md#input-and-earlier-costs) and enumeration with unit propagation. The latter solves these instances in polynomial time for each fixed $k$. Its exponent depends on $k$.

I also checked component backdoor depth. Dreier, Ordyniak and Szeider, [JCSS 2024, Theorem 19 and Corollary 20](https://repositum.tuwien.at/bitstream/20.500.12708/208047/1/Dreier-2024-Journal%20of%20Computer%20and%20System%20Sciences-am.pdf#page=17), give fixed-parameter approximation and a bounded-depth SAT algorithm for explicit Horn, dual Horn and Krom targets. This makes a family that separates after a few pins a weak comparison even with many disjoint obstructions. Use the [connected controls](charging-a-parity-split-with-a-third-pinned-selector.md#connected-controls-for-component-depth) instead. The joint selector and hidden deletion budget here can stay bounded while that explicit depth grows. None of these comparisons supplies a bounded list of useful external sites under the present data. No priority claim.

## Progress measured only in the proof

Let $Q$ be the span of the measured products $f$. Call a product hidden when both its corners belong to $F$. They span $Q$, since cancellation of the cubic monomial of each scope uses either both indicators or neither. Vanishing of the products is equivalent to avoiding the corners, by disjointness on each scope.

Start the affine system $E$ with $`A=Q\cap\{\text{affine forms}\}`$, using forms required to vanish. Keep all constants. Use the [propagation and completion rules](affine-projections-pay-for-two-hidden-parity-selectors.md#the-local-search). Test each selector value by imposing its pin and all its arm equations together. Reject if neither works. If only one works, add that pin and its arm equations, and repeat to stability. Both tests now succeed at each unpinned selector. An arm is free if its internal equations follow after its pin and its external equations follow from $E$ alone. Internal means both endpoints lie in the selector's component.

Call a component dirty if it meets $B$, clean otherwise. In translated coordinates $`t_i=x_i+z_i`$, call zero low and one high. Hidden products into clean components require equality of the translated endpoints. A hidden low arm at an undeleted selector has two deleted endpoints. Both facts follow by counting agreements with $z$.

Let $R$ be spanned by $A$, the constant one, the bits of selectors in dirty components, and sums of any two deleted bits in the same component. Along the proof path, measure

```math
 \rho(E)=\dim R-\dim(R\cap(E+\langle1\rangle)).
```

For $`s\ge1`$ the initial value is at most $sk$. A component with $`b\ge1`$ deleted bits adds at most $`s+b-1\le sb`$ dimensions. The receiver never computes $R$. **One proposed form must belong to it and be undetermined on the affine trials of $E$.** Guessing this form drops the rank on each consistent child separately, even before further propagation.

An unpinned selector in a dirty component supplies such a bit. In a clean component with an unpinned nonfree low arm, any failing equation on that arm supplies such a form. Indeed an internal low equation follows after its pin, and an external low equation belongs to $R$ by [restriction of the clean component](affine-projections-pay-for-two-hidden-parity-selectors.md#one-restriction-gives-two-conclusions). A failing equation on a feasible arm cannot be constant on $E$. In particular if some unpinned site has neither arm free, immediately propose its bit and one failing equation per arm. For the rest assume every unpinned selector has a free arm.

For a public reference vector $o$, use each pinned selector's value, a unique free arm where present, and zero at every other bit. This vector need not satisfy $E$. Test the unique free choices jointly within each component against $E$. If every test succeeds, impose just these choices simultaneously and solve. Indeed, take one local assignment per successful test and combine the restrictions to the respective components. Internal equations hold by the tests. Active external equations already hold on all trials of $E$ at their endpoints. Thus the combined word solves the products and hence $A$. All additions beyond $A$ are supported on single components and are preserved too. This proves simultaneous feasibility.

## A short list from the measured rows

Let $C$ fail its test. For each other component $D$ take the products in $H$ crossing between $C,D$ in **both** directions. Index them as formal terms, including their signs. Compute a basis of the binary coefficient vectors $g$ on these terms whose quadratic parts cancel. This is the nullspace on unordered pairs, a product contributing the two pairs $iu,iv$. The surviving affine part is unrestricted.

For every such dependency define a row on the unpinned selectors of $C$ by

```math
 r_i(g)=\sum_{\substack{f\text{ outgoing from }i\\[0pt]\text{with endpoints in }D}}g_f\,p_f(o_D).
```

Use the endpoint form with its constant, from either sign of the selector. The difference of the trigger under a flip is one for **both** signs. Across all $D$, retain a basis of the projected rows of the computed bases. Save the **original** row and its source $D$ whenever it increases rank. There are at most $s$ retained sources, counting repetitions. This spans even the projections of dependencies using unknown hidden products.

Each retained source has an unpinned selector. Indeed the sum of endpoint forms at $i$ in that dependency can use only selector bits of $D$ and a constant. Any nonselector coefficient would leave the corresponding quadratic term uncancelled. If all selectors there are pinned, this sum is fixed on $E$ and has the same value at $`o_D`$. It vanishes on some trial of $E$ because one arm of $i$ is free externally and the other feasible. This gives a zero row.

For $C$ and each retained source propose the first unpinned selector bit and one failing equation for each nonfree arm of an unpinned selector there. This gives at most $`(s+1)^2`$ proposals, which also covers the earlier case with neither arm free.

## Why the basis cannot lose the useful component

Argue on paths where earlier guesses were forms in $R$. If any searched component is dirty, or is clean with an unpinned failing low arm, a direct guess in $R$ is already present. Suppose the contrary. Then $C$ and every retained source are clean and have **all unpinned low arms free**.

Fix any affine trial $W$ of $E$. On $C$ take the coordinatewise minimum in the translated bits over **all** affine trials of $E$, and leave $W$ unchanged elsewhere. Call the resulting word $Z$ and the change $`\Delta=Z+W`$. This construction belongs only to the proof. It sets unpinned positions of $C$ low, keeps every pin, and preserves every equality of translated bits in $C$ holding on all trials. It need not preserve a shifted equality. It satisfies the conflicting defaults, so it must violate $E$.

### Clean sources have zero score

For a dependency $g$ write $O,I$ for the sums of its outgoing and incoming products relative to $C$. At fixed $`y_D`$, write $`\delta O(y_D)`$ for the change under the edit from $`W_C`$ to $`Z_C`$, and similarly for $I$. Quadratic cancellation makes $`\delta O+\delta I`$ independent of $`y_D`$. Moreover

```math
 \delta O(o_D)=\sum_{i\text{ unpinned in }C} r_i(g)\Delta_i.
```

Take a retained source $D$. Between two clean components every measured product has the form

```math
 (t_i+\epsilon)(t_u+t_v+\theta),\qquad
 \theta t_i+\epsilon(t_u+t_v+\theta)\in A.
```

Indeed, projecting a hidden expansion onto the quadratic monomials between the two components gives the homogeneous part of the product on its own in $Q$. All contributing hidden products are homogeneous because their selectors are undeleted and their endpoints clean. This proves the affine tail assertion, also valid within one clean component.

At an unpinned selector with free low arm, every measured outgoing equation between the components has $`\theta=0`$. For a high trigger this follows from the tail, since $`t_i`$ is unpinned. For a low trigger the free external equation vanishes on $E$, leaving the same consequence from the tail. Thus $`\delta O(z_D)=0`$, as every changing trigger has homogeneous endpoints.

Compare the incoming changes at $`o_D`$ and $`z_D`$. Only a pinned high selector or an unpinned selector with two free signs can switch. At a pinned high selector every incoming pair of translated endpoints in $C$ agrees on all trials. For the selected high arm this follows from the tail and propagation. For the inactive low arm the tail at the high pin reduces to the endpoint sum. With two free signs all these equations are homogeneous by the preceding paragraph and hold externally without any pin. The edit preserves each such equality. Thus $`\delta I(o_D)=\delta I(z_D)`$ and

```math
 r(g)\cdot\Delta=\delta O(o_D)=\delta O(z_D)=0 .
```

A projected row may be nonzero despite this equality. By linearity, the zero score on the retained rows implies zero score on **every** measured projection, even from a discarded dirty source.

### A changed hidden sum has score one

Since $Z$ violates $E$, at least one of these functions changes under the edit.

1. A member of $A$.
2. A measured product activated by a pinned selector in a dirty component into $C$.

To see this, if $A$ survives, all guesses in $R$ survive because the other generators are constant or supported off $C$. All pins survive. Only propagated endpoint equations into $C$ need checking. The second test covers dirty selectors. For a clean selector the homogeneous part argument applies. At a pinned high selector the active equation is an equality by its tail. At a pinned low selector the active equation is its affine tail at that pin. Either is preserved. This would preserve $E$.

Expand a changed function $f$ in hidden products. Group the terms meeting $C$ into internal products and crossings by opposite component, ignoring direction. The internal sum and every sum against another clean component are zero polynomials. Their terms are homogeneous and $f$ has no such quadratic monomials. Some sum $G$ against a dirty $D$ therefore changes. Its quadratic part is zero except possibly for the two terms of $f$ in case 2 if $D$ contains that pinned selector.

Write $G=O+I$ with the same convention as above. Its change is independent of the word in $D$ **while preserving the pins there**, since the only possible surviving quadratic terms touch a pinned bit there. Evaluate at $`o_D`$. Every active incoming hidden equation then holds on all trials, either by propagation or by the free external test. Its translated endpoints in $C$ agree since they are clean. The edit preserves these equalities, so the incoming change vanishes. The outgoing change must be one.

If $G$ has a surviving quadratic part, add the measured term $f$ to its formal expression to cancel that part. This creates a measured dependency $g$ and adds no outgoing term because the selector of $f$ belongs to $D$. Otherwise simply take the expression for $G$. In either case $`r(g)\cdot\Delta=1`$. This contradicts the span conclusion. In particular a useful source cannot be lost by keeping an arbitrary basis of original projected rows.

The [Lean check](../lean/ProjectingAnExternalParityCharge.lean) verifies the change identity in `ExternalParityCharge.clean` and the nonzero functional and retained row implication in `ExternalParityCharge.locate`. In the latter, the opposite words range over the pin-preserving domain, the row functional is pairing with the edit, and the tested predicate uses the retained source of each distinct basis row. The structural and propagation arguments above establish its hypotheses.

### Returning a word

Try both values for every proposal until one child supplies a word or both children of one proposal have rejected. At depth $sk$ allow propagation and completion, returning OPEN if another split would be needed. On the promised reading some proposed form lies in $R$ and is undetermined. Both guesses of that form drop the rank and keep the path hypothesis. Induction therefore yields a complete verdict. No cutoff counts as rejection. Each node costs polynomial time, with at most $`2(s+1)^2`$ children. Lift a YES through the chosen reading and verify every physical equation.

## Tests from the actual equations

The [checker](../experiments/check_public_parity_splits_beyond_a_third_pin.py) at `e7d69a62b` calls `public_word(N, rows, k)`. It audits the returned physical word using the original rows, then checks the old bits separately using the generator's names. All eight mixed inputs have fixed SHA-256 digests in the checker. The measured selectors and branch rows are obtained before decoding the returned old bits.

### The fourth selector

Give the sites in order $a,b,c,d,p,q,r,h,y$, least significant bit first. The control `four(False)` consists of both corners per implication below.

```math
\begin{aligned}
 i=1\ (i=a,b,c)&\Rightarrow p+q=1,\ r=y,\\[0pt]
 d=0&\Rightarrow p=q,\\[0pt]
 p=1&\Rightarrow a=d,\ b=c,\ r=y,\\[0pt]
 q=1&\Rightarrow b=d,\ a=c,\ r=y,\\[0pt]
 h=1&\Rightarrow p+q=1,\\[0pt]
 h=0&\Rightarrow p=r,\ q+r=1.
\end{aligned}
```

Delete $p,q$ and orient only $h$ to one. There are $12$ solutions. Requiring $r+y=1$ in the $p,q$ trigger lines gives NO and allows deletion of $p,q,y$ with the same orientation. After propagation on the first control $p+q=1$, $a+b+c=1$ and $d=1$. The three unique defaults in the first component are all zero. Its four selectors include the high pin. At remaining rank one, splitting and propagating on $a,b,c,r+y$ leaves the two ranks respectively

```math
 (0,1),\ (0,1),\ (1,1),\ (1,\text{refuted}).
```

Thus even using all these local proposals does not justify the previous charge on both branches. The external row has mask $7$, covering $a,b,c$. Selecting $p$ gives ranks $0,0$ at the children. All $512$ sign shifts gave this same component and first split.

On the actual two $804$-bit inputs with $923$ rows, the first reading puts the conflicting component at mask $60$, the external component at $195$ and the retained projection at $28$. The first proposal is bit mask $128$. The outcomes were YES with original reading $444$ and NO, at depth one. The three-selector reader declined on every reading. Affine aliasing already decides both. On the [two earlier inputs](charging-a-parity-split-with-a-third-pinned-selector.md#an-actual-pin-and-a-split-outside-the-charged-space) of the same physical dimensions, the projection is $12$ and the first proposal $64$. The new YES returns $308$ and the NO again finishes at depth one.

### A false positive from clean components

In `aliases` join two extra sites to the conflicting component and attach one or more clean components. Inside each attachment a selector $`d'`$ is pinned high and a selector $`f'`$ low, while $`e'`$ remains unpinned. Three incompatible parities triggered by the high value of $`f'`$ put $`f'`$ itself in $A$. The two new sites $`x',y'`$ have a common private neighbor $`u'`$ in equations triggered by $`f'`$. Thus the product $`f'(x'+y'+1)`$ is in the span. The generator supplies one corner of this shifted product. The other becomes available in the measured list.

Each attachment contributes the same nonzero projected mask $1536$ on $x',y'$. Its score is zero, as $d'$ already enforces equality of these sites. The first proposed bit from the first attachment leaves the remaining rank unchanged in **both** children, even after propagation. With $1,2,4,8,17$ such attachments, the basis keeps one false source and the genuine row $7$. The two verdicts take four and five nodes respectively under a one-split cap. At $17$ attachments there are $96$ sites, $457$ generating corners and $474$ tested corners. These are list-level tests. Full span closure was recomputed through four attachments.

### A case the preceding solvers miss

The control `double` uses the connected private parts above with two essential additional selectors $w,t$. At one part the two old words before their last two links are $13,224$. In the negative case dropping either link separately leaves one of these words, different for the two drops. The hidden deletion cost is two and the measured deletion cost four. With $12$ parts there are $52$ sites and $552$ generating corners. On the tested list of $564$ corners the new algorithm still uses two nodes on YES and three on NO. The three-selector, alias and recovered ElimLin tests decline both. Full closure was checked through seven parts.

The one-part case gives the two physical inputs at seed $35903$ of $543$ bits and $626$ rows. Both recovered readings defeat those three tests and the zero-deletion greedy attempt. Enumeration at two deletions succeeds on both, as expected. The new search uses a selector with neither arm free and returns a verified word with old reading $195$ or refutes in three nodes. It does not need an external row on these two inputs. On the positive sign the greedy method also fails at seed $35902$ and succeeds at seed $35901$. Across all eight inputs, enumeration with the stated budget succeeds on every reading, while ElimLin on the raw mixed rows alone stalls.

### Replay

Run `PYTHONPATH=experiments python3 -B experiments/check_public_parity_splits_beyond_a_third_pin.py`. It also compares exhaustive truth on $884$ small closed systems with $801$ positive and $83$ negative results. Of these $26$ have width at least four. A separate path audit using a hidden certificate checks both child ranks. It encounters $429$ nodes with two nonfree arms and $26$ default conflicts, three with external proposals. Check `lean/ProjectingAnExternalParityCharge.lean` with Lean 4.19.0 and Mathlib at `c44e0c8ee`, trust zero.

The input still requires paired scopes in a reading. The bound grows with selector width. There is no claim here of an algorithm at the hidden budget alone or of a resolution of either project objective.
