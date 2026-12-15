# Paying for a parity split when the third selector is pinned

December 15, 2026. Family 947. **Three selectors per endpoint component suffice for the same kind of witness search as two.** On the promise below, from the original mixed rows of length $L$ and a hidden Horn deletion bound $k$, the deterministic cost is

```math
8^{3k}\mathop{\mathrm{poly}}\nolimits(L).
```

A YES supplies an actual zero of the rows. A NO excludes every such zero. This is polynomial for logarithmic $k$. The new point is to detect progress on **both** sides of a split even when none of the four proposed forms belongs to the space being charged. The algorithm need never identify the form whose value is determined indirectly.

## Input and earlier costs

Grant the [single-map entrance](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision), the [at most six ordered readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md), and the [two-selector argument](affine-projections-pay-for-two-hidden-parity-selectors.md). Give `public_word(N, rows, k, max_selectors=3)` the physical dimension, a spanning list of the mixed equations and the budget. A reading recovers old bits and the list $H$ of all forbidden triple indicators in the recovered cubic span, with a section lifting a word avoiding them. The reader gets no activation list, labels of old bits, affine mix, renaming or deletion set.

Require at least one reading with the following properties.

* Each occurring scope has two forbidden corners in $H$. They agree just at a selector $i$, at a bit $s$. Call the other two positions $u,v$ endpoints. The indicator sum over $`\mathbb F_2`$ is $`f=[x_i=s]p`$ with $`p=x_u+x_v+e`$, where $e$ is the required endpoint parity on that arm.
* Each component of the graph of all endpoint edges $uv$ contains at most three selector sites, counting both roles of a position as one site. Include isolated vertices.
* Some $`F\subseteq H`$ spans the same cubic space and has an orientation $z$ and deletion set $B$ of size at most $k$. Each corner in $F$ agrees with $z$ on at most one position outside $B$.

Grant [ElimLin and the prior guess comparisons](affine-projections-pay-for-two-hidden-parity-selectors.md#comparisons-that-fix-the-decision) and [enumeration with unit propagation](the-hidden-horn-budget-after-merging-affine-copies.md#prior-comparison). Enumeration already suffices at fixed $k$. The time bound here keeps the exponent of $L$ fixed as $k$ grows.

I checked explicit backdoor algorithms. Gaspers et al., [JCSS 2017, Theorem 10](https://eprints.whiterose.ac.uk/id/eprint/130762/8/1-s2.0-S0022000016301039-main.pdf#page=14), use the backdoor size, domain and maximum arity of an explicit constraint instance for tractable polymorphism properties. Gaspers et al., [STACS 2013, Theorem 1](https://cgi.cse.unsw.edu.au/~sergeg/papers/GaspersORSSXX.pdf#page=5) and [Corollary 16](https://cgi.cse.unsw.edu.au/~sergeg/papers/GaspersORSSXX.pdf#page=9), give a fixed-parameter approximation for deletion to $q$-Horn and a SAT algorithm at the resulting parameter. Here $k$ bounds a cost on an unknown generating list. Even the **strong** $q$-Horn backdoor size of the measured list can be unbounded at $k=2$.

Indeed use the [unpinned family](when-two-selectors-share-a-parity-component.md#a-loss-that-changes-the-required-cover) with $m$ private quadruples. Within each quadruple the measured pairs include the implications

```math
 u=1\Rightarrow x=y,\quad v=1\Rightarrow x=y,\quad y=1\Rightarrow u=v,\quad x=0\Rightarrow u\ne v .
```

Weight opposite literals to sum to one, requiring total at most one per clause. Adding the inequalities of a pair forces its common literal to have weight zero. Thus the literal falsified by $x=0$ and the one falsified by $y=1$ have weight zero. In the first pair, the forbidden pattern $`(u,x,y)=(1,1,0)`$ then has clause weight two. This eight-clause obstruction survives any restriction off the quadruple. Every explicit strong or deletion backdoor has size at least $m$. The [checker](../experiments/check_a_third_pinned_selector_on_public_quadratic_rows.py) also excludes all $81$ three-valued weight vectors on each of three quadruples after computing the closure. This comparison concerns direct use of the measured constraints. Other preprocessing remains possible. Priority is open.

## Search on the measured equations

Let $Q$ be the span of the products $f$. Call a product hidden if both its corners belong to $F$. The hidden products span $Q$, since any combination of indicators in $F$ of degree below three cancels the private cubic monomial on each scope. Thus exactly zero or two indicators of each scope are used. The two corners on a scope are disjoint, so the measured products, hidden products and $H$ give the same common zeros.

Compute the affine part $A$ of $Q$ by eliminating the quadratic terms. Use the [earlier propagation and free-arm tests](affine-projections-pay-for-two-hidden-parity-selectors.md#the-local-search) on an affine system $E$ of forms required to vanish, initially $A$. Retain constants. Test each selector value by adjoining its pin and all its triggered equations $p=0$. Reject if neither works, add the pin and arm equations if only one works, and repeat to stability. A pinned selector now enforces all its selected equations. An unpinned selector has two feasible affine tests. Its sign is free when each equation internal to its component follows from $E$ and the pin, and each external equation follows from $E$ alone.

Apply these rules in order.

1. If an unpinned selector has neither sign free, propose its bit and one failing form $p$ from each sign.
2. Otherwise an unpinned selector with exactly one free sign has that default. Test each component's defaults together against $E$. If all tests pass, combine one local assignment per component as in the earlier argument. Every active internal equation holds in its component and each active external equation holds by $E$ on its own endpoints. Thus the resulting word solves all products, including $A$. Every addition beyond $A$ is supported in one component. Hence all defaults can be solved simultaneously with $E$.
3. In a component failing its test there are two or three defaults. In the case of two, propose both bits and one failing form from each other sign. In the case of three, propose just the first bit and one failing form from each other sign.
4. Before branching on this conflict, **probe the first proposed bit both ways** using just ordinary propagation to stability. If both probes fail, reject. If exactly one survives, retain that entire affine child and restart without using depth. The selected bit changed from undetermined to determined, so such restarts cost polynomial time. If both survive, keep the original $E$ and the four proposals.

Perform each proposed split by trying both values of that form. Stop at a verified solution or if both values of one split have been refuted. At depth $3k$ allow all the free tests and probes but no new split. A cutoff that leaves a conflict unresolved returns OPEN. Try the retained readings until there is a complete verdict. The [implementation](../experiments/affine_projections_before_selecting_hidden_parity_defaults.py) keeps the earlier two-selector behavior as default. No branch of the new algorithm infers exclusion from a cutoff.

## Direct progress and the exceptional pair

Use only in the proof a promised $F,B,z$, extending $z$ arbitrarily on $B$. Call a component clean if disjoint from $B$, and dirty otherwise. Put $`t_i=x_i+z_i`$, with low meaning zero in these coordinates. For any hidden product with both endpoints undeleted the required parity is $`t_u=t_v`$. If the selector is undeleted and the trigger is low, both endpoints are deleted. Each assertion follows by counting agreements in the two hidden corners.

Let $R$ be spanned by $A$, one, the selectors in dirty components and all pair differences of deleted positions in the same component. At a consistent $E$ count the remaining rank

```math
 \rho(E)=\dim(R+\overline E)-\dim\overline E,\qquad \overline E=E+\langle 1\rangle.
```

In a component with $`b\ge1`$ deleted positions we add at most $`(b-1)+3\le3b`$ dimensions. Thus the initial cost is at most $3k$. The rank decreases strictly if some form of $R$ changes from undetermined to determined. Indeed the forms of $R$ constant on all affine trials of $E$ are precisely $`R\cap\overline E`$.

Use the [clean restriction argument](affine-projections-pay-for-two-hidden-parity-selectors.md#one-restriction-gives-two-conclusions). In a clean component $C$, substitution of $z$ on $C$ sends incident hidden products to zero or a deleted pair parity. Whenever this substitution sends a member of $Q$ to an affine form, the sum of disjoint terms in a hidden expression is itself affine and belongs to $A$. Thus the substituted form belongs to $R$. In particular any external form in a low arm of $C$ belongs to $R$. Any internal low form already follows after pinning low. Indeed the homogeneous quadratic part within $C$ belongs to $Q$ on its own, by projecting the hidden products in translated coordinates. Subtracting that part leaves a member of $A$ equal to the tested form at the low pin.

A proposed bit in a dirty component is in $R$. A proposed failing form from a clean low sign is also in $R$. Such a proposal is undetermined, since a constant failing form would make its sign infeasible. This handles step 1. On a conflict with no such direct choice the component is clean and **every unpinned low sign there is free**. This includes the case of a selector with both signs free.

Follow only paths chosen in this proof. Each guessed form has either belonged to $R$ or was a selector in a component whose selectors were all pinned immediately after that split. The latter case will be justified below. Such a prior guess lies outside the current conflicting component.

If there is no high pin in $C$, substitute $z$ on $C$ in any trial of $E$. All incident hidden products then vanish by the endpoint property, the low signs being free externally and the enforcement of any pinned low arm. The same disjoint-term argument preserves $A$ and makes every incident measured product vanish. The direct guesses keep their values, since $R$ outside $A$ is generated off $C$ and by constants. All pins persist and all propagated equations remain satisfied. The result obeys $E$ and all conflicting defaults, impossible.

A high pin therefore exists. There are at least two defaults and at most three selectors. Call the first conflicting selector $a$, the second $b$, and the pinned one $c$. Both defaults are low. The affine projection on the pair contains both values at each site and omits the joint low setting. Hence

```math
 t_a+t_b=1,\qquad t_c=1\quad\text{on }E.
```

Both children of splitting $a$ proved consistent in step 4. Each immediately pins every selector in $C$, as required by the path condition.

## How the pin pays for both children

Let $X$ be an arbitrary affine trial from the propagated high child of $a$ and $Y$ one from the low child. On the three selectors in translated coordinates these trials read respectively $101$ and $011$. Keep $X$ off $C$ and take the coordinatewise minimum of the two translated words on $C$, giving $Z$ with selector values $001$. This edit keeps every equality between two sites of $C$ that held at both trials. The two trials need only satisfy their propagated systems. Neither need solve the remaining products.

### What would have to change

The edit must violate some condition of $E$, since it makes both defaults low. We show that at least one of the following functions changes value.

1. An affine member of $A$.
2. A measured product from a pinned selector in a dirty component into $C$.

Suppose neither changes. The edit then preserves $A$, the previous guesses and every pin. Only propagated arm equations with endpoints in $C$ could still fail. By hypothesis their products from dirty components have not changed. For a pinned selector $d$ in any clean component, including $C$, the activated product has the form

```math
 f=(t_d+\epsilon)(t_u+t_v+\theta),\qquad u,v\in C .
```

Its quadratic part $`g=t_d(t_u+t_v)`$ belongs to $Q$. Indeed project any hidden expansion of $f$ onto that internal component or that unordered pair of components. Every contributing hidden product is already homogeneous between these clean positions. Therefore $`f-g\in A`$. When $d$ is low, $g$ vanishes before and after the edit. When $d$ is high, $`\epsilon=0`$, so $`\theta t_d\in A`$ and $`\theta=0`$ by consistency of the pin. Both trials thus have equal translated endpoints, which the edit preserves. This takes care of every propagated equation, a contradiction.

Fix a changed function $f$ of type 1 or 2, and expand it in hidden products. Those disjoint from $C$ do not change. Group the rest by their quadratic monomials, into the internal group of $C$ and one group per other component, regardless of the direction of the links. Internal products and those across two clean components are homogeneous. In each such group their sum is identically zero by the quadratic part of $f$. Some group $G$ between $C$ and a dirty component $D$ therefore changes. Its quadratic part vanishes except possibly for terms touching a **pinned** selector in $D$, by type 2.

### The incoming parity

Outgoing terms from $C$ in $G$ do not change. Those triggered by $a$ vanish on $X$ by high propagation or the trigger, and on $Z$ by the free low external test or the trigger. The other selectors keep their values, as do the endpoints outside $C$.

Incoming terms with a pinned selector do not change either. Their active equalities hold on both trials, since the endpoints are clean. Each unpinned selector $d$ in $D$ has a free sign by the priority of step 1. Choose one such sign. Its incoming equations to $C$ hold on both trials without using that sign, hence also on $Z$. Write $`\sigma_d`$ for the indicator of the **other** sign. Sum the endpoint forms from both signs at $d$ in $G$, obtaining $`T_d`$.

The coefficient of a site $j$ of $C$ in $`T_d`$ is the contribution from incoming products to $`t_d t_j`$. For a nonselector $j$ this must be zero. No outgoing product could cancel it, and $f$ has no quadratic term touching the unpinned $d$ in this group. Every endpoint form here is homogeneous linear with two coefficients one. Thus

```math
 T_d=u_d t_a+v_d t_b+w_d t_c,\qquad u_d+v_d+w_d=0.
```

On $X,Y,Z$ the incoming contribution at $d$ equals $`\sigma_d T_d`$, as the omitted free equations vanish individually. The change from $X$ to $Z$ is $`\sigma_d(X)u_d`$. Consequently the affine charge

```math
 \beta=\sum_{d\ \mathrm{unpinned\ in}\ D}u_d\sigma_d\ \in R
 \qquad\text{satisfies}\qquad \beta(X)=G(X)+G(Z)=1.
```

### The charge is constant on each child

On the low child of $a$, the triple is $011$, so $`T_d=v_d+w_d=u_d`$. If $`u_d=1`$, activating $`\sigma_d`$ would enforce all its endpoint forms, and the other sign's forms already hold by freeness at the parent. This contradicts $`T_d=1`$ in that arm test. Ordinary propagation therefore pins $`\sigma_d=0`$. This proves $`\beta=0`$ on the entire low child, even on affine trials that violate some unresolved products.

On the high child, sum the endpoint forms of all outgoing products from $a$ into $D$ in $G$, across both signs. The sum vanishes identically on the child since the high arm was propagated and the low external forms held unconditionally. The coefficient of each unpinned $d$ in this sum is $`u_d`$, by cancellation at $`t_a t_d`$. A nonselector in $D$ has coefficient zero by the same cancellation with no incoming term. All other coefficients multiply already pinned sites. The sum thus differs from $`\beta`$ by a constant on $E$, accounting also for translated signs. Evaluating at $X$ shows that $`\beta=1`$ throughout this child.

Both probes were consistent, so $`\beta`$ was undetermined at the parent and is determined on **each** side. This is why we probe first. A value proved only on an empty child would not establish progress. The first proposed bit therefore suffices for an indirect rank decrease. It need not be in $R$.

Induct on $`\rho(E)`$ along the indicated paths. Direct guesses maintain the path condition, and an indirect split pins the whole selector set of its component. In either case one of the proposals has both children resolved within the remaining depth. The algorithm can try them all. There are at most four proposals, two values each, and a polynomial number of elimination steps per node. Strict progress from at most $3k$ gives the claimed bound. Soundness of a completed YES or NO follows without the budget promise on that reading.

For four selectors, the key incoming parity may involve an additional unpinned variable. The low child need no longer fix its value by this argument. The proof makes no claim for that case.

## Measured controls

### An actual pin and a split outside the charged space

For the first [six-site control](../experiments/check_a_third_pinned_selector_on_public_quadratic_rows.py), name bits in order $a,b,c,p,q,r$. Deleting $p,q,r$ allows orientation zero. The affine part forces $c=1$ and $a+b=1$. Both defaults zero are individually feasible. The old solutions as binary indices with $a$ the least significant bit are $5,14,21,30$. This defeats simultaneous low replacement, though $p$ here has two nonfree signs and would be selected first.

For a conflict actually reached by the search, take $m$ groups of five positions $a,b,c,y,z$ sharing only the external bits $p,q,r,h$. In this example the name $z$ denotes a local site. Each implication below stands for two forbidden corners. Use in each group

```math
\begin{aligned}
 a=1 &\Rightarrow y=z,\quad p+r=1,\\[0pt]
 b=1 &\Rightarrow y=z,\quad q+r=1,\\[0pt]
 c=0 &\Rightarrow p=q,\\[0pt]
 p=1 &\Rightarrow a=c,\qquad q=1\Rightarrow b=c,\qquad r=1\Rightarrow a=b.
\end{aligned}
```

Use once $`h=1\Rightarrow p+q=1`$ and $`h=0\Rightarrow p=r,\ r+q=1`$. Delete $p,q$, and orient just $h$ to one. The list is already closed. Each product has even weight in its degree-two part and every such monomial crosses distinct components. A different corner with the same selector value would have to differ on just one endpoint from a listed corner. Their sum would have odd quadratic weight. A different selector value would introduce the within-component endpoint monomial. A fresh scope would require a new cubic monomial.

Adding the three products at $h$ gives $`p+q=1`$. Adding the six products between the two selector triples gives $`a+b+p+q=0`$. Hence propagation pins $c=1$ and $r=0$. The order in `repeated` gives proposals $a,b,y+z,y+z$ in the first group. They all lie outside $R$. To see this, all terms touching a particular $y,z$ pair have different selector coefficients, so do not enter an affine dependency. Between the selector triples the quadratic terms form a six-cycle with cancellation possible only using all six or none. The affine dependencies at $h$ involve only external sites. Thus $A$ contains neither individual selector modulo the external bits. Splitting $a$ forces $p=a$ on both sides. The remaining rank drops from one to zero.

With $p=0$ we have $q=1$, $b=1$ in every group and either value of $h$. With $p=1$ each $a=1$ and $h=1$. This gives $`3\cdot 2^m`$ solutions. As a paired test, add in the first group $`p=1\Rightarrow y+z=j`$ and $`q=1\Rightarrow y+z=j`$ and also delete that $y$. For $j=0$ the solutions stay the same. For $j=1$ both probes fail, since either $a$ or $b$ requires $y=z$ while one external sign forces its opposite. Including just one of the two reversed links supplies a one-sided failure and the free restart.

At $m=32$ the bare and failing lists had $164$ sites with respectively $518$ and $522$ corners. The search used one split and one successful child on the bare list, and one pair of rejected probes on the failing list. All $512$ shifts of the bare nine-bit case exhibited the indirect charge. Both propagated children reached rank zero each time.

### The decision changes at a third selector

Start with `eight(-1)` of the [earlier checker](../experiments/check_hidden_parity_defaults_without_the_rank_loss.py), in its original zero-based bit order $a,b,x,y,u,v,w,t$. Remove the two corners on mask $97$, leaving only the old word $224$. The new selector $w$ shares the endpoint component of $a,b$. Its one link is $`w=1\Rightarrow a+t=j`$. This single change accepts that word at $j=1$ and kills it at $j=0$. Both signs have generating deletion cost two and measured cost four by enumeration.

The [full replay](../experiments/check_a_third_pinned_selector_on_public_quadratic_rows.py) uses two sizes. At eight take positions $2,6$ first and complement the first. At nine use the paired test above with positions $7,8$ first, in the order $a,b,c,p,q,r,h,y,z$ before reordering. Keep all remaining positions in relative order. The answers below came from the physical entry. Old indices are after reordering and any complement.

| Old bits | Mix seed | Physical bits | Rows | Budget | YES solutions | Returned old index | Nodes on YES and NO |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $8$ | $35902$ | $543$ | $626$ | $2$ | $1$ | $195$ | $3,3$ |
| $9$ | $35901$ | $804$ | $923$ | $3$ | $6$ | $88$ | $2,1$ |

Both returned words were evaluated on every original row. Exhaustive old-word checks confirmed both exclusions. The four digests in `DIGESTS` encode the ordered public rows as little-endian integers each in $`\lceil (N^2+N+1)/8\rceil`$ bytes for physical dimension $N$.

At eight, both readings of both trials left the earlier two-selector, split, affine alias, zero-site greedy and recovered ElimLin tests open. ElimLin found two equations and then one more, leaving eight nonlinear rows. At nine the old affine alias procedure already decides both. Greedy succeeds on YES and recovered ElimLin detects NO on both paired readings. The first reading exhibits the four proposals outside $R$ at both signs. At both sizes the physical linear test, the eight-word bound and width-four procedure decline. The prior unit-propagation procedure enumerating subsets up to the given budget already solves all four. These are finite controls for the input and the split. They do not establish the parameter bound.

### Connected controls for component depth

The original comparison with explicit backdoor size admits a cheaper explanation. As the coordinator noted, [Dreier, Ordyniak and Szeider, page 2 and Theorem 18](https://arxiv.org/pdf/2202.08326#page=2) separate size from depth when one can process disconnected components in parallel. In the original unpinned family, fixing $a,b$ leaves parts of at most four variables, giving depth at most six even to the variable-free class. Grant this observation and their approximation for Horn, dual Horn and Krom.

In the [connected comparison](../experiments/check_connected_parity_blocks_against_component_backdoor_depth.py), take the preceding eight-bit switch, and replicate the earlier unpinned private quadruple $m$ times in total, using common $a,b$. Keep the six extra links involving $w,t$ only at the first part, as in `crossing`. For all ordered pairs of different private parts add both corners of

```math
 u_i=1\Rightarrow x_j=y_j .
```

There are still just three selectors at the common endpoint component and at most two elsewhere. Deleting $a,b$ permits orientation zero in the generating list, even on the added links. The NO contains the original contradiction. With $j$ now denoting the sign of the switch, at $j=1$ set $a=b=0$, $w=t=1$, and in every part $`(x,y,u,v)=(0,0,0,1)`$.

The measured list is the old closure in each part with both corners of the added links. Here is why checking small lists suffices for the upper inclusion. A candidate additional corner must share a scope with a listed corner. Their sum is quadratic or lower and so has to be a sum of generating products. Keep the first part and the at most two parts touched by the candidate scope. No added cross link involving a discarded part can occur in the sum. Each has a quadratic monomial private to that link and absent on the candidate scope. The remaining products of a discarded part would have to sum to a function of $a,b$ alone. This function is affine, since the private products have no quadratic term $ab$. It vanishes at $00,01,10$, each of which extends within that single unpinned part, and thus is zero. We have reduced to one, two or three parts, whose exact closures the checker computes at both signs. The lower inclusion already follows by the original within-part identities.

Consider the ordinary component backdoor tree on these explicit measured clauses. Every two parts that have never had a variable assigned are still connected by their untouched link. Their private eight-clause obstructions persist. Follow that component whenever the tree decomposes. Each assignment touches at most one fresh part, so the path needs at least $m$ decisions before it can enter $q$-Horn or any of Horn, dual Horn or Krom. This bound refers to syntactic restriction and decomposition. Removing implied clauses or changing the equation representation can invalidate it.

At twelve parts the two signs had $52$ positions, $552$ generating and $564$ measured corners. The search used depth one, two nodes on YES and three on NO. The old alias test and recovered ElimLin declined both, with $19$ nonlinear rows remaining. Greedy solved YES. The connected comparisons start from recovered lists. The full print above implements the one-part case.

## Verification boundary

Run `PYTHONPATH=experiments python3 -B experiments/check_a_third_pinned_selector_on_public_quadratic_rows.py` at `e768391e4` and `PYTHONPATH=experiments python3 -B experiments/check_connected_parity_blocks_against_component_backdoor_depth.py` at `b16f22bf6`. The former also compares exhaustive truth for $1425$ small closed systems, including $596$ with three selectors in some component. There were $992$ positive and $433$ negative outcomes. In that random set all $562$ split nodes reached by the independent charge audit had a direct proposal, hence the separate need for the planted tests. The latter checker computes full closure through seven parts.

[ThirdPinnedSelector.triggerCharge and gain](../lean/PayingForAThirdPinnedSelector.lean) at `d8e0b9eaa` verify the sum identity from the even, low activation and high cancellation conditions, and the strict increase of the dimension fixed on a child. Apply the first over $`\mathbb F_2`$ with $u,v,w$ the three coefficient vectors and `base`, `low`, `high` the trigger values on the reference high trial and arbitrary trials in the two children. For the second use the set of all assignments as ambient type, $R$ as affine functions, and the evaluations of $`\beta`$ on $X,Y$. With Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` run `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/lean/PayingForAThirdPinnedSelector.lean`. Both axiom lists use `propext`, `Classical.choice` and `Quot.sound`. The hidden-product decomposition, child conditions and search bound are proved in the argument above. They are outside these Lean declarations. This concerns a restricted witness algorithm. Both principal research objectives remain open.
