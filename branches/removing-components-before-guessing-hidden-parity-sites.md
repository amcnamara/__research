# Removing components before guessing hidden parity sites

December 15, 2026. Family 947. With at most one hidden Horn deletion per endpoint component, an unrestricted selector count can make the [earlier search](finding-the-external-component-in-a-hidden-parity-split.md) branch exponentially even at three deletions. A [different public algorithm](../experiments/safe_substitutions_before_guessing_hidden_parity_sites.py) solves that family with at most eight cases. It fixes whole components, then looks for a selector whose **two signs are separately essential** to the measured span. A residual rank still enters the general bound.

## What the receiver can measure

Use the [single-map promise](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision), the [ordered cubic readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md) and the [paired list assumption](finding-the-external-component-in-a-hidden-parity-split.md#input-and-cost-comparison). The receiver gets the physical dimension, mixed quadratic rows and budget $k$. It needs one of at most six readings with these properties.

* Each occurring scope in the maximal cubic corner list $H$ has two forbidden corners agreeing only on the selector $i$, at value $b$. Over $`\mathbb F_2`$ the sum of their indicators is $`f=[x_i=b]p`$, with $`p=x_u+x_v+e`$. Thus activation requires $p=0$. Both endpoints lie in the same component of the graph with edges $uv$. Include isolated selectors.
* Some $`F\subseteq H`$ spans the same cubic space. There are a vector $z$ and at most $k$ deleted sites $B$, **at most one per component**, such that every corner of $F$ agrees with $z$ on at most one undeleted site. Neither $F$ nor $B,z$ are supplied.

Let $Q$ be the span of the measured products and $A$ its affine part. All forms used as constraints must vanish. A hidden product has both corners in $F$. The hidden products span $Q$ because cancellation of the unique top monomial on each scope requires using both corners or neither. Vanishing of the measured products is equivalent to avoiding $H$ by disjointness. Write low for $`x_j=z_j`$. A hidden product at an undeleted selector can only trigger high. Indeed a low trigger would require two deleted endpoints. When both endpoints are undeleted the hidden equality holds at their low values, since otherwise one forbidden corner agrees at both.

### Safe replacements

Reject if $`1\in A`$. For each component $C$ take its internal measured clauses and impose these extra constraints for every crossing product.

* For a selector in $C$, forbid its trigger unless $`p\in A`$.
* For endpoints in $C$, require $p=0$ unless $`[x_i=b]\in A`$.

Encode the latter equality by two binary clauses. Try fixing the bits of $C$ in order by unit propagation on the resulting local formula, preferring zero. A successful full assignment can replace $C$ in **any** solution. Every touched crossing is killed either locally or by an unchanged exterior factor in $A$. This also justifies doing all successful replacements consecutively. No independence of the affine constraints between components is presumed.

This uses the idea of an autarky, an assignment satisfying every clause it touches, as in [Heule et al., Definition 5](https://benjaminkiesl.github.io/publications/pruning_through_satisfaction_heule_kiesl_seidl_biere.pdf#page=7). The test above may omit incident clauses through their exterior factors. Its guarantee concerns replacing part of an existing solution.

**Every component disjoint from $B$ succeeds.** Substitution of its low vector annihilates each incident hidden product identically and fixes the disjoint products. It sends $Q$ into $Q$. Applied to a measured crossing, it leaves either zero or an affine factor in $A$. Thus the low vector satisfies the boundary rules and the internal products.

In fact the local formula is equivalent to the internal hidden pairs with the same boundary. For the nontrivial direction take a satisfying assignment of this smaller formula and fill the exterior from any solution of $A$. All crossing hidden products vanish. Expand any internal measured product in hidden products. The sum of disjoint terms is affine, since its exterior quadratic monomials cannot cancel against internal or crossing terms. This sum belongs to $A$ and vanishes on the chosen exterior. The internal and crossing terms vanish too, as needed.

In coordinates translated by $z$ the smaller formula is Horn. Incoming equalities agree with the low vector, so each is an equality of two translated bits. Outgoing requirements are units. Under any partial assignment, unit propagation therefore detects inconsistency on the smaller formula, hence on the explicit superlist. The greedy test succeeds. **At most $k$ components remain.**

### Which bits need guessing

At each selector remove one sign's entire arm from the measured product list and compute the rank. If each of the two separate removals lowers rank, every hidden spanning list uses a product on each sign. One must trigger low, so this selector belongs to $B$. Equivalently the projection of the dependency space to the indices of the arm fails to be onto, since surjectivity would express every removed row in the remaining span. The code uses this second rank test.

Add the successful replacements as pins to $A$. For each remaining component select its compulsory bit if found. Otherwise select **every selector** in it. Take a basis of these bits modulo the affine equations, their pins and the constant one. If $g$ independent bits remain, enumerate their values. A reading with more than $k$ pending components or two compulsory bits in one pending component can be skipped. A prior affine contradiction already suffices for exclusion.

Run the [ordinary propagation](affine-projections-pay-for-two-hidden-parity-selectors.md#the-local-search) on each resulting affine system. Test each selector sign with its pin and all triggered equations together. Reject if neither sign works. If just one works add that whole trial, to stability. At a promised reading **every surviving case extends**, even with arbitrary further pins followed by this propagation.

To prove this, start with any solution of the stable affine equations. Keep the bits of all pending components in which every selector was selected. Keep every fixed bit everywhere. Set all remaining bits low.

* An unfixed selector outside the retained components is undeleted, since the one possible deletion there has been fixed. It disables every hidden product it selects.
* A fixed active trigger has its endpoint equation in the stable system. In a retained component the endpoints keep their old values. Elsewhere every deletion has been fixed. If one endpoint is fixed, its mate is fixed too. If neither is fixed, the two low values satisfy the equation.

Thus all hidden products, and hence the measured list, vanish. The new word respects all pins. The public algorithm need not find the low vector. It fixes subsequent bits greedily by repeating the propagation, then checks the full word. A failed greedy completion on another reading leaves a case open. Only exhaustive contradictions give a NO. A completed verdict is sound on every reading of the legal map.

Try the paired readings in increasing order of $g$. With $L$ the input length, the deterministic cost through a promised reading is

```math
2^g\mathop{\mathrm{poly}}\nolimits(L),\qquad
g\le k\max(1,r).
```

Here $r$ is the largest number of new independent guesses in any one pending component lacking a compulsory bit, taken as zero for an empty list. A cap on $g$ holds for all attempted readings, with OPEN allowed if none finishes. The unbounded version always has $`g\le n`$ on $n$ recovered bits. The lift checks the original equations. This is a witness tool for promised maps. Neither complexity objective follows.

## Where the old branching policy spends the width

The [checker](../experiments/check_conflict_first_splits_with_one_hole_per_parity_component.py) defines three small lists. In an affine mask $2u+e$, $u$ marks the variables to sum and $e$ is the constant bit. On each small list the dimension of the projection of the initial affine solutions to the deleted positions equals the number deleted.

* On `SIX` the two deleted bits are the first two sites. There are $21$ generating corners and $22$ measured. The minimum Horn deletion cost rises from two to three. The first three proposed masks are $64,41,24$. After propagation, the two children's deleted ranks are respectively $`(2,2),(2,0),(2,0)`$. There are four solutions and even unassisted unit greedy succeeds.
* On `EIGHT` the first three sites are deleted. The analogous masks $32,193,80$ give $`(3,3)`$ each. No sign pair is compulsory.
* The following `LOCAL` example makes the first proposal expensive even when other proposals succeed. This is a bound on [one implementation](../experiments/charged_components_from_public_cross_dependencies.py), which first splits on a selector with neither sign free, tries the bit before its endpoint forms, and explores both children before excluding it.

Take bits $`(a,b,x,y,r,s,i,v)`$ in increasing order from least significant. A row $`(j,d,u,w,e)`$ stands for $`j=d\Rightarrow u+w=e`$. Use the rows in this order, with $a,b$ deleted.

```math
\begin{aligned} &(i,0,y,s,1),\ (b,0,y,v,0),\ (b,1,a,x,0),\\[0pt]
 &(a,1,x,s,0),\ (b,0,x,i,0),\ (a,1,r,s,0),\\[0pt]
 &(r,1,a,v,1),\ (y,1,r,i,0),\ (a,0,i,v,0),\\[0pt]
 &(r,1,y,v,0),\ (a,0,x,v,0),\ (i,1,a,s,0),\\[0pt]
 &(b,1,a,y,1),\ (b,1,r,s,0),\ (b,0,a,v,0),\\[0pt]
 &(b,0,s,i,0),\ (b,0,a,r,1),\ (i,1,y,v,0).\end{aligned}
```

At $z=0$ only the all-zero corner of the first row fails the agreement bound. Omit it from $F$. The first $17$ products sum to zero, so the missing indicator is recovered using its mate. Direct binary elimination gives rank $17$, the affine equations

```math
 a+b+y=0,\qquad 1+a+b+x+r+s=0,
```

and no nonzero polynomial in $Q$ on $a,b$ alone. The checker verifies that the $36$ corners are the complete closure and the solutions are $10,55,119,137$.

Consider three states of a copy, untouched or with $i$ fixed to one of its two values and its triggered equations added. Every state allows all four shared values $a+2b$ as **affine trials**. For example codes $0,1,2,3$ lift to $32,9,10,35$ in the low state and $68,237,202,99$ in the high state. Single tests of a shared selector include its entire arm. The following entries are the remaining possible shared codes.

| State | $a=0$ | $a=1$ | $b=0$ | $b=1$ |
|---|---|---|---|---|
| $i=0$ | $0,2$ | $1,3$ | $1$ | $2,3$ |
| $i=1$ | $2$ | $3$ | $1$ | $2,3$ |

Consequently each test separately admits a common choice across arbitrary copies in different states, namely $2,3,1,3$ in column order. An untouched state contains both pinned states. Any local test on a private bit can use its own shared code, because all other copies admit every code. [Lean](../lean/JoiningParityProbesOnSharedBits.lean) checks explicit lifts and this gluing implication for arbitrary index sets. The private selectors $y,r$ each admit both signs in both pinned states, as separate affine tests. In order $y=0,y=1,r=0,r=1$, witnesses are $32,10,10,55$ in the low state and $68,222,68,119$ in the high state. Only $119$ solves the complete high copy. In an untouched copy neither sign of $i$ is free. With $i=0$ the affine equations alone leave $y+s$ undetermined. With $i=1$ they leave $a+s$ undetermined.

### A growing comparison on the same selector budget

Use $`m\ge1`$ copies sharing just $a,b$, and a third deletion $c$. Start the order with two unused bits followed by $m$ early pairs $`p_h,q_h`$, the six private bits per copy, then $a,b,c$. Append eight pairs $`U_j,V_j`$, indexed by three-bit strings $`j=(j_a,j_b,j_c)`$ with $`j_a`$ least significant. On each tuple add

```math
 a=j_a\Rightarrow U_j=V_j,\qquad
 b=j_b\Rightarrow V_j=a,\qquad
 c=j_c\Rightarrow U_j+a=d_j .
```

Take every $`d_j=1`$ for NO. For YES change just $`d_5`$ to zero. All three legs are active on exactly the tuple of shared bits itself. Fewer than three active legs form a forest on $`U_j,V_j,a`$ with a single fixed vertex, always solvable. Thus YES requires $`(a,b,c)=(1,0,1)`$ and permits exactly local solution $137$ on each copy. It has $i=0$ everywhere.

Add the early equalities $`i_j=1\Rightarrow p_h=q_h`$ using copy index $j$ and pair index $h$. Use either just $h=j$ or **all** $j,h$. Complement every copy's $i$ on the supplied lists so the successful local sign is tried last. This bijection also translates $z$. Use both forbidden corners for every new row. They satisfy the agreement bound. The big endpoint component contains $a$, the six private bits per copy and all triangle endpoints. Sites $b,c$ are separate, and each early pair is separate. There are $`21+8m`$ old sites, width $`3m+1`$ and $`38m+48`$ measured corners in the first construction, plus $`2m(m-1)`$ more in the second. In each case $F$ uses $m$ fewer corners.

**Closure.** A new indicator would have to use an existing scope by its cubic coefficient. Its difference with an old indicator on that scope would be in $Q$ and supported on that scope. Each early product has private quadratic monomials. A triangle's three quadratic parts are

```math
 aU_j+aV_j,\qquad bV_j+ab,\qquad cU_j+ac .
```

The first has two private monomials, the others each have one. Thus when targeting a triangle scope only its own leg can be used from the added terms. In particular neither of the last two scopes contains **both** private monomials of the first leg. No combination from other copies can leave a nonzero term supported only on the shared sites, by the local restriction of $Q$ to $a,b$ and disjointness of private variables. On an early scope, after removing its own product, only a function of one $i$ could remain. Both values occur on genuine local solutions, so it vanishes. On a local scope only its own copy can contribute. This proves the stated closure and gives exactly the separate affine equations of the copies as the global affine part.

**Search.** The earlier reader visits scopes in lexicographic order of triples. The early pairs put all $m$ private selectors $i$ first. After any prefix of their pins, the affine trial space is exactly the joined copy states, with the early equalities already activated and otherwise unrestricted new bits. Indeed the private and shared tests above all succeed. A single shared test adds at most one leg in each triangle, and either test of $c$ works as well. The early equalities are simultaneously feasible. No further pin results. The next untouched $i$ still has two nonfree signs by the local tests, even if every early equality is already implied.

The depth budget of the earlier search is at least $m$. Thus rejection visits at least $`2^m`$ leaves before it can finish. The two unused bits absorb the choice of first plane basis in the raw reader. All later sites are recovered in order up to translations, which preserve this NO argument. On the specified complemented list the only possible accepting pattern is last, giving the same lower bound for YES in that convention. No assertion on the order of YES leaves after arbitrary translations is needed.

**Different public decision.** The private triangle monomials make both arms essential at each of $a,b,c$. No other site can be compulsory. After safe replacements, at most three guesses remain in total, even as $m$ grows.

## Comparison with explicit search

Grant [the earlier comparisons](finding-the-external-component-in-a-hidden-parity-split.md#input-and-cost-comparison), including ElimLin, enumeration with unit propagation, explicit backdoors and [Dreier, Ordyniak and Szeider, JCSS 2024, Theorem 19 and Corollary 20](https://repositum.tuwien.at/bitstream/20.500.12708/208047/1/Dreier-2024-Journal%20of%20Computer%20and%20System%20Sciences-am.pdf#page=17). With only one early link per copy, fixing $a,b,c$ separates the rest into bounded pieces. A direct comparison with component depth therefore needs the [all-links case](../experiments/check_connected_parity_arms_before_component_decomposition.py).

In each untouched part $`(y,s,i,v)`$ the measured list has two pairs of clauses with opposite common literals on $i$. In a $q$-Horn weighting opposite literals sum to one and each clause weighs at most one. Summing the two clauses of one pair forces its common literal to have weight zero. Both opposite literals cannot have weight zero. The four clauses also violate Krom. The two clauses of just one pair contain an incidence cycle, relevant to [the explicit forest target, Theorem 1.1](https://arxiv.org/pdf/2611.12321#page=4). These are separate obstacles within every copy.

As long as fewer than $m$ sites have been fixed, some early pair remains untouched and joins every untouched part through its selector. Follow that component through syntactic restrictions and decomposition. Each fix touches at most one new part or early pair. This forces depth at least $m$ for the displayed obstructions. Stronger preprocessing can invalidate that comparison.

The two scripts tested $m=1,2,3,5,8$ with both verdicts and both early link choices. At $m=8$ the all-links case has $456$ generators and $464$ measured corners on $85$ sites. Both arrangements at width $25$ gave $1024$ and $1025$ earlier nodes on YES and NO respectively, against six and eight new cases. Alias testing, plain greedy and elimination on the recovered product equations declined. **Subset enumeration solved both.** On the single-link lists the actual successful subset indices, starting at zero, were $`(0,1,2)`$ on the first trial and $`(0,18,66)`$ on trial $1323$ respectively. The comparison concerns the tree of the specified rule, with no lower bound on arbitrary public search or even on the fixed-budget problem.

### A rank still unpaid

Replicate `EIGHT`, identifying its first three bits and keeping the other five private. Call the first three $a,b,c$ and the last bit of a copy $v$. Locally the product rank is $12$ and rises to $19$ on adding the seven multilinear monomials of degree at most two on $a,b,c$. Thus no other copy can contribute to a difference on one scope. The measured closure is exactly the union, the affine rows are the separate $a+v$ equations, and each selector has at least one dispensable sign, since the same local representations work in all copies.

The endpoint component of $a$ contains four private bits per copy at masks $8,32,64,128$ before replication. Its boundary requires $a=1$, $v=0$ and $a=v$. The component of $b$ contains mask $16$ in each copy. Both signs of $b$ must be disabled by its boundary. Site $c$ alone is safely fixed to one. No component contains more than one deletion. In the first pending component the selectors are $a$ and the sites at masks $32,64,128$ in each copy. In the second they are $b$ and mask $16$ in each. After the affine equations the new ranks are $`2m+1,m+1`$. Thus $g=3m+2$ even though $k=3$. Checks through $17$ copies gave OPEN at cap three. Unassisted greedy and the previous search return YES. The rank estimate can grow even on easy inputs.

### Checks at the physical entrance

On `LOCAL` append $`(a,1,x,y,0)`$ and $`(y,1,a,v,d)`$. The two values $d=0,1$ give the sole old solution $10$ and no solution respectively. There are $39$ generators and $40$ measured corners. At mixing seed $82279$ each input has $543$ bits and $626$ rows. The checker fixes the two row digests, calls `public_word` with budget and cap two, and audits the original rows and the old reading on success. It used two and four cases. The previous search, enumeration and elimination **after recovery** already decide both. Elimination on the raw rows and the alias test both declined. One of the two paired readings let greedy accept YES.

The growing comparisons start at the measured lists. Full closure was also computed through three copies for the two link choices and through four for the rank example. At seed $87439$ the smaller random comparison retained $1250$ closed instances, with $854$ extra corners across them, $1200$ satisfiable and $50$ unsatisfiable. All agreed with full enumeration and an independent rank calculation by deleting arms.

Reproduce from the project root with `PYTHONPATH=experiments python3 -B experiments/check_conflict_first_splits_with_one_hole_per_parity_component.py` and `PYTHONPATH=experiments python3 -B experiments/check_connected_parity_arms_before_component_decomposition.py`. For the gluing lemmas use `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/lean/JoiningParityProbesOnSharedBits.lean` in the mathlib workspace. Lean 4.19.0 at mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` reported `propext` for `full` and `common`, plus `Classical.choice` and `Quot.sound` for `family`. The algorithm and closure arguments above remain mathematical proofs outside Lean.
