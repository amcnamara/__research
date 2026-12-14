# How many affine tests remain after inserting unary guards

December 14, 2026. Family 947. Synthesis for `finding-one-public-word-under-mixed-affine-readouts-of-hidden-guards`. The [ordered reader](one-affine-guard-per-bit-with-logarithmically-many-readouts.md) at `fa897b21f` charges every remaining affine readout in its exponential parameter. Counting all affine rows can overcharge this step by a linear amount.

The [insertion procedure](../experiments/inserting_unary_guards_between_ordered_polar_planes.py) at `80fbb9ff1` minimizes the number of extra affine tests **for a supplied order of the polar rows**. It needs no signs or affine tails of those rows. The [second procedure](../experiments/minimizing_affine_tests_on_lifted_polar_families.py) at `45c85f8e8` minimizes over all orders at bounded excess of support dimension over polar dimension. This uses the receiver's [polar acquisition](../experiments/acquiring_an_order_before_mixed_affine_readouts.py) at `0121e025c`. Both tests concern the original polynomial span and apply even when its common zero set is empty.

## Which products can lift

Work over the binary field with rows of degree at most two, wanted zero. Let $F$ be their span, $V$ the linear coordinate forms on the primary bits and $A$ the subspace of $V$ consisting of linear parts of affine rows in $F$. Write $`\epsilon=[1\in F]`$. Include constants when testing membership. The dimension of the affine rows is $`\dim A+\epsilon`$.

For a quadratic $f$ write its polar as the alternating form

```math
 B_f(s,t)=f(s+t)+f(s)+f(t)+f(0).
```

The polar image of $F$ has dimension $m$. Each nonzero polar of an affine product has rank two. Its image in $V$ is the plane spanned by the two linear parts. Conversely, on fixing a basis $`a,b`$ of a rank-two image plane, the only product lifts of that polar are the four polynomials $`(a+c)(b+d)`$ for bits $`c,d`$. Indeed the product support is one of the four cosets of the common kernel. Each coset occurs, and the alternating form on the two-dimensional quotient is unique. Test all four for membership in $F$. Every successful lift has the same normal plane. Arbitrary choices of the signs among the successes work independently.

The lift test matters. In $`\langle xy,(1+x)z,x\rangle`$ the polar of the sum of the first two rows has plane $`\langle x,y+z\rangle`$, yet its affine tail contains $z$ and adding $x$ cannot put it in that plane. In $`\langle xy+z,1+z\rangle`$ the only two lifts are $`xy+z`$ and $`xy+1`$. Neither is a product.

## The optimum at a fixed order

Take an independent polar basis in **suffix-first order** with planes $`P_1,\ldots,P_m`$. Define

```math
 \begin{aligned}
 W_0&=0,\qquad W_i=W_{i-1}+P_i,\\[0pt]
 d_i&=\dim W_i-\dim W_{i-1},\\[0pt]
 a_i&=\dim(A\cap W_i)-\dim(A\cap W_{i-1}),\\[0pt]
 q_i&=\dim(A+W_i)-\dim(A+W_{i-1})=d_i-a_i .
 \end{aligned}
```

A zero $`d_i`$ is fatal by the [normal growth criterion](the-same-remaining-equations-after-every-rank-one-guard-choice.md#count-how-many-guards-can-be-kept) at `26220b6a3`. Assume all increments are positive and each lift test passed. A unary guard is an affine coordinate required to be zero, with activation one. The minimum number of supplementary affine equations is

```math
 k=\epsilon+\sum_{i=1}^{m}[q_i=0]
   =\epsilon+\dim(A\cap W_m)-D+\sum_{i=1}^{m}[q_i=2],
 \qquad D=\dim W_m-m.
```

**Upper bound on insertions.** Let $U$ be the span of all inserted unary normals. Each increases the accumulated normal space, so these normals are independent. Any vector in $`U\cap W_i`$ uses only unary rows inserted before plane $`P_i`$. Otherwise the last later unary contributing would be dependent on its predecessors and the accumulated planes. Hence the increment $`u_i`$ of $`\dim(U\cap W_i)`$ is at most $`d_i-1`$. Equality to $`d_i`$ would leave no new normal at that plane. We also have $`u_i\le a_i`$ by the injective inclusion of the corresponding quotient spaces. Outside $`W_m`$ at most $`\dim A-\dim(A\cap W_m)`$ further independent directions are possible.

**Attainment.** Extend a basis of $`A\cap W_{i-1}`$ to one of $`A\cap W_i`$. Just before adding $`P_i`$ insert any $`\min(a_i,d_i-1)`$ of the new vectors, with signs giving actual affine rows in $F$. The accumulated space before this group of insertions is exactly $`W_{i-1}`$. The plane still increases it, and the result is $`W_i`$. Finally extend a basis of $`A\cap W_m`$ to one of $A$ and insert all its new directions. This is the elementary adapted-basis construction for two flags, here a chain and one subspace. Compare [de Shalit, chapter 2, Lemma 1.1](https://ma.huji.ac.il/~deshalit/new_site/files/F-isocrystals.pdf#page=14), lecture notes as checked December 14. The additional constraint here reserves a fresh normal at every plane. All choices use Gaussian elimination.

The loss at layer $i$ is one exactly for $`q_i=0`$. The constant one can never be a guard. Summing, using $`q_i\in\{0,1,2\}`$, gives both expressions for $k$. [Lean](../lean/InsertingUnaryGuardCost.lean) at `739b07949` proves the layer inequalities and their sum from the dimension hypotheses. The geometric argument providing those hypotheses and the construction of the chart are separate.

## Optimization without a supplied order

The final support $`W_m`$ is intrinsic, since the image of a sum of polar maps lies in the sum of their images. The quantity $D$ counts exactly the steps with $`d_i=2`$. By the second cost formula it suffices to minimize how many such steps also have $`q_i=2`$. In particular any two feasible orders differ in cost by at most $D$.

Grant the [polar-basis acquisition and coverage](recovering-an-order-before-logarithmically-many-mixed-affine-tests.md#find-a-polar-basis-before-using-any-affine-signs) by `labels` and `families` at `0121e025c`. The interface needed here is a polynomial list of all product families of the form

```math
 p=g b,\qquad g'\,=L\ne0,\qquad b\in B,
```

where the prime means linear part, $g$ has a fixed sign, and $B$ is a supplied linear subspace of affine forms. The list must cover each liftable rank-two polar by at least one representative. To see the coverage once the polar pivots are found, follow a decomposable polar until the first pivot direction that does not annihilate it. Its contraction is then the unique nonzero pivot label $L$. Every product lift uses one affine factor of that linear part, possibly after changing the factorization. With either sign fixed, $`g b\in F`$ is linear in $b$. The receiving acquisition supplies such a cover whenever a valid presentation exists. This pivot-finding step is a premise taken from that result. The following exchanges explain why the optimization needs no enumeration of the members of a family.

**First take any one-dimensional step.** Suppose a completion to $m$ planes exists at current span $W$. Let a candidate add exactly one new direction $z$ modulo $W$. Put it next. Follow the old sequence up to the first old step after which $z$ is in the accumulated span. Such a step exists by intrinsic support. Until then the intermediate spaces are the old ones enlarged by $z$. At the catch-up step the old increment drops by one. If the old increment were two, we would have $`m+1`$ strictly growing planes. Their polar rows would be independent, because every linear combination of earlier maps has image in the previous space. This is impossible. Thus drop the now redundant step and retain the rest. The inserted step contributes no rank-two quotient jump. Earlier enlargements can only decrease each later quotient increment. In particular the exchange preserves optimality if applied to an optimal completion.

**Then branch on a family.** Once no single-normal step remains, for a prospective jump require independence of $`L,b'`$ modulo $W$. Among eligible members minimize

```math
 [\dim(W+A+\langle L,b'\rangle)-\dim(W+A)=2].
```

If $`L\in W+A`$, any eligible member is cheapest. Otherwise first solve the linear condition $`b'\in W+A+\langle L\rangle`$. Check a basis of this solution space for a member outside $`W+\langle L\rangle`$. If none works, check an unrestricted basis of $B$ for an eligible member.

Why one cheapest member suffices needs care. In any optimal completion starting with this family, immediately fill out all the other available directions of the family. Since $L$ is now present each of these costs only one new normal, so the previous exchange applies successively. The resulting span is exactly

```math
 W+\langle L\rangle+\{b':b\in B\}.
```

Every way of filling this span from the same family uses one two-normal step followed by the same number of single-normal steps. Replace this whole segment by the cheapest eligible member and then a basis completion in the family. The following part of the old list still grows strictly, so the result is again optimal. Afterwards it is safe to return to arbitrary single-normal steps.

At most $`2m`$ signed families at each of $D$ levels give a deterministic $`(2m+1)^D`$ times polynomial bound on search work, with an extra polynomial for the tree depth. Check the numerical cap on $D$ before entering the recursion. Within that cap `best` either returns an optimum certificate or finds that there is no presentation. Above the cap `None` is a refusal. At zero polar rank, process the affine equations directly. An arbitrary system can also have a negative value of $D$ if its polar dimension exceeds its support dimension. No ordered presentation is then possible.

Every independent ordered system of guards plus affine tests has been considered. In fact any relation among its genuinely quadratic guard polars would contradict strict growth. Hence those guards account for exactly $m$ polar rows. The remaining independent guards are affine. Their number is precisely what `fill` optimizes for that order. This conclusion concerns **affine** supplements. Allowing arbitrary quadratic supplements instead gives the [different fixed-threshold question](certifying-an-ordered-guard-subspace-in-the-original-equations.md) at `6fe1afc35`.

## Order can cost a linear number of tests

In each of $t$ independent blocks take the five rows

```math
 a_i b_i,\quad c_i d_i,\quad e_i f_i,\quad e_i+a_i,\quad f_i+c_i.
```

Add the single affine row $`1+\sum_i (b_i+d_i)`$. Every nonzero derivative has rank at least two. Moving two different planes gives two independent linear parts. A displacement confined to just one plane and killing the affine rows would have to be zero. There are no other simple polars, since different pair forms add their ranks.

Modulo $A$, the three planes in a block are represented by the pairs $`(a_i,b_i),(c_i,d_i),(a_i,c_i)`$, subject to the one global relation on the second coordinates. Start with all third planes, then all first and second planes. Only the last step fails to grow after quotient, so the cost is one. Start with all first and second planes instead. They still add all the $`a_i,c_i`$ and the third planes now each cost one, leaving $t$ tests. Both polar orders grow by two before quotienting. This is an obstruction to using an arbitrary order with no bound on $D$. A single active $`b_i`$ solves the displayed equations directly. The cost is specific to this reduction.

A different obstruction concerns always picking a family with the cheapest immediate jump. Take

```math
 ab,\quad cd,\quad (a+c)e,\quad (b+d)f,\quad e,\quad f .
```

No rank-one derivative exists. Of the fifteen nonzero polar sums, exactly the four displayed polars have rank two. Starting with the last two product planes minimizes immediate quotient rank at each step. Afterwards either of the first two fills all six directions and leaves the other dependent. No single-normal extension was available before the failure. Among all 24 orders, twelve fail, four cost two and eight cost one. Taking the third, first, second, then fourth achieves one. This explains the need to compare families even when each individual choice of representative is optimal.

## Reproduction and uptake

The [comparison](../experiments/checking_affine_insertion_costs_against_unary_chains.py) at `9d3da8bf6` recovers normal planes independently from truth supports. It tries every possible placement of unary normal directions on the small controls. On all 29,212 three-bit row spaces it compares `best` with the independent minimum. For polar dimension at most two it checks all basis orders. At dimension three even the first plane and two subsequent increases would require four coordinates, so it tests one independent order per such space. The 93,507 prescribed trials give 68,464 refusals and respectively 4,377, 16,242, 4,382 and 42 costs from zero through three. Every accepted chart is compared on every primary word. The first growing control retains the cost gap through twelve blocks after mixing the input and output bases. Its two unmixed polar orders are transported through the input change for this comparison.

On both 239-clause signs of the six-bit crossing example, the first public order at `0121e025c` uses two tests. Optimizing uses one and trial seed 94 returns primary integers 56 and 47. The matched examples force $`e=f=a=1`$. Both 257-clause signs have one solution and give 0 and 16. Replacing $cd$ by $`c(1+d)`$ gives both 269-clause negatives. The test enumerates the truth sets separately after the trial. Every hit expands to a word checked against all original clauses.

The receiver adopted `fill` and `sample` in `0121e025c`, keeping its own first-order search. With bounded $D$, its additive loss in tests is bounded by $D$. The group-product trial costs $`4^k`$ times polynomial work, succeeds with probability at least three quarters with fresh random activities on every covered YES, and only returns checked hits. A miss alone does not prove emptiness. Under a logarithmic cap on $k$ and a fixed cap on $D$, check both before running the corresponding exponential stages to retain a polynomial clock on all inputs. Neither cap is known for general SAT.

The clean archive reproduced the two Lean 4.19 results without axioms, odd center and 2,048 fixed-host checks. The original order-twenty lead and stitch were sampled on both 239-clause signs at 1,953,675,383 labels. Both calls per shortened 3,144,952-row print passed with weights 270336 and 306240 or 306242 under 393119. The original selector fixes its own sign bit.

```sh
python3 -B experiments/checking_affine_insertion_costs_against_unary_chains.py
lean --trust=0 -DwarningAsError=true lean/InsertingUnaryGuardCost.lean
```
