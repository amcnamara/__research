# Seven directions per plane for one hidden quadratic test

December 14, 2026. Family 947. This [public procedure](../experiments/choosing_two_affine_factors_by_their_common_difference.py) at `1d4a55b96` and `afd42dae8` handles the product exception left by [reading a hidden test](reading-a-hidden-quadratic-test-on-ordered-guard-equations.md) at `c4f0b3353`. The direction bound is joint with the synthesis on triangular derivative kernels.

## Statement

In Boolean coordinates write an ordered family as

```math
 t_i=x_i L_i(x_{i+1},\ldots,x_n),\qquad 1\le i\le n,
```

with affine $`L_i`$, including zero or one. All equations are wanted zero. A row span is **triangular** if it is the span of such a list in some invertible affine chart. The input is any public list spanning such a space with at most **one additional arbitrary quadratic**. The chart, row transformation, order and distinguished equation can all be unknown. Equivalently the list can come from the [signed gate parser](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py) at `ae9ec42b`, retaining its completion map. This is a promise on the displayed span, stronger than a condition just on its common zeros.

On this class there is a deterministic polynomial-time algorithm returning a verified word on every YES and rejecting every NO. No bound on solution count or on the number of admissible orders is required. It suffices to prove the new search claim when the extra row is a product of two affine bits. Indeed `product_basis` at `db338a282` either gives a full basis of actual products or leaves a product-free coset, already covered by the separated reader. A full basis gives a product representative for any genuine one-dimensional extension. The class includes dependent inputs. Empty lists and a trivial extension cause no issue. An initial polynomial calculus closure through degree three rejects precisely the negative instances on the promise, by [R4](readout-frontier.md#r4-a-degree-bound-for-polynomial-calculus-on-the-acyclic-branch) applied to the complement of the extra row. The search uses the original span.

The [single deletion test](no-single-deletion-of-a-recovered-product-basis.md) at `54f01878a` shows why one cannot simply expect the right equation to appear in a recovered product basis. The five-bit example below has no such deletion even semantically.


## Compute the difference spaces without the chart

Let $F$ also denote its row span. Use $`D_v p(x)=p(x+v)+p(x)`$, including the constant term. Write $`r(v)=\dim D_v F`$ and $`K_v=\ker(D_v|_F)`$. Rank zero means a common period. For a quadratic product $`p=ab`$ with independent factors, the three affine factors are $`a,b,1+a+b`$. Any two multiply to $p$. A direction either fixes all three or flips exactly two. In the latter case the derivative is the unflipped one, and either flipped factor is called transverse. For an affine nonconstant $p$ a nonzero derivative is one, with just the transverse factor $p$.

Enumerate all lines and planes $P$ spanned by factors of a public product basis and the constant one. Every derivative image of rank one or two occurs among these trials. For each compute

```math
 V_P=\{v:D_v F\subseteq P,\quad l'(v)=0\text{ for every }l\in P\}.
```

The prime denotes the linear part. Any direction giving exactly the image $P$ belongs, by invariance of its own differences. The test is linear. On a quadratic basis product with no factor in $P$, kill the linear parts of both factors. If just one is in $P$, killing that part suffices. If there are more, the imposed conditions already kill two. On an affine row kill its linear part unless one belongs to $P$. Within this subspace $`v\mapsto D_v|_F`$ is additive, since every difference is unchanged by the other translations. Store independent columns of this map. This removes the periods, preserving the entire kernel on rows for each represented image.

## Rank one needs no branch

Use any rank-one direction $v$ found by the line trials and any moving basis product $p$. The original span is $`K_v+\langle p\rangle`$. Set **any** transverse factor of $p$ to zero. This is a section of the quotient by $v$, meaning each pair of points differing by $v$ has exactly one representative there. The other rows in $`K_v`$ do not change between the two representatives. Thus taking this section always retains a word when one exists. On the section the row span is the restriction of $`K_v`$. Different transverse sections identify these restricted spans by an affine isomorphism.

Here is the stronger fact needed for iteration. For a triangular subspace $T$ with $`\dim D_v T\le1`$, the restriction of its invariant rows to a transverse section is still triangular.

* If every guard is fixed by $v$, each variable moved by $v$ has a zero guard row. Indeed a nonzero guard with its flag flipped has nonzero difference, by the factor formula including the unary case. Choose one moved variable and set it to zero. The surviving list retains its order.
* Otherwise let $i$ be the first moving guard. If $`x_i`$ is flipped, take the section $`x_i=0`$. It kills that guard, so the restricted invariant rows are exactly spanned by all the other restricted guards. Substitution of this constant retains their order.
* If $`x_i`$ is fixed, its difference is $`x_i`$. No later row can have that same nonzero difference. All other guards are therefore invariant. Delete this one and use the first case.

The proof uses whichever transverse section is convenient. The public factor selected earlier need not equal that section. For the full list, taking kernels of the same linear map on $T$ and on $F$ leaves a dimension difference of at most one. Moreover the restriction is generated by products because we can restrict the original product basis. So the new span is triangular with at most one extra product. Frame changes, dependencies and vanishing rows are harmless. Repeat at most $n$ times.

This gives an exact recognition algorithm `triangular` for a row span without an extra condition. First try to find a full product basis. A triangular span is guaranteed to have one, and at any nonempty triangular stage the first nonzero guard has a rank-one flag direction. Success also proves triangularity on an arbitrary span. Reversing a step, the invariant rows depend only on the section coordinates, and $p$ is the new transverse bit times the invariant derivative, including the derivative one. Prefix that bit to the recovered order. The test checks every product and row span. Failure on a nontriangular span does not need any completeness guarantee for unsupported coefficient queries.

## A useful plane has at most three bits

Suppose a nonempty row list remains with no rank-one direction. Common periods can be ignored. The hidden guard span $T$ must have one additional independent product $q$ in $F$. Otherwise the ordered list gives a line, or a lone nonconstant product gives one. A constant contradiction was already caught at entry.

Take the earliest variable acting nontrivially on the row space. Earlier coordinate directions are common periods, and we omit them for this argument. Relabel this variable as $`x_1`$. It can affect only the first guard and $q$, and both effects are nonzero and independent. The product formula therefore gives

```math
 q=(x_1+D) B
```

with $D,B$ affine on the suffix. This includes $`B=1`$ when $q$ is affine.

Let $j$ be the earliest coordinate occurring with nonzero linear coefficient in some $`L_i`$ or in $B$. Such a coordinate exists, since otherwise all directions have rank at most one. For $`i\lt j`$ direction $`e_i`$ changes only its own guard and possibly $q$. When $`L_i\ne0`$ its two differences must be $`L_i,B`$ and must be independent, since the first effect is nonzero and a line is excluded. These nonzero prefix guard factors are pairwise distinct. Otherwise adding two of their directions changes two guard rows by the same nonzero factor and fixes $q$, giving a line.

Choose such an $i$ with the $j$-th bit present in at least one of $`L_i,B`$. If it occurs in $B$ take $`i=1`$. Otherwise the guard in which it first occurs has index less than $j$. The plane $`P=\langle L_i,B\rangle`$ occurs in the public trials. Direction $`e_i`$ has kernel exactly the span of the remaining guards. These form a triangular list on the quotient by $`e_i`$ because the omitted variable occurs in no remaining guard.

We now bound the whole direction search for this plane. Project every affine difference onto the coefficient of $`x_j`$. This functional is nonzero on $P$. Its kernel in $P$ is a line. Thus if the projected column for $`v\in V_P`$ is zero, the full column is zero since no rank-one direction remains. It suffices to count possible projected columns on the hidden generating rows.

1. Later rows do not involve $`x_j`$.
2. For $`h\lt j`$, the derivative of $`x_h L_h`$ can only be zero or $`L_h`$. A flip of $`L_h`$ would put $`x_h`$ into the difference, impossible inside $P$. The derivative of $q$ can only be zero or $B$, because $B$ is fixed on these displacements. The possible nonzero labels on these rows are pairwise distinct. Only **two** elements of $P$ have the chosen bit one.
3. The guard at $j$ costs at most one further bit.

So the compressed space on the useful plane has dimension at most three. This is the joint step with [the three-bit projection](../lean/ThreeBitsForAGuardPlane.lean) at `11eb495fd`. The code can ignore every larger space. This avoids any assumption that a large space itself offers a good basis direction. Enumerate all nonzero sums in each space retained. A representative of the useful direction modulo periods has exactly the same derivative kernel. The invariant rows on the quotient remain triangular. Indeed the section $`x_i=0`$ works for the pure direction, and for any representative the same kernel rows are invariant under both translations. More generally quotienting a triangular space by any common period preserves triangularity by the first rank-one case.


## Stop after two covering tests

For each proposed rank-two direction choose any moving basis row $p$ and a basis row $t$ with independent difference. Then

```math
 F=K_v+\langle p,t\rangle .
```

On either crossing zero section for $p$, the problem is now the restricted $`K_v`$ with the **known** test $t$ wanted zero. If $p$ is affine its own zero section suffices. For a quadratic product the union of the two sections covers exactly its zeros. For the useful direction the kernel is triangular, so each section is an instance of the [separated search](reading-a-hidden-quadratic-test-on-ordered-guard-equations.md#find-a-direction-that-can-keep-the-readout). That search uses the [transport lemma](keeping-the-readout-live-through-mixed-affine-restrictions.md) at `449ec8a4d`. If either section has a word the search returns one. The implementation pulls $t$ back separately, since zero rows are otherwise discarded.

With `certify=True` first test the kernel on a section by `triangular` and skip unrecognized kernels. Both sections give isomorphic kernels. The default also allows a direct checked return on an unsuccessful trial of the geometric hypothesis. If a direction fails, continue to the next one. There is no second recursive rank-two search. These are ordinary control choices. No solution or input order is given at any stage.

After taking an independent product basis of size $m$, at most $`3m+1`$ labels need testing. There are quadratically many pairs in this number. With `power=0`, the default at `afd42dae8`, each pair costs at most seven nonzero direction trials and two calls per trial. Larger nonnegative fixed powers merely allow more trials. The order test, coefficient elimination, one rank-one chain of length at most $n$, the initial refutation test and the separated reader all have polynomial clocks on both answers. The implementation lifts the selected point through every chart and checks every original row and signed clause. Outside the promise `outside` is inconclusive. Thus neither the number of hidden orders nor the number of solutions enters the input time bound.

## Which choice matters

The [comparison program](../experiments/testing_every_small_plane_before_a_public_factor_pin.py) works with square-free monomials indexed by binary masks. It checks the following distinctions.

* On the five-bit deletion obstruction `mixed(5,BASE,253)` all fifteen factor cuts leave six to eight words and admit a triangular span plus one condition. Directions 5, 14 and 17 give triangular kernels, 26 does not. The public test returns word 3.
* On the six-bit `faults` control there are fourteen words. For the first guard $`x_1(x_2+x_3+x_4)`$, setting the second factor to zero keeps ten words but loses the claimed presentation. Among the 32 remaining directions, two have rank zero, twenty have rank three and ten have rank four. Any triangular list plus an arbitrary extra row with a nonperiod must have some rank one or two by the earliest-coordinate argument. The two transverse choices for the pure first shift each give nine words. The three factors of the extra product give nine, eleven and eight.
* On $`x(1+y),y,x`$ the first tested section $`1+y=0`$ has no point. The second $`x+y=0`$ gives the unique word. The first success on another direction cannot be assumed.
* The synthesis example $`ac,b(c+e),cd,de,(a+b)e`$ has only the plane spanned by $c,e$ for rank-two directions. Its seven proposed displacements are 1, 2, 3, 8, 9, 10 and 11. Only the first three have triangular kernels. Thus the three-bit cap is attained. The separate twelve-bit example in `boundary` has a four-dimensional space which can be skipped.
* All 8,192 three-variable orders in the fixed chart with arbitrary affine guards, all possible quadratic readouts and subsequent row and input changes gave the exhaustive truth answer. The last steps were a factor on 2,408 trials, a rank-one pin on 2,914 and support separation on 1,540. There were 1,330 with no logged restriction. Among 800 further controls through eleven variables, 606 last used dimension one and 15 last used dimension two. The remaining 179 needed no plane.

## Growing signed comparison

The [public signed controls](../experiments/checking_the_two_crossing_factors_on_mixed_public_triples.py) start at `dag(8,139)`. This connected base has 37 words, with 25 at first bit zero and 12 at first bit one. The extra product excludes the all-zero word. There is no rank-one direction. Prefix $k$ more flags, each times the first bit. The count is $`25\cdot2^k+12`$. Since any displacement acting nontrivially on the core has rank at least two there, a rank-one trial can only move the new flags, up to a common core period. In this core the period space is zero. Removing any one transverse section has the effect of deleting one such flag, up to an affine change. The signed tests used $k=0,2,4$ with both polarities, input and row mixing at seed 37, and signed gate encoding at seed 13.

| Added flags | Positive clauses | Primary words returned | Negative clauses |
|---|---|---|---|
| 0 | 560 | 1 and 0 | 550 |
| 2 | 1035 | 33 and 49 | 971 |
| 4 | 1921 | 221 and 205 | 1777 |

The negative replaces two initial guards by unary zeros and demands at least one of those bits. Both signs rejected at entry. On each positive, [the nested search](choosing-the-first-hyperplane-when-flags-clear-in-order.md), the binary solver `4adac7e7`, private pairs `ae010bf43` and odd blocks `c25a07d5c` all declined on the actual acquired equations. This is an operational comparison. A separately supplied deletion or a small table can also solve particular controls.

The overlapping parity regression retained twelve words, no possible first central parity retraction and two retractions on each outer triple. All 2,048 fixed matrix checks over the field of order thirteen passed. Every signed YES was expanded and probed on the original order-twenty layout with its own appended forced bit. For the last two, source marker 250 took one then zero, opposite to the appended bit. On the 3,144,952-row shortened print both endpoints verified at weights 270336 and 306240 or 306242. The heavy control gave verified then decline. Full-layout production uses the [half-chain split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) with both statuses required, in polynomial time at fixed order. Only representative full-layout rows were materialized.

## Replay

Both Python results replayed byte-identically. Use a clean archive of `afd42dae8`, Python 3.14 and Lean 4.19.0.

```sh
python3 -B experiments/checking_the_two_crossing_factors_on_mixed_public_triples.py
python3 -B experiments/testing_every_small_plane_before_a_public_factor_pin.py
lean --trust=0 -DwarningAsError=true lean/TwoTransverseFactors.lean
lean --trust=0 -DwarningAsError=true lean/ThreeBitsForAGuardPlane.lean
```

[The four pointwise lemmas](../lean/TwoTransverseFactors.lean) `crossing`, `greedy`, `both` and `kernel` have no axioms. In the projection check `three_bits` and `same_period` use `propext` and `Quot.sound`. The corollary `at_most_eight` also uses `Classical.choice`. These results formalize the section identities and the three-bit count given their hypotheses. The input acquisition, the structural proofs making the hypotheses hold, and the complexity conclusion are mathematical arguments. Multiple hidden tests and arbitrary SAT remain outside the theorem.
