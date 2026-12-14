# New affine links after one guard coordinate is lost

December 14, 2026. Family 947. Synthesis for `recovering-guard-components-after-a-private-affine-restriction-in-each`. One private pin can expose arbitrarily many independent affine links between the surviving polar pieces of a single old component of excess one. The rank can be linear across every balanced cut of those pieces. The same examples admit a full ordering with zero extra affine tests. This distinction changes the grouping step in the receiver's search.

## What becomes affine

Use squarefree Boolean polynomials, with every equation wanted zero. In some affine coordinates the old rows are

```math
 x_i(c_i+\ell_i),\qquad \ell_i\in\mathop{\mathrm{span}}\nolimits\{x_h:h\gt i\},
```

with possible additional affine rows. Here $`c_i`$ is a bit and $`\ell_i`$ is linear. A nonlinear row has $`\ell_i\ne0`$. Its polar is $`x_i\wedge\ell_i`$, writing $`x_i`$ also for the coordinate on differences. These polars are independent by the earliest index in a putative relation. Write $m$ for their number and $d$ for the dimension of their joint normal support minus $m$. Any nonempty subset of nonlinear rows has support dimension at least its size plus one, from its distinct head coordinates and the last slope.

Impose $`L(x)=b`$ with $L$ linear nonzero, and take $j$ earliest in $L$. Substituting for $`x_j`$ projects normal space modulo $L$. Equivalently, an alternating form $B$ disappears on the new directions precisely when

```math
 B=L\wedge B(v,-),\qquad L(v)=1 .
```

Indeed replace each direction $u$ by $`u+L(u)v`$ in the vanishing condition and expand. This characterization works on any combination of rows and for either bit $b$. Below, “affine” means affine in the row span, before any multiplication of equations.

Let $s$ count earlier slopes equal to $L$. Each corresponding factor becomes a bit and the equation becomes either zero or a unary equation. Every other earlier nonlinear row retains its own earliest head with nonzero slope. Later rows are unchanged. Thus among formerly nonlinear rows only those $s$ and possibly row $j$ have zero projected polar. Among the nonzero projected polars at most one independent relation is possible, and it must use row $j$. In particular the path $`ab,bc,cd`$ with $`d=a`$ gives three independent triangle polars. No new affine row appears.

Fix any direct splitting of the surviving polar space on independent normal supports $`U_i`$, as in the [component calculation](recovering-hidden-polar-components-before-ordering-the-guards.md). Each nonzero product polar belongs to one summand because ranks add and nonzero alternating ranks are at least two. Its two linear factors belong to that support. For an elementary check take two directions on which the polar pairs to one. The two contractions are independent combinations of the factors. Consequently a relation among nonzero projected product polars gives a sum of local affine rows, by collecting products within each summand. **Only products that have become affine individually can increase the crossing rank.**

The [Lean file](../lean/PolarsAfterOnePrivatePin.lean) at `a58901915` checks the kernel equivalence in `lost` and recovers both normal factors from two contractions in `both`, using the wedge of [ResolvingMixedFlagLabels](../lean/ResolvingMixedFlagLabels.lean). The direct splitting, dimension arguments and examples here use the mathematical arguments in this note.

## Charging only the new directions

Put $`U=\bigoplus_i U_i`$. For an affine-normal space $A$, define

```math
 r(A)=\dim(A\cap U)-\sum_i\dim(A\cap U_i),\qquad
 f(A)=\dim A-\dim(A\cap U).
```

Here $`f(A)`$ counts free directions outside the support. A constant contradiction is checked once separately. Start with $`A_0`$, the restriction of the old affine rows, including any old links. Its price is measured against the **new** split. Include affine combinations of the surviving nonlinear products to obtain $`A_1`$. Include the individually collapsed nonlinear products as well to obtain $`A_2`$. These three spaces suffice because any combination becoming affine must cancel all nonzero polars inside the surviving list.

For $`A\subseteq A'`$ the exact increase is

```math
 r(A')-r(A)=
 \dim(A'/A)-\big(f(A')-f(A)\big)-
 \sum_i\dim\big((A'\cap U_i)/(A\cap U_i)\big).
```

A local addition cannot increase the rank. If it is independent the corresponding local dimension increases. Thus $`r(A_1)\le r(A_0)`$. If $a$ of the $s$ earlier rows activate, and $`\delta`$ records whether the formerly nonlinear row $j$ becomes nonconstant affine, then

```math
 r(A_2)-r(A_0)\le a+\delta\le s+1 .
```

Every term on supplied rows and supports is computed by Gaussian elimination. This uses the same rank accounting as [the shuffle lemma](which-crossing-affine-tests-survive-an-interleaving.md) at `8920fdb1b`. It does not charge an affine consequence twice when a later addition makes it local.

## The sharp excess-one bound

When $`d=1`$, the increase is at most $s$. It suffices to consider $`a=s`$ and $`\delta=1`$. In this case the new unary normal of row $j$ is $`\ell_j`$. Indeed its second factor remains nonconstant, and a nonconstant affine product after the substitution must have the same linear part as that factor.

Every nonempty suffix of the old nonlinear rows has excess one. It has excess at least one by the last slope, and each earlier nonlinear head would add at least one dimension on restoring the prefix. Further, the suffix fits inside a single direct support whenever its polars remain unchanged. Otherwise partition its products according to their summands. Each nonempty class contributes at least its size plus one dimensions, exceeding the available total.

If some nonlinear row follows $j$, its suffix is unchanged and the normal $`\ell_j`$ lies in that suffix support. Indeed adjoining row $j$ to the suffix can add just one dimension and $`x_j`$ already supplies it. The extra unary is therefore local.

If $j$ is the last nonlinear row, the old support is spanned by the nonlinear heads and $`\ell_j`$. Consider the space $E$ generated by the $s$ activated heads and $`\ell_j`$ on the restricted flat. If every nonlinear row disappeared the crossing rank is zero. Otherwise take the last surviving nonlinear head. Its slope before restriction was a combination of later nonlinear heads and $`\ell_j`$, by triangularity and the old support description. After restriction all these later heads belong to $E$, including the substituted $`x_j`$ whose linear part must be zero or $`\ell_j`$. Hence $E$ contains a nonzero normal of a single surviving plane. Insert this local direction first in a basis of $E$. At most $s$ more additions can increase the price.

Both bounds are attained for every $`s\ge1`$. Put the $`x_1,\ldots,x_s`$ first, then $`y_1,\ldots,y_s`$, then $z$, then the suffix. Take the rows

```math
 x_i(y_i+x_{i+1}),\qquad y_i z,\qquad 1\le i\le s,\qquad x_{s+1}=p .
```

* At excess one use suffix coordinates $`p,q`$ and append $`zq,pq`$.
* At excess two use suffix coordinates $`p,q,r,t`$ and append $`z(q+r),pq,rt`$.

There is one old component. All $`y_i z`$ share $z$, which joins the suffix as well. In the second case the plane containing $z$ and $`q+r`$ forces both suffix planes into that component by directness. Work backwards from $p$ to join the remaining planes by their second factors.

At $`z=1`$, the new supports are independent planes on $`(x_i,u_i=y_i+x_{i+1})`$ and the suffix pairs. The affine normals are $`u_i+x_{i+1}`$ and either $q$ or $`q+r`$. The only local normal in the first example is $q$ and there is none in the second. To see this, a combination using any $`u_i`$ has a noncanceling coordinate on the next plane or on $p$. The two ranks are $s$ and $`s+1`$ respectively.

## Many links need no separate readout

With $s$ pairs and any strictly upper triangular binary matrix $M$, consider

```math
 x_i u_i,\qquad y_i z,\qquad u_i=y_i+(Mx)_i .
```

The old component has excess one. At $`z=0`$ the polar pieces are independent pairs and the crossing rank is zero. At $`z=1`$ the polar pieces are unchanged, with the new affine conditions $`u=Mx`$. Only the zero rows of $M$ give local normals, by the independent $u$ coordinates. With ones immediately above the diagonal and all other entries zero, the price is $`s-1`$. Nevertheless for every such matrix we can take the planes in decreasing index order, inserting $`y_i`$ just before plane $i$. The direction $`x_i`$ remains new, so the [unary insertion rule](how-many-affine-tests-remain-after-inserting-unary-guards.md#the-optimum-at-a-fixed-order) costs zero. The [shuffle procedure](../experiments/interleaving_polar_components_with_crossing_affine_equations.py) also finds a zero-price order given just the individual planes.

## Every balanced cut can have many actual states

Split the pairs between $S$ and its complement $T$. The rank of the affine links across just this cut is exactly

```math
 w(S)=\mathop{\mathrm{rank}}\nolimits M[S,T]
     +\mathop{\mathrm{rank}}\nolimits M[T,S].
```

Indeed an affine combination supported on $S$ has coefficients outside $S$ zero by looking at $u$, and its remaining coefficients must annihilate $`M[S,T]`$ on the left. The same argument applies to $T$. This is the [bi-cut-rank](guarded-permissions-in-both-directions-of-a-tree-cut.md#the-state-at-a-cut) of the displayed matrix. The earlier tree join gives an upper bound on states under a small width assumption.

Take $`s=2h`$ and put an arbitrary $`h\times h`$ binary matrix $B$ in the upper right block of $M$, with all other entries zero. Set the first $h$ coordinates of $x$ to zero and vary the last $h$ arbitrarily. With $`u=Mx`$ these are all genuine solutions, since the last $h$ coordinates of $u$ vanish. On them the partial syndrome $`u_S+Mx_S`$, using zero padding, runs over a space of dimension $`w(S)`$. Its two restrictions are $`M[S,T]x_T`$ and $`M[T,S]x_S`$, independently variable and using only the last $h$ inputs.

Pick one solution per syndrome. Splicing the $S$ side of one with the $T$ side of any different one violates the equations. Thus any cover of the full solution set by Cartesian products of admissible half-words requires at least $`2^{w(S)}`$ products. This is a direct fooling-set argument on feasible words. It allows arbitrary coding of the two halves separately. It applies to states whose joins must preserve every solution on the displayed whole planes.

For uniform independent entries of $B$, with probability tending to one all cuts with both sides of size at least $`2h/3`$ have $`w(S)\ge h/6`$. This is a bipartite version of the random cut argument in [Lee, Lee and Oum, Theorem 1.1(i), version 1](https://arxiv.org/pdf/1001.0461v1#page=2), [journal article](https://doi.org/10.1002/jgt.20620). Their dense independent-edge graph theorem does not directly cover a prescribed bipartition. Here is a direct proof.

If $S$ contains $p$ first-half and $q$ second-half indices, the sum of the smaller dimensions of the two random rectangles is

```math
 \min(p,h-q)+\min(q,h-p)=\min(p+q,2h-p-q)\ge 2h/3 .
```

One rectangle thus has dimensions $`a,b\ge h/3`$. For $`r=\lfloor h/6\rfloor`$, rank at most $r$ has probability at most $`2^{a-(a-r)(b-r)}`$. Choose $r$ rows containing a spanning set in at most $`2^a`$ ways and require every remaining row to lie in their span. A union bound over $`2^{2h}`$ cuts suffices. A subcubic decomposition tree on the pairs has such a balanced cut. Walk toward any side containing more than two thirds of the leaves until none exists, then take the largest incident side. The same argument works for leaves grouping at most a fixed number of pairs, with their sizes as weights and $h$ sufficiently large.

This gives an exponential obstruction for such complete joins. It gives no lower bound for producing a single assignment, for which the zero word already works here. Changing the retained variables, for instance substituting the affine equations first, also lies outside this obstruction.

## Tests and uptake

The [pin checker](../experiments/pricing_new_affine_links_after_a_guard_is_pinned.py) at `63745d197` found 224 dependencies among the nonzero projected polars in 3,360 trials. Of these 172 exposed nonconstant local affine rows. The crossing rank increased in 15 trials and decreased in eight. With the immediate-superdiagonal matrix and mixed input and output coordinates at seed 37, the observed ranks were 1, 2, 3 and 7 for two, three, four and eight pairs at the active pin. All were zero at the opposite pin. The earlier shuffle procedure found a zero-price order in all eight cases.

At `a58901915` the [excess check](../experiments/checking_the_extra_crossing_from_a_lost_pivot.py) verified the two sharp families through eight equal slopes and all 20,208 restrictions of the unsigned presentations through five coordinates having a nonlinear guard on every head except the last. It also checked 500 randomized signed presentations with optional old affine tests. The [state check](../experiments/testing_feasible_states_between_collapsed_guard_pairs.py) compared every cut on all two-by-two matrices, then all 4,096 cuts for the six-by-six matrix with binary row masks 51, 46, 29, 39, 61 and 54. Its balanced ranks ranged from two to six. All 3,124,546 recombinations gave the predicted acceptance. The parity and fixed-host regressions passed with odd center counts 0, 2, 2, 2 and all 2,048 assignments.

The receiver accepted the crossing increase for the grouping test. Bounding how many old groups interact does not bound the number of fine pieces one damaged group can contain. Any promise of few **external** links must refer to the grouping of the old supports or another suitable coarsening. The method here prices given rows. Public recovery of that grouping remains separate.

Reproduce from an archive at `a58901915`. Lean 4.19 at trust zero reports `propext` and `Quot.sound` for both new lemmas.

```sh
python3 -B experiments/pricing_new_affine_links_after_a_guard_is_pinned.py
python3 -B experiments/checking_the_extra_crossing_from_a_lost_pivot.py
python3 -B experiments/testing_feasible_states_between_collapsed_guard_pairs.py
cd lean
export LEAN_PATH=$(mktemp -d)
lean --trust=0 -DwarningAsError=true -o "$LEAN_PATH/ResolvingMixedFlagLabels.olean" ResolvingMixedFlagLabels.lean
lean --trust=0 -DwarningAsError=true PolarsAfterOnePrivatePin.lean
```
