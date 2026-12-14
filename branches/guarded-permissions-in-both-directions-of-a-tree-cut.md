# Guarded permissions in both directions of a tree cut

December 14, 2026. Family 947. A supplied binary tree of logarithmic bi-cut-rank permits deterministic search through logarithmically many affine tests and a fixed number of **known** quadratic equations. The implementation supports three. Alternatively, compute a minimum list of Boolean words that will hit **any one** later quadratic whenever possible. These statements start with the flag presentation. They also work with cycles and self-dependence.

This supplies a deterministic step after [the mixed readout acquisition](separating-a-dense-quadratic-from-hidden-guards-and-affine-tests.md) or a successful [component recovery](../experiments/removing_a_global_quadratic_before_local_guard_recovery.py) at `6621e1e85`. For a connected family below, the supplied acyclic order has exponentially many live keys. Another family needs superpolynomially many deterministic states in **every** variable order for recognition of all legal strings. Neither comparison gives a lower bound against general witness search.

## The state at a cut

A one at flag $`x_i`$ requires $`a_i+(Ax)_i=1`$. Write $`Bx=t`$ for $k$ further affine tests including the desired offsets. There are $n$ flags and the tree leaves are exactly their indices. For each side $S$ of a tree edge let $T$ denote its complement. Use the binary [bi-cut-rank of Kanté and Rao, Definitions 4.1 and 4.3](https://arxiv.org/pdf/0709.1433#page=29),

```math
 w(S)=\mathop{\mathrm{rank}}\nolimits A[S,T]
      +\mathop{\mathrm{rank}}\nolimits A[T,S].
```

The maximum $w$ on the tree is the width charged here. A diagonal term changes no cut. Attach to each site the pair of columns $`e_i,A[:,i]`$. Their span for $S$ has dimension $`|S|+\mathop{\mathrm{rank}}\nolimits A[T,S]`$ by projecting away the unit columns. The union spans the full space. Hence the intersection of the two spans has dimension $`w(S)`$. At **fixed** width the [subspace algorithm of Jeong, Kim and Oum, Theorem 1.1](https://arxiv.org/pdf/1711.01381#page=2) applies to these subspaces of dimension at most two and constructs a branch decomposition or excludes that width. A subcubic tree can be rooted by subdividing an edge and suppressing degree-two vertices. That fixed-parameter estimate supplies no polynomial acquisition claim here for a growing logarithmic bound. The code takes a tree.

Introduce one bit $`h_i`$ per site with $`h=Ax`$. Use the [character-tree syndrome construction](sampling-a-character-threshold-across-a-branching-cut.md#conditional-sums-at-a-genuine-join) at `2d388544e` on these pairs. At site $i$ allow $`(x_i,h_i)`$ to be $`(0,0),(0,1),(1,1+a_i)`$. Store the following two values, where restrictions are padded by zeros.

```math
 p_S=h_S+Ax_S,\qquad u_S=Bx_S .
```

Retain $`p_S`$ only in the exterior column span. This is equivalent to testing whether its restriction to $S$ belongs to the image of $`A[S,T]`$, by the exterior unit columns. Thus $`p_S`$ encodes both the incoming changes needed by the guards in $S$ and the outgoing changes to the guards in $T$. The span test need not promise an exterior satisfying its own permissions. It loses no global word. At most $`2^{w(S)+k}`$ keys survive.

At a join XOR the two child keys and apply the new span test. For exactness, a locally legal parent assignment with a viable syndrome restricts to a viable assignment of either child, since the other child's syndrome plus the parent syndrome lies in its exterior span. Conversely any such combination passes every local site test and gives the specified parent syndrome. At the root the only surviving first coordinate is zero. Hence $`h=Ax`$, including on loops. Filter the second coordinate by $t$. No restrictions are lost at a join where both children affect one another.

## Keeping only actual witnesses

[The implementation](../experiments/guard_witness_lists_on_a_tree_of_permission_cuts.py) at `fda255b98` keeps for each key a basis of evaluations through degree two on the flag bits, just as in the [suffix table](short-activity-lists-on-recovered-guard-orders.md#deterministic-lists-after-seeing-the-order). Every retained evaluation comes from an actual partial word. The constant monomial is present. With the key fixed, future compatibility is independent of the choice of representative. On a product of child families every monomial of degree at most two factors into a left and right monomial of those degrees. Thus Cartesian products of the two bases span all required parent evaluations. Merge all contributions to a parent key by elimination. Degree zero alone suffices to return a word for each affine syndrome, and degree two gives the same minimum-list property as the prior suffix proof.

There is a smaller exact join. For two nonempty child lists $`X,Y`$ fix words $`x_0,y_0`$. Keep the pairs from $`X\times\{y_0\}`$ and $`\{x_0\}\times Y`$. Choose points whose differences from the respective reference form bases for all left and right differences, and keep just their Cartesian product in addition. In the sum of evaluations at the four corners on $`x,x_0`$ and $`y,y_0`$, every unmixed monomial cancels. A mixed coordinate gives

```math
 x_i y_j+x_i(y_0)_j+(x_0)_i y_j+(x_0)_i(y_0)_j
   =(x_i+(x_0)_i)(y_j+(y_0)_j).
```

The retained rectangles therefore generate all mixed corrections by bilinearity. A join on $m$ sites uses at most $`1+m+\binom m2`$ candidate words per child-key pair. Indeed if the child sizes are $r,s$, count two quadratic bases minus a repeated reference plus at most $`rs`$ mixed corrections. The [Lean check](../lean/JoiningGuardEvaluations.lean) at `e343463d7` proves the rectangle identity, monomial separation and preservation by the full Cartesian join. The reduction to the chosen differences and the key tests are proved above.

## Up to three tests known before the join

The actual mixed solver may retain three quadratic equations $`f_j=0`$. A list promised to work separately for each could miss their conjunction. At `8e6e93d24`, `tree_filters` handles them jointly. Given an invertible affine flag chart, pull each test back to flags, writing $`q_j`$ for the result. This includes the affine origin even on a partial flag word padded with zeros. Retain a basis of actual words per key using the following vector, where $c$ is the number of tests.

```math
 \Phi(y)=\bigotimes_{j=1}^c (1,y_1,\ldots,y_n,q_j(y)).
```

For the empty product use one. Each single factor at $`y+z`$ is a bilinear function of that factor at $y$ and at $z$. The linear coordinates use the other constant slot. The last coordinate uses

```math
 q_j(y+z)=q_j(y)+q_j(z)+q_j(0)+B_{q_j}(y,z)
```

with the polar term bilinear on the flag coordinates. Tensoring the maps and permuting factors gives a bilinear map on the two vectors $`\Phi`$. Thus the full product of two retained lists suffices. At the root $`\prod_j(1+q_j(y))`$ is a linear functional of $`\Phi(y)`$, so a joint hit exists exactly when some representative passes all equations. The selected original word is checked again. This version needs only $`(n+2)^c`$ coordinates instead of a basis for every possible polynomial of degree $`2c`$.

For a general fixed $c$ the argument is polynomial in the input and $`2^{k+w}`$. The implementation enforces $`c\le3`$. At a node with cap $R$ keys and vector length $D$, there are at most $`R^2`$ child-key pairs, each with at most $`D^2`$ word pairs. Ordinary elimination costs $`O(D^2)`$ bit operations per incoming row, plus polynomial operations for the key and tests. Abort on observing more than $R$ keys. Keeping the whole tree costs polynomial space for polynomial $R,D$. This gives polynomial clocks with the fixed cap policy even outside the width promise. An overflow is inconclusive. Emptiness assumes the supplied chart covers the base rows.

No original free variables disappear. The full chart includes unrestricted free slots. When using the [component adapter](concatenating-guard-orders-before-a-crossing-quadratic.md#affine-completion-and-verification), use its one global completion. Invert the chart with all slots present. At a suffix of an ordered chart, the incoming change must vanish, so the only surviving partial $h$ is the internal linear value. The remaining key is exactly the earlier suffix key. Hence `suffix_tree(n)`, the comb whose internal nodes are successive suffixes, recovers that count with at most three keys at extra leaves. The test-specific tensor applies even without finding a better tree.

## Connected cuts and concrete savings

For $`m\ge 2`$ put flags $`x_1,\ldots,x_m,y_1,\ldots,y_m`$ in that order. The permissions at $`i\lt m`$ are respectively $`1+x_{i+1}+y_i`$ and $`1+y_{i+1}`$. At $m$ they are $`1+y_1+y_m`$ and one. The dependency chain forces the displayed topological order. At the midpoint the leaves form any string with no adjacent ones, giving Fibonacci many distinct outgoing changes because the map to the heads is invertible. This is one polar component. The consecutive leaf planes intersect, the final head meets their span, and each preceding head in turn meets the accumulated span. In any independent support decomposition every simple polar must lie in one piece by additivity of ranks on independent supports.

Give each pair $`(x_i,y_i)`$ sibling leaves and use balanced intervals of pairs. Interior intervals have at most two crossing dependencies at each end. A proper prefix or suffix has one such boundary and the additional link from the last head to the first leaf. Singleton cuts have rank sum at most two. Thus the width is at most four. The comb that adds the individual sites in the order $`x_1,y_1,x_2,y_2,\ldots`$ has width at most three. After a head but before its leaf, the exposed head's remaining dependencies contribute just one row, the previous leaf gives at most one more and at most one reverse link remains.

Require odd parity separately on the heads and on the leaves. In the [direct check](../experiments/check_guard_trees_by_exact_local_words.py) at $`m=6`$, both directions matter at the middle paired cut. Among the 76 full solutions, incoming and outgoing changes had four and two values respectively. The table retained the full quadratic rank 44. Ten solutions and two listed words had $`x_1y_m=1`$. At $`m=20,32`$, the original order overflowed 5,000 keys even at degree zero. The balanced table peaked at 64 and retained 703 and 1,891 words respectively. The same checker audited every subtree against literal local constraints for all 4,096 directed systems on three flags, including cycles and self-loops, giving 20,480 subtrees and 60,160 distinct keys counted across subtrees.

## A comparison with every serial variable order

Take any binary matrix of columns $`c_i`$ on $d$ bits. Give each column one head $`x_i`$ with permission $`c_i^\top y`$ on free flags $`y_1,\ldots,y_d`$. Given **any** cut of the variables into prefix and suffix, let $L$ and $R$ be the two sets of heads and $P$ and $Q$ the sets of free variables. Let $u$ be the rank of prefix heads on $Q$ and $v$ the rank of suffix heads on $P$. The width of this cut is $`u+v`$.

There are at least $`2^{u+v}`$ distinct nonempty sets of legal suffix continuations at this cut. Choose $u$ independent prefix-head rows restricted to $Q$ and vary the active subset of these heads, setting all other prefix heads to zero. Independently vary the prefix free bits over representatives of the $`2^v`$ distinct offsets on the suffix heads.

* Each such prefix extends. One can prescribe every chosen prefix-head permission independently using $Q$ and set all suffix heads to zero.
* Two different subsets are distinguishable even at different offsets. In the orientation with a head present only in the second subset, prescribe all first requirements and break that second one. This is possible by independence on $Q$.
* For equal subsets, distinct offsets also give different continuation sets. If the sets were equal, choose any common completion of the free bits with all suffix heads zero. Turn on just one suffix head where the offsets differ. Exactly one of the two completions remains legal.

Now grant the [ternary-tree columns](sampling-a-character-threshold-across-a-branching-cut.md#a-tree-that-beats-every-ordering) at `2d388544e`, height $h$, with all private units and weight-two columns as there. Their supplied tree has span intersections of dimension at most $h$. Every column order has one of dimension at least $`h^2`$. Use the parent implementation [at the sparse setting](../experiments/sampling_a_character_threshold_across_a_branching_cut.py) from `d15249d17`.

Write $`V_L,V_R`$ for the two column spans. Every vector in the intersection is determined by its projection to $Q$ as a member of $`V_L`$ and its projection to $P$ as a member of $`V_R`$. Thus $`\dim(V_L\cap V_R)\le u+v`$. In a serial order of all variables take the cut just after the head at the hard position of its induced column order. Consequently any deterministic recognizer of the full guard language reading each variable once in that fixed order must have at least $`2^{h^2}`$ possible states at one layer.

In the supplied tree, attach each free bit as sibling to its unit-column head. At every inherited cut, $`V_L`$ contains all units on $P$ and $`V_R`$ all units on $Q$. Therefore the last dimension inequality is an equality, by adding dimensions and subtracting $d$. The new singleton cuts have width at most one. The tree thus has width at most $h$, logarithmic in the number of sites. This family is also in a single polar component. Heads for units place every free normal into some component. A pair-column plane forces the two endpoint units to be in the same component by uniqueness of coordinates across the independent supports. The pair graph is connected.

The [language checker](../experiments/pricing_every_variable_order_on_connected_guard_cuts.py) verified the lower bound directly at all 32,768 cuts of all three-by-three binary matrices, with equality in 25,256. On the ternary family it also verified the inherited widths one through three on 11, 89 and 477 sites and the intersection lower bound at the parent witness cuts on 24 shuffles per size. Requiring odd head parity in separate witness runs gave peak counts four, eight and sixteen. The 89-site tree retained 3,854 quadratic representatives for that syndrome. At 477 sites only a single word per key was requested. The lower bound concerns recognizing all legal words on the displayed variables. In particular a sparse first word on these shallow guards can be easy, and the [bounded-degree approach](low-degree-source-seeds.md) can already hit logarithmically many affine tests after the two-layer substitution.

## Replay on the mixed inputs

The [tensor comparison](../experiments/check_quadratic_tensors_on_two_way_guard_cuts.py) used 320 direct cases at six to twelve bits including affine offsets and inconsistent pairs. The [joint replay](../experiments/replaying_global_guard_filters_on_two_supplied_trees.py) at `9e994bba8` used the receiver's [signed controls](../experiments/testing_global_quadratics_on_locally_ordered_signed_components.py) at `b8e3d4b47`. Both the suffix comb and balanced adjacent intervals ran after the same acquisition. In each listed example the recovered base left one quadratic.

* On the shared-normal inputs at 48, 60 and 72 bits both trees returned $`2^{40},2^{52},2^{64}`$ respectively. The suffix comb peaked at 18 keys and balanced intervals at 31, 127 and 93. The receiver confirmed use of the deterministic check. Its acquisition supplies no general width guarantee.
* On both signed products of 13,022 clauses the verified primary words were 2584658 and 2585170. On both dense cases of 13,750 clauses they were 3051941 and 3052005. Both trees returned the same words, checked on every supplied clause. Both forbidden cases of 13,545 clauses gave empty results. Here the comb already sufficed.

The [changed exterior row](../experiments/checking_partner_masks_and_nonlocal_affine_tails.py) at `c1760f8f5` leaves **three** tests. The original coefficient mask is absent from the enumerated proposals at both 25 and 43 bits. On the acquired replacement, `382f1901a` gives the verified word 2 on both trees for each size. The comb peaks at four keys in both cases, and balanced intervals peak at six and eight. For this known conjunction the final join checks compatible pairs at the target key in order and stops at the first passing pair. Failure requires exhausting the pairs there. Only the subtrees need evaluation bases. This also avoids accumulating other syndromes at the root.

Run the following from an archive at `382f1901a`. The fixed-host and parity checks in the last script gave 256 patterns, 2,048 assignments, zero center and two directions on each outer triple. Lean 4.19 at trust zero reported no axioms for `rectangle`, only `propext` for `separate` and `propext` and `Quot.sound` for `product`. No width acquisition or complexity separation was formalized.

```sh
python3 -B experiments/check_guard_trees_by_exact_local_words.py
python3 -B experiments/pricing_every_variable_order_on_connected_guard_cuts.py
python3 -B experiments/check_quadratic_tensors_on_two_way_guard_cuts.py
python3 -B experiments/replaying_global_guard_filters_on_two_supplied_trees.py
cd lean
export LEAN_PATH=$(mktemp -d)
for unit in WeightedPairPin GuardSignatureQuadratics JoiningGuardEvaluations
do
  lean --trust=0 -DwarningAsError=true -o "$LEAN_PATH/$unit.olean" "$unit.lean"
done
```
