# Sampling a character threshold across a branching cut

A binary tree can replace the ordered cut in the [fixed-weight character sampler](sampling-a-fixed-threshold-of-dependent-public-characters.md). The sampler takes the character columns, their signed binary weights and offset, the tie convention, and **one explicit tree on the slots**. At a tree cut count the dimension of the intersection of the two column spans. Let $d$ be the largest such dimension. A classical draw within TV $`\epsilon`$ takes time polynomial in the input length, $`2^d`$ and $`1/\epsilon`$. Exact sampling by this method pays for the numerical weight range instead of the precision parameter.

There are families with tree cuts of dimension at most $h$ on which every linear order has a cut of dimension at least $`h^2`$, with $h$ logarithmic in the number of columns. The characters can all have support of size at most two. This separates the two **explicit syndrome algorithms**. It is no lower bound for all samplers.

## Which cuts have to be supplied?

Use the conventions of the [ordered calculation](sampling-a-fixed-threshold-of-dependent-public-characters.md#restrict-the-vector-before-measuring). The matrix $A$ has $M$ columns of rank $r$. The attainable strings of slot bits form $`C=\mathrm{im}(A^\top)=\ker H`$ where the rows of $H$ are a basis of $`\ker A`$. The desired sign on the slots is $g$. The Walsh measurement of $`2^{-r/2}\mathbf1_C g`$ followed by the map $`z\mapsto Az`$ gives the original label distribution exactly, including all interference between slots. No hard conditioning step has to be implemented by rejection.

For a leaf subset $S$, the partial syndrome of a string on $S$ is the XOR of the corresponding check columns selected by its ones. The extendible syndromes are exactly the span intersection across the cut for $H$. This has the same dimension as the corresponding intersection for $A$. In fact the rank of $H$ restricted to $S$ is the dimension of the projected dependency space, hence

```math
 \mathrm{rank}(H_S)
    =M-r-\left(|\bar S|-\mathrm{rank}(A_{\bar S})\right).
```

Add the two restrictions and subtract $M-r$ to get the claimed identity. Thus there are at most $`2^d`$ syndromes on each supplied cut. Binary elimination suffices to obtain the checks and all viability tests. Root an unrooted subcubic decomposition by subdividing one edge and suppress irrelevant degree-two vertices. The program uses a full binary parenthesization whose leaves are the slot indices, checked to occur once each.

As in the [earlier subspace acquisition](reading-private-fibers-across-low-rank-cuts.md), the [Jeong–Kim–Oum branch-decomposition algorithm](https://doi.org/10.1137/19M1285895) gives polynomial acquisition at **fixed** width, here on the binary column lines. Parallel slots remain indexed and zero columns can be attached separately. We do not infer a polynomial search for an arbitrary logarithmic-width promise. The family below gives its own explicit tree.

## Conditional sums at a genuine join

A node records a pair consisting of its viable syndrome and a partial signed sum. A leaf contributes the signed weight of its bit and the corresponding syndrome. At an internal node take all pairs of child records. XOR the syndromes, add the sums, and keep exactly the results whose syndrome belongs to the span outside the node. Multiply the two child counts and collect equal states. Keep the map from the pair of child indices to the resulting state, with an invalid pair giving zero continuation. Apply the offset and tie rule at the root. The exact procedure needs at most $`2^d(2W+1)`$ states per node for integer weights of total absolute value $W$.

For approximation take $`\delta=\epsilon^2/(4(2M-1))`$, with $`M\ge1`$ and $`0\lt\epsilon\le1`$. Use the [ordered cumulative rounding](sampling-a-fixed-threshold-of-dependent-public-characters.md#rounding-in-each-syndrome) on the provisional sum counts **separately inside every parent syndrome**. Isolate masses above $`\delta`$, greedily group the remaining consecutive values to mass at most $`\delta`$ per bin, and round to the least value in each bin. The number of states per node is $`O(2^d/\delta)`$. Counts include all histories, even after two sums have been identified.

Under a uniform global codeword, condition on the parent syndrome. Every inside string at that syndrome has exactly the same number of outside completions. Conditional on a compatible pair of child syndromes, the two restrictions are independent and uniform on their separate fibers. The pair itself is drawn with weights proportional to the two fiber sizes multiplied, **subject to XOR equalling the parent syndrome**. Rounding never changes these sizes. In particular using independent unconditional child draws can give the wrong answer, even at the root.

Write $`D_S`$ for the largest cumulative distribution error of the rounded sum, over thresholds and viable syndromes. The rounded value is pointwise at most the exact value. At a fixed compatible child pair, replace the first exact child sum by its rounded value in the convolution, holding the second value fixed and averaging. This costs at most $`D_L`$ by conditional independence. Replace the second under the same product law at cost at most $`D_R`$. The same upper bound holds in the common mixture over compatible syndrome pairs. Parent rounding moves at most one nonsingleton bin across a given threshold. Thus

```math
             D_S\le D_L+D_R+\delta,\qquad D_{\rm leaf}\le\delta .
```

At the root, under either tie convention, at most $`(2M-1)\delta`$ of the signs change. The two unit vectors differ in norm by at most twice the square root of that fraction. Consequently the final measured law, including projection and verification, changes in TV by at most $`\epsilon`$. The summation of the errors is over nodes, without a factor for the number of global syndrome configurations.

This uses the [earlier cactus comparison](sampling-minimum-join-fourier-words.md#additive-ties-of-arbitrary-binary-size). The [ordered monotone approximation theorem](https://arxiv.org/pdf/1008.3187#page=9) applies to a small-space input in an order, which can have a much larger state requirement here. [Markov and Shi](https://arxiv.org/pdf/quant-ph/0511069#page=3) give contraction for circuits of small treewidth. The required object here was a small signed representation on the supplied character tree, with controlled error at the join.

## Drawing both children with one integer

For a subtree of $n$ slots let $`N_i`$ be the count of strings arriving at state $i$. At a slot frequency $z$ let $`v_i(z)`$ be the signed count of those strings with signs given by the Walsh character. These are unnormalized sums. Because a string has only one state,

```math
         \sum_z v_i(z)v_j(z)=2^n N_i\mathbf1_{i=j}.
```

Pass down an integer positive semidefinite matrix $E$ on the states. It gives frequency $z$ the interval length $`v(z)^\top E v(z)`$. The total length is $`2^n\sum_i N_i E_{ii}`$. At the root use the outer product of the sign vector on states. Start with $M+r$ independent fair bits interpreted as one rank below $`2^{M+r}`$. At a leaf directly test the two interval lengths. Each call returns the selected frequency, its signed count vector and the residual rank within its interval.

For a join let $`\phi(i,j)`$ be the parent state of left and right child states $i,j$, and take all matrix entries involving an invalid state to be zero. Write $`n_R`$ for the right subtree size. For given child frequencies, the parent vector sums products of child vector entries over the preimages of each parent state. Summing out the right frequency by orthogonality gives the left matrix

```math
 E^L_{ii'}=2^{n_R}\sum_j N^R_j E_{\phi(i,j),\phi(i',j)} .
```

Send the full rank to the left call. If its returned signed vector is $a$, send the **remaining** rank to the right call with

```math
 E^R_{jj'}=\sum_{i,i'}a_i a_{i'} E_{\phi(i,j),\phi(i',j')}.
```

Each matrix is a sum of positive semidefinite pullbacks, and the total right length equals the selected left length. Joining the two returned frequencies and vectors produces the required result. Finally XOR the selected character columns to report the raw label. No root-to-leaf sequence of small conditional probabilities needs to be divided out.

With maximum state count $B$, each join takes at most $`O(B^4)`$ integer operations for a draw and $`O(B^2)`$ pairs plus sorting for construction. Each node is visited once per draw. The matrices also have polynomial bit length. In the left update each entry grows by a factor at most $`4^{n_R}`$, and in the right by at most $`4^{n_L}`$, since the absolute entries of a signed count vector sum to at most the number of subtree strings. Along a descent the discarded sibling subtrees are disjoint. Thus even these loose bounds need only $`O(M)`$ bits. The coefficient sums, bin arithmetic and the span computations use polynomial bit lengths separately.

## A tree that beats every ordering

For integer $`h\ge1`$, take the rooted complete ternary tree of height $h$, with $`v=(3^{h+1}-1)/2`$ vertices. Give each vertex its own $h$ binary dimensions. Use these character columns.

* Within a vertex use the $h$ unit vectors and the sum of every pair of different units there.
* For an edge use $h$ columns, each the sum of the corresponding unit at its two ends.

All columns have weight one or two. The length is $`M=vh(h+1)/2+(v-1)h`$. For each vertex make a binary subtree on its local columns. Attach each child branch by first joining the edge block to that child's completed subtree, then joining the branch to the accumulated vertex tree. Cuts inside a local or edge block have rank at most $h$ on that side. All other cuts share only one vertex's coordinate space between the two spans. This proves $`d\le h`$. No layout computation is hidden here.

Now take **any** slot order. Date each vertex at the first private slot after which its private prefix spans all $h$ coordinates. Before that date the private suffix spans them. To see this, let the two private spans be $P,Q$. If a unit is outside $P$ and another is outside $Q$, each belongs to the opposite space. Their sum cannot belong to either space, contradicting the private pair column. This also handles a vertex that has had no private slot yet.

There is a date at which at least $h$ vertex-disjoint edges cross from dated to undated vertices. At height zero take the one vertex's date and no edges. In each of the three child subtrees obtain such a date and matching by induction. At the middle date retain the middle subtree's matching. The unique path joining the earlier and later date vertices avoids the middle subtree and must contain a crossing edge. Add one such edge.

For each crossing edge and each coordinate, the corresponding link column either occurs in the prefix or the suffix. If it is in the prefix, subtract the dated endpoint's unit to put the other endpoint's unit in both spans. If it is in the suffix, use the undated endpoint's unit there to put the dated unit in both. This yields $`h^2`$ **different units** in the intersection, proving the lower bound. The [Lean checks](../lean/CharacterCutWitnesses.lean) prove the private-span and single-link statements for additive subgroups. The induction on the tree and the independence of the resulting units are the remaining elementary arguments.

In particular $`h=\Theta(\log M)`$. The tree sampler is polynomial for inverse-polynomial TV. The ordered syndrome sampler has a layer with at least $`2^{h^2}`$ syndromes in every order, before weight resolution. Even arbitrary exact deterministic recognition of the slot code in that order must distinguish these syndromes, since each admits a completion and their sets of completions are disjoint. This concerns the explicit code representation. It does not preclude evaluating a particular threshold by rewriting its character expression.

### Code complexity comparison

[Kashyap, Corollary 6.4](https://arxiv.org/pdf/0711.1383#page=21) already separates trellises and trees by a logarithmic factor at bounded treewidth. Our growing-width example also exhibits a superlogarithmic **additive** gap in constraint dimensions. This is relevant to the additive question in the earlier version, already reconsidered in the [later discussion on page 18](https://arxiv.org/pdf/0805.2199#page=18). We make no priority claim.

Indeed, using the standard linear realization convention of one state per tree edge, carry the syndrome in its intersection subspace. A binary join has a linear constraint of dimension at most $2h$ since the child values determine the parent. Leaf and root dimensions are bounded by the same number. In a conventional path trellis a state reached at a cut can support only one partial syndrome, even for nondeterministic realizations trimmed to extendible paths. Otherwise pasting a feasible left and right part at that same state would accept a noncodeword. Therefore at least $`2^{h^2}`$ reachable states occur at some cut and the local linear constraint projecting to them has dimension at least $`h^2`$. If a path node carries several symbols, split it into successive symbol nodes carrying the original constraint tuple unchanged between them. This costs at most its original constraint dimension per new node. The lower bound thus applies also to grouped path constraints. The extra sum and bin registers used in the actual sign sampler are outside this linear-code comparison.

## Reproduction

Run `python3 -B experiments/sampling_a_character_threshold_across_a_branching_cut.py --physical`. The [signed implementation](../experiments/sampling_a_character_threshold_across_a_branching_cut.py) uses the ordered reader's elimination and bin primitives. The recursive environment sampler, witness selection and interval checks operate on the given parenthesization.

* On the two pairs of columns $`(1,2)`$ and $`(64,67)`$ give both sides weights $`(w,3w)`$ with $`w=2^{1000}-19`$. Correct joining requires equal slot parity. Of eight feasible words, four tie and two are strictly positive. Independent sides instead give four ties and six positive sums among sixteen words. The constrained Walsh law gives mass $1/4$ each at 0, 2, 65 and 67 for either tie convention. The [parent decoder](sampling-a-fixed-threshold-of-dependent-public-characters.md#checks-on-fixed-coefficients) gives verified masses $1/2$, $1/2$ and zero on the three 577,080-clause sources. All 64 completions per sign were checked. Both interval endpoints matched direct Walsh sums in 768 tests over the 24 balanced arrangements and both signs, plus 2,974 endpoint comparisons on 70 further inputs.
* On the parent's 1,000-bit weights at seed 374 and requested TV $3/4$, split the first eleven from the last two slots and balance recursively. There were 1,638 merges in the left child, 2,253 in total and 410 states at the largest node. Ten of 4,096 signs changed, TV was $7429/262144$, and the measured masses were $16225/1048576$, $9375/524288$ and zero. Twelve ranks agreed with the independently expanded cumulative intervals. At one third of the rank range, rounded down, the returned slot mask was 4096 in the interval beginning at 11,182,336 of length 67,600.
* At heights 1, 2 and 3 the one- and two-site families had 7, 63 and 357 slots, tree widths 1, 2 and 3 and printed path widths 2, 6 and 12. At height 3 the eleven shuffled path widths ranged from 105 to 112. A denser control includes all nonzero local and diagonal vectors, giving 553 columns there and widths 119 to 120 on the shuffles. For both families at each tested height all twelve orders supplied the predicted independent intersection vectors. At height 2 with alternating small weights, the sparse tree had rank 26, maximum 212 states and returned label 12 at the one-third rank. The dense one had rank 26, maximum 237 states and returned 66,587,651. Height 3 checked cut ranks only.

The clean archive also checked the two Lean 4.19 declarations at trust zero. `one_side` reports propext, Classical.choice and Quot.sound. `link` reports propext only.
