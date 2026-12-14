# Disjoint quadratic readouts on ordered binary flags

The variables are binary and ordered. A flag may stay zero. A one requires its supplied affine guard on strictly later flags to equal one. Require all $k$ supplied quadratic tests to equal one, allowing degree below two. A matching test is the XOR of distinct pair products on disjoint flags.

There are two different costs.

* Logarithmically many affine readouts and one arbitrary dense quadratic still permit randomized polynomial-time search. More generally each quadratic with polar rank $`2r`$ costs a factor $`2r+2`$ in the response dimension. This gives a witness algorithm for several tests, including overlapping ones.
* With $k$ as the sole parameter the decision problem is $`\mathrm{W}[1]`$-complete already on disjoint positive implication chains with all flags paired exactly once across the matching tests. Membership extends to any number of uses of each flag in later processing, provided each individual guard reads at most one flag. A separate hardness construction has logarithmic depth, at most two inputs and two uses per flag, and tests only terminal flags.

In particular the [affine search](one-affine-guard-per-bit-with-logarithmically-many-readouts.md) with cost exponential only in the number of readouts would, if extended to these matchings, yield a randomized fixed-parameter algorithm for Clique with one-sided error. The classification is unconditional. Excluding such randomized algorithms would require an extra premise.

## One threshold per color

Use [Multicolored Clique](https://doi.org/10.1016/j.tcs.2008.09.065), with $`c\ge2`$ nonempty colors and allowed pair tables. We use the standard [completeness of parameterized Clique](https://citeseerx.ist.psu.edu/document?doi=b2122ecf919edbb8feb7548dd8bc882d0c88c988&repid=rep1&type=pdf#page=14), Lemma 2.10. The colored version follows by taking one copy of the graph per color with compatibility only for adjacent distinct vertices. In the reverse direction remove all within-color edges and ask for a clique of the number of colors. The choice of one label in each color is the witness throughout this construction.

Make a disjoint chain for each color. Describe its positions from the free root toward its descendants. Each bit beyond the root requires the immediately preceding one. Reverse this list when printing the guard order. A word on the chain is a prefix of ones.

For an allowed table $A$ between colors, with labels numbered from one, extend row and column zero by zeros. Compute its binary mixed difference

```math
 D_{ij}=A_{ij}+A_{i-1,j}+A_{i,j-1}+A_{i-1,j-1}.
```

Reserve one fresh occurrence in the first chain at label $i$ and one in the second at label $j$ wherever $`D_{ij}=1`$. The matching test for the pair is the sum of these private products. If the table is identically zero, use two fresh occurrences of the same pair of labels to obtain a nonempty test with zero value on every legitimate selection.

Within a chain place all occurrences for each label together in increasing label order. Immediately after the occurrences of **each** label put four new consecutive positions $`a,b,d,e`$. In one matching test per color sum the two products $`x_a x_d+x_b x_e`$ from every such quadruple. Since the chain is monotone this contribution equals $`x_d+x_e`$. It is one exactly when the prefix ends at $d$. The color test therefore enforces exactly one of the designated stops, including at labels with no occurrences.

At the stop for label $u$ all occurrences up through label $u$ equal one and all later occurrences are zero. The value of a pair test at labels $`u,v`$ telescopes to $`A_{uv}`$. Every clique gives exactly one complete word and every word gives exactly one clique. All flags occur in exactly one product. The numbers of tests and flags, writing $`s_{ij}`$ for the charged pair counts including the empty-table convention, are

```math
 k=c+\binom c2,\qquad m=4\sum_i n_i+2\sum_{i\lt j}s_{ij}.
```

Here $`n_i`$ is the size of color $i$. This is polynomial in the explicit colored input. The cross-table terms use different **occurrences** of a threshold value. It is the separate color readout that makes those occurrences equal. Without the marked stops a chain could end partway through one label. This is why the [old occurrence copies](readout-frontier.md#r6-actual-refutations-can-require-linear-degree-in-the-readout-count) no longer require one affine link per neighboring copy.

## Sparse witnesses on unary guard forests

Here guards may be constants, a single positive literal or a single negative literal. Tests may be arbitrary quadratic polynomials, with repeated or overlapping supports. For a guard that is a positive literal, give the flag a parent pointer to the required flag. These edges form a forest. Negative guards remain constraints. A legal support is a union of paths to roots, with disabled flags absent and negative pairs forbidden.

Take a satisfying word minimal under deletion. Its active forest has at most $`2k`$ leaves. In fact any set of active leaves can be deleted simultaneously without affecting the remaining positive dependencies. A deletion cannot spoil a negative requirement on a remaining one. If there were $`2k+1`$ leaves, vary those deletion choices independently. The product of the tests has degree at most $`2k`$ on the resulting cube. Its number of ones is even, since each monomial misses some coordinate. One of these settings is the original word. Another gives a strict deletion, a contradiction. The bound is sharp on $k$ products of distinct pairs of free bits. Starting from any given witness, one can also carry out this shortening by testing at most $`2^{2k+1}`$ settings per deletion round.

For the reduction to a colorful clique, list up to $`2k`$ root paths by their starting vertices in a fixed depth-first ordering, padded on the right by empty choices. The order is computed on the whole positive forest. Reject a path violating a guard and two paths whose union violates a guard. These restrictions suffice for the union. Each active flag has its positive parent on its own path. Every forbidden pair in the union would already occur on one or two paths.

Write the paths as binary vectors $`p_i`$. The vector of their union is

```math
 w=\bigoplus_i p_i\ \oplus\ \bigoplus_i(p_i\cap p_{i+1}).
```

Indeed a vertex belongs to a contiguous interval of the paths, because its descendants occur consecutively. At a vertex in $d$ paths, with $`d\gt0`$, the two sums count $d$ and $`d-1`$ occurrences. At an absent vertex both are zero.

There are at most $`4k-1`$ summands $`v_i`$ when $`k\ge1`$. Use one color for each path slot and one for each intersection slot. The latter stores two endpoint names and is linked by equality to the neighboring slots. Let $Q$ denote the vector of tests. The required feature sum is

```math
 Q(w)=Q(0)+\sum_i\bigl(Q(v_i)+Q(0)\bigr)
   +\sum_{i\lt j}\bigl(Q(v_i+v_j)+Q(v_i)+Q(v_j)+Q(0)\bigr).
```

This identity follows by expanding the affine and quadratic monomials. For each summand in this last calculation add one color storing the one or two relevant slot choices, an incoming $k$-bit value, and the outgoing value after adding that contribution. Pairwise equality links enforce the slots and the successive values. Restrict the initial state to $`Q(0)`$ and the final state to all ones. Between colors with no restriction allow all pairs, and where several restrictions apply take their intersection. The number of colors is $`O(k^2)`$ and each color uses at most $`2^k(m+1)^4`$ records. All compatibility tables are computable in fixed-parameter time. For no tests return the zero word. This proves membership with no bound on the number or sizes of the positive trees. In particular it supplies the converse for the chain construction.

## A shallow construction testing only terminal flags

There is a different transfer for which no tested flag occurs inside any guard. Begin with one free root per color. Split a permission $p$ into two children. The left flag $l$ requires $p$, and the right requires $`p+l`$. If $p$ is zero both children are disabled. If it is one at most one child can be active, and either is possible. Recurse on balanced halves of the label list. Before using a left child as a parent, pass it through one fresh unary permission. This keeps the number of guard uses at most two, including its use by the right sibling.

Below each label distribute permissions to its private occurrences through a balanced binary tree of unary guards. Use fresh terminal occurrences, one per endpoint of each allowed pair. For each pair of colors require the XOR of the corresponding private products to equal one. A missing relation uses a disabled pair. All these products are disjoint. There are $`\binom c2`$ tests and no separate affine readouts. An active product supplies a genuine edge. The permission trees allow at most one selected label per color, and every color must appear. Conversely turn on the paths of the chosen edges of any clique. Each tester sees exactly one product. This uses a linear number of flags in the explicit vertices and edges plus the number of color pairs, with logarithmic height. A simpler construction can guard each vertex by even parity of its later same-color vertices and require odd parity per color. That version allows dense guards. Sharing one vertex guard across two incompatible neighbors by taking the parity of conflicts would admit two conflicts at once, as in the [three-color control](one-affine-guard-per-bit-with-logarithmically-many-readouts.md#choosing-one-vertex-per-color).

The unary-chain construction reads internal coordinates. The shallow construction needs a two-input guard. Their combination leaves open the cost with unary guards and only terminal occurrences.

## Translation rank and simultaneous tests

Let $F$ be a final Boolean test on a binary vector. The following observation applies to an arbitrary supplied affine argument to $F$. In the binary group algebra let $L$ send $`X^u`$ to $`F(u)`$ by linearity. The space

```math
 J=\{a:L(ab)=0\text{ for all } b\}
```

is an ideal by associativity. The matrix of this bilinear pairing has entries $`F(u+v)`$. Its binary rank $D$ is exactly the dimension of the quotient by $J$. Equivalently $D$ is the dimension of the span of the translates of $F$. The identically zero test is immediate.

The [ordered interpolation proof](one-affine-guard-per-bit-with-logarithmically-many-readouts.md#interpolating-all-readout-values) works in this quotient. Use the image of each column monomial and apply $L$ at the end, translating by any constant offset first. Every monomial squares to one. Thus the response remains the exact multilinear extension of the Boolean test on control settings. With a supplied quotient multiplication table, column images and $L$, randomized search takes polynomial time in $D$ and the input length. This statement alone does not construct the quotient from a circuit for an arbitrary predicate. For independent exterior choices entering through separate affine offsets as in the [label comparison](one-affine-guard-per-bit-with-logarithmically-many-readouts.md#the-cost-of-comparing-labels), the formal matrix of accepting coefficients factors through this same bilinear pairing. Its support is exactly the extendible pairs and its rank is at most $D$.

For a quadratic $q$ write $`q_0(x)=q(x)+q(0)`$ and $`B(x,y)=q_0(x+y)+q_0(x)+q_0(y)`$. If the alternating form $B$ has rank $`2r\gt0`$, the translation rank is exactly $`2r+2`$. First differences consist of the polar linear forms plus constants. Second differences include the constant one. Consequently all polar rows and the constant are present, and $q$ supplies one additional independent function. A nonconstant affine test has rank two.

An explicit algebra for a single quadratic has coordinates consisting of a mass, a vector in the quotient by the radical of $B$, and a final value. Denote the form on this quotient again by $B$. With scalar extension to the evaluation field, use

```math
 (a,u,b)(c,v,d)=(ac,\ av+cu,\ ad+cb+B(u,v)).
```

The unit is $`(1,0,0)`$. Bilinearity gives associativity, symmetry gives commutativity and alternation in characteristic two gives square one on mass-one elements. Send a basis monomial $`X^x`$ to $`(1,[x],q_0(x))`$. The polar identity makes this multiplicative even if a linear term varies along the radical. Read off $`b+q(0)a`$. A nonzero off-diagonal entry of the polar matrix gives a pivot pair. Subtracting the symmetric sum of the two row outer products clears both pivot rows and columns and leaves the orthogonal complement. Explicitly, the two pivot vectors pair to one, and subtracting the unique linear combination with the same two pairings projects every vector into their complement. Repeating gives $r$ coordinate pairs with standard alternating form.

For simultaneous tests take the tensor product of these algebras, sending each monomial to the tensor of its images and using the product functional. Each block sees the **same** flag word and activities. For $a$ affine and $h$ genuine quadratic tests of ranks $`2r_i`$ this uses dimension

```math
 D_* = 2^a \prod_{i=1}^h(2r_i+2).
```

Handle constant tests directly or use a redundant two-dimensional block. This is an upper bound for overlapping supports. When all nonconstant tests have pairwise disjoint argument sets and the argument vector itself varies freely, their translation matrix is a Kronecker product, so equality holds. A matching of $s$ terms has polar rank $`2s`$. A complete bipartite quadratic with nonempty shores has rank two regardless of its number of products. Dense rank and the number of sparse simultaneous factors play separate roles.

In the paired basis the product of two basis elements is zero or one basis element. The [solver](../experiments/ordered_quadratic_tests_by_translation.py) uses $`O((1+m+E)(1+a+h)D_*^2)`$ scalar work and index operations beyond polynomial preprocessing, where $E$ counts guard dependencies. Indices have $`O(\log(2D_*))`$ bits. The field size, miss bound of one quarter and backward witness rule are as in the affine algorithm. Remove the tested response by multiplying it again and examine the final linear functional. On zero use the enabled response. On a hit check every flag and quadratic. This gives randomized polynomial time when the logarithm of the dimension is at most logarithmic in the input size, in particular for one dense quadratic and logarithmically many affine tests. The [termwise expansion](one-affine-guard-per-bit-with-logarithmically-many-readouts.md#a-checked-witness) already suffices for that latter case. The new bound exploits low polar rank without multiplying out dense lists. Dimension here charges this representation, with no time lower bound for all algorithms.

## Sharp comparison of two independent labels

For **one** pure matching on internal flags, acceptance is equivalent to the feasibility of setting both endpoints of some pair. In a legal word having such a pair, clear all flags before its earlier endpoint. Compare the resulting word with the word also clearing that endpoint. Both are legal, and exactly one product toggles. This remains true if the tested flags feed other guards. Two tests need not behave this way. On six bits let each require its successor and let the last be free. Requiring the product of the first two forces all six to one. The XOR of the products on the two remaining consecutive pairs then vanishes, even though all three products can be active together.

Let a fixed tester receive two independently encoded labels through additive guard offsets only. Require equality of $n$ labels with $s$ disjoint internal pair products in a single test. The exact maximum alphabet for $`s\ge1`$ is

```math
 n_{\max}=\max(4,2s).
```

For the upper bound suppose $`n\gt4`$. Each individual pair, tested by requiring its two flags, has acceptance support inside the diagonal. The formal two-affine-output factorization has dimension four over the rational function field of the selector activities. All its left and right vectors are nonzero because the sum of coefficients is one on every factor and hence on each product. The constant target shift also has coefficient sum one. If a pair handles $h$ diagonal entries, the corresponding left and right vectors pair nondegenerately, using $h$ dimensions. There must be an inactive label since $`h\le4`$. Its left vector is independent of the active left vectors by pairing with the active right vectors. Its nonzero right vector annihilates all $`h+1`$ left vectors so obtained. Hence $`h+2\le4`$. By the one-test equivalence all $n$ labels must be covered by the $s$ pairs.

One product handles four labels by testing equality of two-bit codes, one bit per endpoint permission. For $`s\ge2`$ assign two labels to each product. For that comparison encode its two labels identically on the two sides by codes zero and one, and encode every outside label by code two on the left and three on the right. The two coordinate-equality permissions enable a product exactly on its two assigned diagonal cells. Each label therefore has a unique available product when the inputs agree. Optional flags cause no false positives.

## Replays

The [compressed solver checks](../experiments/check_the_translation_cost_of_disjoint_quadratic_tests.py) compared 216 response vectors with all Boolean control evaluations, 148 feasible and 134 hits at the small fixed precision. A 1,024-term quadratic with five affine tests gave dimension 128 on both signs. Changing a shared activity between two identical pinned contributions gave 11 versus 13 in the field of size 16, a false nonzero sum. The three disjoint widths one, two, two gave exact translation rank 144. All 3,072 single-matching comparisons and 828 equality pairs passed.

The [terminal construction](../experiments/disjoint_matching_tests_on_colored_choices.py) checked all 4,096 three-color tables at side two and all 4,096 clique lifts across them. Of 52 actual solver runs on selected two- and three-color instances, 41 hit on the first trial and three on the second. Eight infeasible instances gave no hit in six trials, with ground truth from direct label enumeration. The side-16 lift checked 4,650 flags at height 15 without allocating the 135,796,744-dimensional tensor.

The [chain encoding](../experiments/unary_chains_with_disjoint_quadratic_readouts.py) and [forest checks](../experiments/check_unary_chains_and_sparse_path_certificates.py) gave 4,128 witnesses across 4,112 inputs. There were 978 negative cases with all relations nonempty. Complete sweeps on 46 inputs checked 73,645 legal threshold words, and a larger input checked 828 positions and ten matching tests. Across 135 unary forests all pairwise-compatible paths reconstructed legal words and every legal support was obtained. The feature checks produced 1,737 certificates including 429 shortenings. These checks evaluate local slot consistency on actual words. They do not materialize the full clique reduction.

[Lean](../lean/PolarGuardTranslation.lean) verifies symmetry, associativity, the square and the polar translation step for the compressed product. The trust-zero check with Lean 4.19 and Mathlib `c44e0c8e` reports only `propext` and `Quot.sound`. The quotient, tensor construction, parameter reductions and equality bound remain mathematical arguments.
