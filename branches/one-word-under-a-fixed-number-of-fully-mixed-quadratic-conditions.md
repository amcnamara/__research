# One word under a fixed number of fully mixed quadratic conditions

December 14, 2026. Family 947. The [solver](../experiments/keeping_an_extra_test_live_on_mixed_quadratic_rows.py) at `66c9a5592` keeps a separated test live through the remaining restrictions. The extension at `064de7dad` projects the difference columns before looking for a useful equation to separate. This allows the number of dimensions in the full space of directions to grow.

## Input and result

Use multilinear Boolean polynomials over the binary field. All supplied rows are wanted zero. Let $F$ denote their span on $n$ bits. A **triangular** space is spanned in some invertible affine coordinates by

```math
 t_i=x_i L_i(x_{i+1},\ldots,x_n),\qquad 1\le i\le n,
```

where each activation is affine, possibly constant. Let $k$ be a fixed nonnegative integer. Assume $F$ contains a triangular space $T$ of codimension at most $k$. The input can use any row basis, redundant rows and any affine change of the variables. None of $T$, its order, its chart or the additional quadratics is supplied.

**Result.** There is a deterministic polynomial-time algorithm for each fixed $k$ which returns a verified common zero on every such YES instance and reports emptiness on every such NO instance. There is no limit on the number of solutions. Runtime is polynomial at that fixed budget on arbitrary input as well. Outside the promise a search may decline. The implementation accepts the quadratic interface or the [signed triple parser](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py) with its expansion map. An arbitrary system of triples need not have this presentation.

The proof extends [one mixed condition](seven-directions-per-plane-for-one-hidden-quadratic-test.md) at `79f41484f`. The [recognition test](the-same-remaining-equations-after-every-rank-one-guard-choice.md) at `26220b6a3` can separately certify at most one additional row. It gives a check on our intermediate examples. The present construction seeks a word directly, without first certifying an order. A chart recovered independently would also allow [ordered evaluation](readout-frontier.md) of any fixed product of acceptance indicators. The [logarithmic readout algorithm](one-affine-guard-per-bit-with-logarithmically-many-readouts.md) uses a supplied order and a different restriction on outputs.

## A live test and two degree budgets

In a recursive call let $h$ bound the remaining codimension. Keep an explicit polynomial $w$ wanted **one**, initially the constant one. Its degree $d$ is at most $`2(k-h)`$. Moving a complementary row $p$ out of the equations into the test multiplies $w$ by $`1+p`$.

Use reusable polynomial calculus with multilinear reduction, allowing linear combinations and multiplying earlier rows of degree below the cap by any variable. At an echelon basis with columns ordered by degree, every combination of degree below the cap uses only pivots below the cap. Queue all their variable multiples as each new pivot enters. This computes the closure by linear algebra on all monomials through the cap. In particular arbitrary affine multipliers at the same step and affine substitutions within the degree bound are allowed.

**Primary bits.** On the promise, $w$ vanishes on the zeros precisely when it belongs to this closure at degree

```math
 \max(3,d+2h+1)\le\max(3,2k+1).
```

For the substantive direction take any hidden complement $`q_1,\ldots,q_s`$ with $`s\le h`$. Then $`w\prod_{i=1}^s(1+q_i)`$ vanishes on the triangular base. [R4](readout-frontier.md#r4-a-degree-bound-for-polynomial-calculus-on-the-acyclic-branch) gives its derivation with one extra degree. Each base row is a linear combination of input rows. Remove factors in reverse order by adding the product of the preceding factors and $w$ times the corresponding input combination $`q_i`$, costing at most $`d+2s`$. This proves the claim and, at the root, detects every promised NO.

**Row selectors.** We need a basis of the span of the actual products of two affine functions in $F$. Affine functions, including constants, count as products. The [coefficient procedure](../experiments/reading_a_quadratic_test_on_mixed_one_guard_equations.py) uses degree $`\max(3,h+2)`$ on the selector bits. Here is the justification for several extras.

Write a selected polynomial as $`f=\sum_i b_i t_i+\sum_j r_j q_j`$, with the coefficients linear in the public selector, choosing a linear section and padding to $h$ extra coefficients by zeros. Use the [support identities](reading-a-hidden-quadratic-test-on-ordered-guard-equations.md#identify-products-using-two-points-of-the-support) at `c4f0b3353`

```math
 B_f(s,t) f(x)(1+D_s f(x))=0,\qquad
 D_s f(x)=f(x+s)+f(x),\quad B_f(s,t)=D_s f(t)+D_s f(0).
```

It suffices to generate these for $x,s$ of weight through three and unit $t$, by multilinear interpolation in these arguments. Work on any affine selector section containing no product. For $`h\ge1`$ temporarily fix the first $`h-1`$ extra coefficients. The remaining expression has one formal coefficient $r$ and a fixed additional quadratic summand. The [two-bit elimination](selecting-an-affine-product-by-keeping-the-two-coefficient-values-together.md#eliminate-a-formal-pair-without-first-splitting-the-system) at `f5a7965a2`, with code at `34a6fdc0c`, still refutes at degree three.

Indeed, on processing guard $i$, earlier coefficients of nonconstant activations have affine representatives in $r$. The fixed summand adds constants to each evaluated polar and difference. The only formal bits needed are still $`r,b_i`$. For a pair making the difference along $`x_i`$ nonconstant, choose polar one. At any point with that difference zero the support identity forces $`f(x)=0`$ on the pair. The two affine tests from the polar and the last factor give the pair indicator directly if independent, or can be completed to it by the missing tests at total degree at most three including $`f(x)`$. The maintained linear equations justify each replacement with at most two further affine multipliers. Feasibility of all these evaluation equations on the pair would make $f$ vanish on a hyperplane, hence a product in that section. Affine elimination times the pair indicator excludes the pair. For a nonconstant activation, at least one choice of $`b_i`$ is excluded for each value of $r$. Adding the two exclusion indicators fixes $`b_i`$ affinely in $r$. For a constant activation both choices have the same difference and offending values of $r$ are excluded outright. At the end all differences would be constant, also a product. This is the degree-three argument with the offset included.

Multiply every line of that proof by the indicator of the temporary pins. The temporary equations become identically zero, the other initial lines are obtainable by variable multiples, and each allowed degree-two multiplication step now starts at degree at most $`h+1`$. Summing the resulting indicators gives one. For zero extras use a dummy final coefficient at zero. Thus the same capped closure decides product existence on **each** section. Pin each bit by trying zero then one, verify the factors, and repeat on parity-one sections from a basis orthogonal to the products already found. Failure on each such section gives the entire product span. This argument only concerns products in the displayed row space.

If that span has positive codimension $c$, it contains $T$. Move any complement into $w$ and continue with $`h-c`$. On an unsupported trial a claimed loss greater than $h$ causes refusal. If the number of remaining independent equations is at most $h$, they can all be moved into $w$.


## Sections and the end of the recursion

For a product basis use the [difference spaces](seven-directions-per-plane-for-one-hidden-quadratic-test.md#compute-the-difference-spaces-without-the-chart). A moving quadratic product $`p=ab`$ has three possible affine factors $`a,b,1+a+b`$ with any two multiplying to $p$. A displacement $v$ moving the product flips two factors. The third equals $`D_v p`$. For a moving affine row the difference is one and the row itself is the sole transverse factor.

Suppose $`\dim D_v F=1`$. Use any such displacement and any moving basis row $p$. Its transverse factors give at most two covering sections by setting one to zero. On either section the restricted equations are precisely the restriction of $`\ker(D_v|_F)`$. By the [rank-one lemma](seven-directions-per-plane-for-one-hidden-quadratic-test.md#rank-one-needs-no-branch) the invariant part of $T$ stays triangular and loses at most one dimension. Restriction of the invariant space is injective, since it sees one representative of every orbit. Thus the same $h$ holds on **both** children. Restrict $w$ as well. Test its vanishing by the primary degree bound on each child. Choose the first child still having a hit. This is a single path with no exponential factor in the number of restrictions. It matters that the selected zero also satisfy the known test.

When $`h=0`$, use `choose_known`. The [retraction theorem](keeping-the-readout-live-through-mixed-affine-restrictions.md#two-covering-sections) at `449ec8a4d` makes the semantic triangular presentation hereditary under every certified affine retraction. The initial degree-three closure gives the entire quadratic vanishing space, which restricts exactly by composition with the retraction. On an ordered zero set this space includes all defining guards. Thus degree $`\max(3,d+1)`$ still decides vanishing of $w$ there by R4. For each [proposed direction](reading-a-hidden-quadratic-test-on-ordered-guard-equations.md#find-a-direction-that-can-keep-the-readout) solve for affine $g$ with $`g'(v)=1`$ and $`gD_v f`$ vanishing for each defining quadratic $f$. The reset $`x\mapsto x+g(x)v`$ preserves the set. Its pullback of $w$ is $`w+gD_v w`$, affine in the parameters of $g$ and of degree at most $d$ in the primary variables. Membership of this pullback in the closure is a linear-space test. A particular solution and its translates by a kernel basis detect a successful reset whenever one exists for this direction. The cited list supplies a direction with two covering sections, so some trial retains a hit. Substitute and continue to a point, then lift.

## Project the equations of a difference space

It remains to reduce $h$ when $F$ has an independent product basis and no rank-one displacement remains. Assume a live point exists. A constant contradiction is then absent. Take $T$ and choose a complement of at most $h$ **actual products** from the public basis. In the hidden order write these as $`M_l B_l`$, where $`M_l=x_{i_l}+D_l`$ and $`D_l,B_l`$ are affine on strictly later bits. Indeed take the earliest occurring coordinate in a product. If both factors contain it, use the third factor with one of the first two. An affine row uses $`B_l=1`$.

Let $j$ be the first coordinate occurring in any $`L_i`$ or $`B_l`$. If none occurs, all rows are affine. A nonconstant row would give a rank-one displacement, and the empty span was handled above. Choose an index $`i\lt j`$ at the head of a product whose second factor uses $`x_j`$, and put $`u=e_i`$ in the hidden chart. Of the guards only $`t_i`$ can move. For the extras only $`M_l`$ can change. Hence

```math
 P=D_u F,\qquad 2\le r=\dim P\le h+1.
```

No form of $P$ uses a coordinate before $j$, and the coefficient of $`x_j`$ defines a nonzero functional $`\pi`$ on $P$.

Enumerate spans $P$ of $r$ independent labels among the public affine factors and one, for every such $r$. The true $P$ occurs because the differences of a public product basis span the image. Compute

```math
 V_P=\{v:D_v F\subseteq P,\quad a'(v)=0\ \text{for all }a\in P\}.
```

As in the rank-one lemma, these are linear conditions. A quadratic row without a label in $P$ must have both factor directions killed. With one label in $P$ it suffices to kill that one. Two labels in $P$ already force the product to be fixed. The definition handles the affine rows as well. The true $u$ belongs. The difference columns are linear on this space since each displacement fixes every difference there.

For each nonzero functional $`\pi`$ compute a basis of the following space of binary masks on the rows.

```math
 X=\{\,\pi\circ D_v|_F:v\in V_P\,\}.
```

**Small projection.** For the designated $P$ and $`\pi`$,

```math
 \dim X\le h\,2^{r-1}+h+1.
```

To count the possible nonzero entries of the masks, switch to the hidden basis of guards and the chosen extras. Later guards have zero projected difference because they ignore $`x_j`$. Allow one entry for $`t_j`$ and at most $h$ for extras. For a prefix guard $`t_b`$ with $`b\lt j`$, the difference cannot contain $`x_b`$ since it lies in $P$. Thus the activation does not change under $v$, and the difference is either zero or $`L_b`$. Only the $`2^{r-1}`$ labels of $P$ with projected value one matter.

Here the repeated-label argument from the [rank-three comparison](four-bits-when-the-first-nonzero-derivative-has-rank-three.md) is useful. Any one nonzero prefix label occurs at most $h$ times. Otherwise a nonempty sum of the corresponding coordinate flips kills the linear parts of all $`M_l`$ by dimension. It already kills every activation and every $`B_l`$. Its only nonzero differences would all be that same label, giving rank one. This proves the bound, which is invariant under the change of row basis.

Skip larger projected spaces. In all other cases try every nonzero mask of $X$. In particular this includes $`\lambda=\pi\circ D_u|_F`$. The following step is necessary because a small projection alone need not lower the number of unknown equations.

## Retain a moving product

For the true mask consider its kernel $K$ on the row space. All guards except possibly $`t_i`$ are in $K$ and ignore $`x_i`$. If $K$ contains any product moving under $u$, the span of those guards and that product is triangular. Use a transverse factor as the new first coordinate and keep all old coordinates except $`x_i`$ in order, allowing zero guards. The other factor is independent of this first coordinate, choosing the unflipped factor in the quadratic case. The new row is independent of the retained guards by its difference. This gives a triangular subspace of dimension at least $`\dim T`$ in the hyperplane, reducing the codimension bound by one.

We need no search for that product. Also generate the following additional masks.

* For each public basis row with mask zero assign difference zero.
* On a hit use the unique affine factor belonging to $P$, or one on a moving affine row. Skip this additional calculation if the required label is ambiguous or absent.
* Read each coordinate of these assigned labels in the chosen basis of $P$ as a binary mask. Try every nonempty proper submask so obtained.

Indeed if **no** product of $K$ moves under $u$, the zero assignments are exact. Each hit moves and has exactly one possible label in $P$, because the transverse factors change under $u$ and every member of $P$ is fixed. Thus the entire difference column has been reconstructed. There are at least two distinct nonzero labels by $`r\ge2`$. Some coordinate separates them. Its mask is a nonzero projection of the same difference column and leaves one moving basis row in its kernel. The preceding triangular argument applies. [The Lean check](../lean/ProjectingHiddenGuardDifferences.lean) at `d7dbca527` proves column recovery and the separating submask implication given the stated hit labels, a separating coordinate and a decision on missing a moving row. Both lemmas pass Lean 4.19 at trust zero without axioms. The geometric inputs and dimension argument are proved above.

For each candidate hyperplane keep a kernel basis and move one complementary row into $w$. Recurse with $`h-1`$. The true trial keeps exactly the same accepted points. It is enough to try a mask once, since the resulting recursive input depends only on that mask, the row basis and the current test. Even when a mask was already tried for another plane the code still considers its new label reconstructions.


## Cost of all trials

On a promised positive branch, taking a true product span, each rank-one choice with a surviving test, and some enumerated mask gives another such branch. Moving $c$ rows into the test spends $c$ units of the hidden budget and adds at most $`2c`$ to its degree. Each substitution is affine. Thus induction starting at $`w=1`$ reaches a checked word. The closure at entry settles promised NO instances. Soundness of emptiness follows from polynomial calculus on every input. Each lift verifies all incoming rows and the incoming test, and a failed trial cannot end its parent's loop.

For a concrete time bound let $N$ dominate the explicit input length, $n$ and the number of rows, with $`N\ge2`$. Echelon bases, products, interpolation and closure on either variable set take $`N^{O(k+1)}`$ bit operations per call, including repeated selector pins and at most $n$ rank-one restrictions. Ordered proposals are polynomial even on an unsupported branch by the dimension tests of [the public reader](reading-a-hidden-quadratic-test-on-ordered-guard-equations.md#find-a-direction-that-can-keep-the-readout). After thinning, at most three labels per independent product plus one enter the enumeration. At most $`N^{O(h+1)}`$ spans are proposed. Each has fewer than $`2^{h+1}`$ nonzero functionals, and each retained projection gives at most $`(h+2)2^{h\,2^h+h+1}`$ masks including the further coordinate trials. A branch can do all this work and fail. Its recursive calls have strictly smaller budget, including a split within the same call. Each rank-one pin is a step within a single call. The total is bounded by $`f(k)N^{O((k+1)^2)}`$ for some computable function $f$. This is polynomial for each fixed $k$, with no assertion of polynomial time at a growing budget.

The optional preliminary search tries entire directions modulo periods through a fixed dimension bound. It uses the seven trials of `79f41484f` at one remaining condition. At two conditions the [four-bit bound](four-bits-when-the-first-nonzero-derivative-has-rank-three.md) at `13f81028d` suffices if no smaller positive rank occurs. In a rank $r$ trial the invariant kernel, the first moving equation and $`r-1`$ further moving equations span the input space. Set either transverse factor of the first to zero and add the other $`r-1`$ rows to the live test. This spends exactly that much budget. The search can fail to have the new promise on a bad guess. Its branching cost through fixed width has the same polynomial bound and it returns only verified hits. The comparisons below use `width=0` to omit this shortcut and test projection directly.

## When the first projected mask loses the promise

[The experiment](../experiments/probing_the_projection_of_a_large_guard_difference_space.py) at `3dd7c8962` extends the simultaneous pair flips of `585a6d574`. Take $`b_0\ge2`$ blocks, with global variables $`x,c,a,b`$, and rows

```math
 xc,\quad (x+y_1)(c+a),\quad (x+y_2)(c+b),\qquad
 y_i(r_i+s_i+y_{i+1}),\quad r_i a,\quad s_i b
 \quad(1\le i\le b_0),
```

where $`y_{b_0+1}=0`$. Use the order $`x,c`$, the $y$ variables, the $r$ and $s$ variables, then $`a,b`$. The middle two global products are the designated extras. On $`P=\langle c,a,b\rangle`$ the displacement must kill $`c,a,b`$. Reading the coefficients at $`r_i,s_i`$ forces every $`y_i`$ fixed. Then the $`r_i,s_i`$ flips must match. Thus the space modulo periods has dimension $`b_0+1`$, including the $x$ flip. The projection on $c$ has dimension one, while those on $a$ and $b$ have dimension $`b_0+1`$ each. At 46 variables the measured dimensions are $`1,15,15`$ and there is no rank-one move.

Numbering the first three rows by the low bits, the $c$ projection gives mask seven. Any moving row in the kernel combines two of those first three products plus local rows. Its $x$ difference is one of $`a,b,a+b`$. A product would have to vanish where this difference vanishes, yet the corresponding term $`cy_1`$, $`cy_2`$ or $`c(y_1+y_2)`$ survives there. No local row involves $c$. Therefore only local rows can contribute to a triangular subspace. The local rows attain dimension $`3b_0`$, exactly two short of the kernel dimension. The next budget would allow only one. Recovering the difference labels gives masks two and four. Each retains a moving product and each leaves at most one extra. At ten bits `da8fa3141` rejects precisely mask seven among the seven tests and direct factorization rejects all 192 moving kernel elements. The separate original-chart check on the ten-bit parent finds eight ordered products among nine independent rows. Mask two leaves eight ordered rows, and mask four leaves seven ordered rows among eight. The parent already has a one-extra chart. Other first directions can work. The obstruction is to the stated projected choice.

A separate census used 64 mixed four-bit systems at each budget from one through four. Against direct enumeration of every input and every row combination all 256 word or emptiness decisions and product dimensions matched. The positive counts were 63, 54, 45 and 39. This checks several budgets and does not replace the induction.

## Signed acquisition and verification

[The signed comparison](../experiments/testing_two_hidden_conditions_on_signed_guarded_triples.py) at `3edbb046c` takes public triples only. The base on eight bits is `dag(8,139)` from `afd42dae8`. In its original coordinates write the first two bits as $`x_1,x_2`$. Appending a new flag $y$ with $`yx_1=0`$ and $`yx_2=1`$ gives the split test. All nine solutions have $`y=1`$. After separating the last condition, setting $`y=0`$ loses every hit. Setting $`y=1+x_1`$ keeps all nine. The known test distinguishes these two sections even after mixing. Here three earlier searches also find words, although the one-extra solver declines. Replacing $`x_2`$ in the last condition by $`x_1`$ gives the matched negative.

For the growing comparison use instead the extra product $`(x_2+x_3+x_7+x_8)(1+x_3+x_4+x_6)`$ and $j$ new guards $`z_i x_1`$. At the base, 19 solutions have first bit zero and 11 have it one, hence $`19\cdot2^j+11`$ at every size. The nested, hidden binary, private pair, odd block and one-extra searches all decline on the six signed examples. These are finite observations on the six tested prints. For the ordered presentation given to the generator the count itself is easy. At eight bits the independent one-extra recognizer also rejects. The path test is `path(8)` of `196c07b4a` with rank floor three. The direct rank-three reader succeeds there too.

| Comparison | Clauses per sign | Primary solutions | First verified primary integers by sign |
|---|---:|---:|---|
| Split | 888 | 9 | 396, 268 |
| Split negative | 860 | 0 | empty on both |
| Changed affine factor of `196c07b4a` | 336 | 0 | empty on both |
| Path | 615 | 35 | 129, 193 |
| Growth at $j=0$ | 611 | 30 | 121, 89 |
| Growth at $j=1$ | 764 | 49 | 345, 281 |
| Growth at $j=2$ | 995 | 87 | 15, 271 |

Each word was expanded and checked clause by clause. The selector adds its own prescribed bit. On the largest positive, source name 222 takes one then zero, and the selector appends zero then one. Original order-twenty probes checked the lead and stitch at 1,953,687,869 labels there. On the original layout the [half-chain split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) at `3743784e` gives both calls in polynomial time at fixed order from any checked word. Thus the success probability is one on the covered YES inputs. Only probes were run at that size. The two complete verifications on each shortened 3,144,952-row print gave 270336 and 306240 or 306242 under 393119. The heavy check verified then declined after three attempts on the translated arm. The overlapping parity and 2,048 fixed-matrix checks passed.

A clean archive of `3dd7c8962` reproduced both scripts byte for byte under Python 3.14 and both Lean results under 4.19. Run the following from the repository root.

```sh
python3 -B experiments/probing_the_projection_of_a_large_guard_difference_space.py
python3 -B experiments/testing_two_hidden_conditions_on_signed_guarded_triples.py
lean --trust=0 -DwarningAsError=true lean/ProjectingHiddenGuardDifferences.lean
```

The condition is a bound on the extra dimension of a particular public row span. It has not been established for general SAT encodings. Neither a class separation nor a collapse follows.
