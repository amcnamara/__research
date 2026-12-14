# Changing the tree of a quantum state using endpoint cuts

A labelled quantum state given by rational tensor factors on one binary tree can be moved to another supplied binary tree. The new tree comes with **no factors**. To control error one needs small Schmidt tails of the true state in the two endpoint trees. All other cuts needed by the algorithm follow from those two lists. This also lets consecutive quadratic signs use different branching layouts.

Give the algorithm a nonzero amplitude network on a rooted full binary tree $T$ of $`n\ge 2`$ qubits, a rooted full binary tree $U$ with the same leaf names, an integer $`r\ge1`$ and a rational tolerance $`0\lt\epsilon\le1`$. Entries may be complex with rational real and imaginary parts. A site core has two rows. At an internal node the rows are indexed by pairs of child indices and the columns by the index passed up. The root has one column. The supplied amplitudes specify a state up to normalization. Unrooted trivalent trees can have one edge subdivided by an identity pairing to serve as the root.

Identify a node with its set of leaves. Write $`e_r(X)`$ for the sum after the largest $r$ eigenvalues of the reduced density on $X$ in the true normalized pure state. Thus it is a **squared** tail. Define

```math
 E(T,U)=
 \sum_{X\in T,\ X\ne T_{\rm root}}\max(1,|X|-1)\,e_r(X)
 +\sum_{B\in U,\ B\ne U_{\rm root}} (|B|-1)\,e_r(B).
```

For one conversion suppose the true state is the normalized input and $`E(T,U)\le(\epsilon/32)^2`$. In time polynomial in the input length, $r$ and $`1/\epsilon`$ we obtain an explicit network on $U$ with vector error below $`\epsilon/16`$ before final normalization. We can sample the measured labels within total variation $`\epsilon`$. In this case taking $r$ at least the largest input bond makes the first sum vanish. The two sums are useful when the input is itself an approximation and the comparison state is inaccessible. These are sufficient conditions on the true state, with no tail oracle.

[Shi, Duan and Vidal, Theorems 1 and 3](https://arxiv.org/pdf/quant-ph/0511070#page=3) give canonicalization and a local exchange at the current bond sizes. A general sequence of exchanges might meet an exponentially expensive cut. [Ballani and Grasedyck](https://epubs.siam.org/doi/10.1137/130926328) address the different problem of finding a tree from entries. We take both shapes as input. The [earlier wire conversion](changing-the-wire-order-between-compressed-dense-scores.md) and [localized interval audit](charging-only-the-changed-interval-in-a-schmidt-order-conversion.md) give the comparison on paths.

## Constructing the cuts and the factors

Prune $T$ to a set $D$ by discarding missing leaves and suppressing unary nodes. Call the result $`T|D`$. Start at the root of $U$. On entering a target node $D$, the current branch there has shape $`T|D`$. A leaf needs no work. Otherwise let the two target children be $`B,C`$. Split the current branch in postorder, leaving unchanged any subtree meeting only one side.

Consider an old node $X$ of this restriction that meets both sides. Its two child branches have been split. Each now contributes one or two hanging trees. In old child order, call them $`(a,b)`$ and $`(c,d)`$, with $`a,c`$ on side $B$ and $`b,d`$ on side $C$. Omit any empty entry and suppress the corresponding unary vertex. Reassemble

```math
 ((a,b),(c,d))\ \longrightarrow\ ((a,c),(b,d)).
```

Contract the top vertex and the mixed child vertices into a single array. Its indices are the unchanged upward index and at most four hanging indices. Permute these axes. For each new pair use the identity from its two indices to their ordered product as the initial lower core. The contracted array reshaped on the product indices is the new top core. No sum or guess over physical leaf assignments is needed. This operation preserves every amplitude. When both contributors on a side exist, project the new lower bond as described below and pass its transfer into this top core. The procedure includes an unchanged local topology if it has a fresh join. A single hanging tree on one side just passes through.

Induction up the restriction gives $`T|B`$ and $`T|C`$. Recurse within them. In particular the old node in a restriction is the lowest old common ancestor of its surviving leaves. A newly joined branch on side $B$ has exactly the leaves $`X\cap B`$ for that original node $X$. A cluster left over from before the move retains its previous description as an intersection. This gives the whole route, including nodes where just three or two of the hanging trees exist.

The [crossing support bound](changing-the-wire-order-between-compressed-dense-scores.md#a-product-rank-and-a-sum-of-losses), applied to complements and using purity, gives

```math
 e_{r^2}(X\cap B)\le e_r(X)+e_r(B).
```

Only projections on newly joined branches need this bound. Contracting the constant-size block used no low-rank hypothesis on an alternative sequence of intermediate binary trees.

## Paying every occurrence

First compress the supplied cores once, in postorder at each nonroot cut. This costs one old tail per cut at rank $r$. Thereafter use comparison rank $`r^2`$ at each new join. Count a join even if the same set occurred at a different step.

* Fix an old $X$ and mark its leaves in $U$. A charge at target child $B$ needs at least two marks below $B$ and at least one below its sibling, since $X$ is mixed. The old node occurs at most once in this target split. In the pruned tree on the marks these children inject into the **nonroot internal** nodes, at most $`\max(0,|X|-2)`$. Adding the initial occurrence gives the old coefficient in the bound. The full old root has zero tail.
* Fix a target child $B$. Every new join on its side uses an old vertex whose two children both have a mark in $B$. Such vertices are exactly the internal vertices of $`T|B`$, so there are at most $`|B|-1`$ contributions. This argument counts both children of a split when both are created.

[RestrictedTreeCrossings.lean](../lean/RestrictedTreeCrossings.lean) proves the exact counts of eligible vertices and children for every binary tree with arbitrary Boolean leaf marks, including empty restrictions. Lean 4.19 checked `targetMultiplicity` and `oldMultiplicity` at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The mapping of projections to these counts, the linear algebra and the algorithm are mathematical arguments. Replay with `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/RestrictedTreeCrossings.lean` from this repository.

There are at most $`(n-1)^2`$ mixed vertices visited, since each internal target node uses at most $`n-1`$ internal vertices in its restriction. The number of projections is at most $`2n(n-1)`$ including the initial sweep. The sum of all their squared comparison tails is at most $`E(T,U)`$.

## Local projection and bit length

Use the [rational residual test](compressing-many-dense-sign-phases-under-a-true-state-tail-bound.md#a-small-explicit-subspace-with-no-spectral-gap-promise) at threshold $`0\lt\tau\le1`$. Start with an approximation at the required scale, checking its norm in $`[1/2,2]`$. During one projection write the current amplitude matrix at the cut as $`S=WFY`$. Here $W$ is the tensor product of the two hanging physical bases, or the identity at a leaf, $F$ is the core to be replaced, and $Y$ is everything outside. Compute $`G=W^*W`$ below by ordinary contraction. From the root down compute $`YY^*`$ by contracting the parent and the other child's Gram at each step on the path. Use the **current** cores each time, including any previous projection into the same parent. The induction needs no condition number bound on the exterior.

The residual test uses $G$ and $`FYY^*F^*`$. For $G$ within operator distance $1/2$ of the identity, it returns dyadic columns $A$ with

```math
 H=(A^*GA)^{-1}A^*G,\qquad
 P=W A H (W^*W)^{-1}W^*,\qquad
 \lVert(I-P)S\rVert_{\rm op}\le\tau .
```

Here $P$ is the orthogonal projector onto the columns of $`WA`$. Store $A$ and absorb $`HF`$ into the parent on this one leg. This realizes $`PS`$ exactly. The output has at most $`b=\lceil32/\tau^2\rceil`$ columns and the Gram of $`WA`$ differs from the identity in maximum absolute row sum by at most $`3\tau^2/256`$. Thus the tensor product of two such bases meets the next input test, since $`(1+3/256)^2-1\lt1/2`$.

This is where the order of computation matters. After the initial sweep all proper descendant bases are ready. In a split, each completed side passed to the next mixed vertex is either an untouched subtree or a certified fresh join of two completed sides. A mixed child top containing the transfers is contracted away at the next vertex. At the top of the current restriction it instead becomes a permanent ancestor above both recursive calls. This latter core can be poorly conditioned. It only enters the exterior and is never required to be a certified hanging basis. Multiplication into that core leaves the bases below it unchanged. This proves the input invariant through the entire conversion. The next conversion starts with a new full postorder sweep.

The price of a fresh join before compression is a product of two hanging widths, at most $`b^2`$. The block has at most four incoming legs and one outgoing leg of width at most $b$ each. Materializing the block, the identity reshapes, the updates and all exterior contractions costs polynomially many operations. Following the two supplied trees by leaf sets suffices to locate each operation. There is no diagonalization of an exponential ambient density matrix.

For bit cost use one common denominator per core, measuring height by the maximum bit length after clearing it, including the denominator. The [span construction](compressing-many-dense-sign-phases-under-a-true-state-tail-bound.md#rational-transfer-and-length-control) rounds the coefficients of each new basis at dimension $d$ on a dyadic grid of spacing at most $`\tau^2/(1024d^2)`$, with polynomial length. Every certified subtree consists entirely of such rounded bases. Consequently every inverse in $H$ uses only these bounded factors through their Gram and $A$. Its height is polynomial in $n$, $b$ and the precision by the determinant bound. None of the possibly large transfers inside an exterior participates in that inverse.

Consider the **sum** of heights over the network. A block contraction uses each removed core once in every product and places the resulting entries in a single new top core. The additional identity factors have bounded height. A projection removes $F$ and the parent core, contracts them once with $H$ into a new parent and leaves only $A$ below. By multiplying denominators the height increase in each operation is at most the heights of the fresh bounded factors plus the logarithm of the number of terms and a constant per factor for complex arithmetic. Thus total height remains polynomial over polynomially many operations. Computing the Gram of an exterior temporarily doubles the relevant heights. The power tests can increase these temporary bounds by a polynomial factor, but every selected direction is rounded before storage. No re-rounding of all ancestors is necessary.

For a comparison rank $R$, let $t$ denote the true tail norm on this cut. If $e$ is current vector error, the [squared error estimate](adding-true-schmidt-tails-across-noncommuting-sign-sweeps.md) gives

```math
 e_{\rm next}^2\le (e+\sqrt R\,\tau)^2+t^2 .
```

Use $`R=r`$ on the initial sweep and $`R=r^2`$ for joins. Consequently a conversion adds at most its number of projections times $`r\tau`$ to the additive budget, and at most $`E(T,U)`$ to the sum of squares. These sums can be kept open across many conversions interleaved with norm-preserving operations. Exact local reassembly is only a change of representation. It leaves every amplitude in the original label order unchanged.

For the single conversion set $`\alpha=\epsilon/(64(1+2n(n-1)))`$ and $`\tau=\alpha/r`$. Scale the input once to vector error at most $`\alpha`$ by contracting its squared norm and rounding the inverse square root to relative error at most $`\alpha`$ using integer comparisons. The additive cost including that scale is at most $`\epsilon/64`$ and the square-root cost at most $`\epsilon/32`$. Every partial error satisfies the same bound, so a failed norm check or an empty residual span cannot occur under the hypotheses. Divide by the final norm only for measurement. This costs at most twice the vector distance in total variation. Even off the promise the algorithm stops within the same polynomial bound, returning a fixed output on a failed check.

## Measuring successive scores on different trees

Take $`m\ge1`$ publicly specified quadratic sign phases, each followed by a product of one-site unitaries. Here and below $m$ may grow. Use the [rational input and threshold convention](sampling-dense-quadratic-signs-with-few-real-directions.md) with a fixed tie rule and one-site matrices rational up to common normalization. Supply one leaf tree for each score. Assume that across each nonroot edge in its own tree the corresponding rectangular block of quadratic coefficients has real rank at most a fixed $d$. These ranks can be checked by elimination. The initial state comes on a supplied tree, which may be different again.

Immediately before each phase convert from the preceding tree to that phase's tree, even if only the initial sweep is needed. The promise concerns $`E(T,U)`$ of the **true** pre-phase state at each conversion. Assume their sum over the $m$ conversions is at most $`(\epsilon/32)^2`$. Then there is a classical sampler with error at most $`\epsilon`$ in TV in time polynomial in the total description, $r$ and $`1/\epsilon`$ for fixed $d$.

Use $`L=2mn(n-1)`$, $`N=2n-2`$ and

```math
 \alpha=\frac{\epsilon}{64(L+2m+1)},\quad
 \tau=\frac{\alpha}{r},\quad
 \eta=\frac{\epsilon}{8m},\quad
 \rho=\frac{\alpha^2}{16 b N},\quad
 K=\left\lceil\frac{3n+\lceil\log_2(N/\eta)\rceil}{\rho}\right\rceil.
```

We detail the extra step for a branching layout. Fix the approximate network just returned by conversion. Use its normalized computational-basis law throughout learning this sign. Process nonroot vertices in postorder. At a leaf the candidates are its two input values. At an internal vertex take all pairs of representative assignments from the children. A representative is a full string on those leaves, even if its actual probability is zero.

**Transform the exterior.** For the current subtree $V$, draw $K$ fresh full words and discard their bits on $V$. On each exterior replace the inputs of every maximal, already processed, disjoint subtree by the representatives reached by its stored table. Leave unprocessed leaves unchanged. Evaluate all candidates on this same panel of transformed exteriors. Merge candidates with equal vectors of sign responses and retain one of each. Record the resulting deterministic table. At the root simply evaluate the exact sign on each pair of child representatives. By the [sign pattern count](sampling-dense-quadratic-signs-with-few-real-directions.md) for an arbitrary rectangular cut, each nonroot table has at most $`W=(K+1)^{d+2}`$ outputs. Each uses at most $`W^2 K`$ exact sign evaluations. Computing the exterior map requires only earlier tables.

Conditional on these tables before a merge, the exterior transformation is fixed and depends only on exterior bits. For any two strings on $V$, their probability of differing signs against the transformed exterior is measured using the **original marginal** outside $V$. If the probability is above $`\rho`$, they merge with probability at most $`e^{-K\rho}`$. A union bound over the $`4^n`$ possible pairs and the $N$ nodes costs at most $`\eta`$, using conditional probabilities at each node.

On good panels consider an arbitrary original input word. Replace its parts by representative strings in this same postorder. At the current step the change of sign compares the candidate reached inside $V$ to its new representative, with exactly the transformed exterior specified above. For each original inside string $p$, the exceptional set $`A_p`$ of original exteriors has marginal probability at most $`\rho`$. The bound with arbitrary different exceptions for each inside string is essential here.

In fact, write $M$ for the normalized amplitude matrix and $Q$ for the projector onto its column space. Each column $`M_s`$ indexed by exterior $s$ satisfies

```math
 |M_{ps}|^2\le Q_{pp}\lVert M_s\rVert^2,\qquad
 \sum_p\sum_{s\in A_p}|M_{ps}|^2\le \mathrm{tr}(Q)\rho\le b\rho .
```

The last inequality uses the actual network width, by the [correlated marginal estimate](sampling-a-dense-score-on-an-already-correlated-state.md#two-measures-at-one-cut). Summing gives sign error mass at most $`Nb\rho`$. The normalized vector cost is at most $`2\sqrt{Nb\rho}=\alpha/2`$. Multiply the tables into the network, carrying both the old edge index and its representative index, and use the exact terminal sign at the root. Each old bond grows by a factor of at most $W$. The following local unitaries act only on leaf rows. The next postorder conversion starts with these polynomial dimensions and ends with bound $b$ again.

**Time and probability.** Along good draws the actual vector costs of all learned phases are at most $`m\alpha`$ since entering norms are at most two. Allow another $`m\alpha`$ for dyadic approximations of the positive scale factors of the products of unitaries, at relative error at most $`\alpha/2`$ each. Together with the initial scale and all residual tests, the total additive cost is at most $`\epsilon/64`$. The square-root cost is at most $`\epsilon/32`$. This proves the required partial norm bounds by induction. The multiplier tables use only zeros and signs, and local unitaries contribute their individual bit lengths plus common scalar precision to the sum of heights. All random trials are bounded on failed promises as well, since the rank and dimension tests and the residual procedure can return a fixed word on failure.

For a full sample, compute any prefix probability by fixing its leaf rows in the norm contraction. Compare a uniform midpoint rank to cumulative masses in original label order, retaining only the unspent rank at each branch. This takes polynomial time even when a branch is rare. With $j$ random bits this discretizes the law to TV error at most $`2^n 2^{-j}`$ by counting interval endpoints. Use

```math
 j=n+\left\lceil\log_2\!\left(\frac{8(mNK+1)}{\epsilon}\right)\right\rceil
```

for every draw, coupling to exact ranks until first disagreement. The total discretization cost is at most $`\epsilon/8`$, also for the single conversion without scores using just one draw. Bad panels cost at most $`m\eta`$. The remaining measurement error is bounded by twice the vector cost, so their sum is below the claimed tolerance.

Any classical decoder and original polynomial verifier preserve this TV guarantee. For example, a polynomial-time construction of these inputs for arbitrary formulas with the stated promises and verified probability at least inverse-polynomial $p$ on every YES would give an RP algorithm by taking $`\epsilon=p/2`$, using independent repetitions and accepting only after verification. This implication uses no complexity equality. No general source of such inputs or mass has been established.

## Checks on signed amplitudes

Run `python3 -B experiments/converting_between_two_supplied_quantum_state_trees.py --physical`. The [converter and tests](../experiments/converting_between_two_supplied_quantum_state_trees.py) use real rational entries. The verifier replays all 64 completions on each of three [577,080-clause inputs](sampling-a-dense-score-on-an-already-correlated-state.md#original-verifier-and-failed-controls). A marked output is read by XOR of the low and high six-bit groups and 34. The three files accept just 35, both 28 and 35, and nothing.

**Geometry.** For Bell pairs the Schmidt rank on a cluster is two to the number of split pairs. At 16 sites take the balanced natural order with values 1 and 8 exchanged. Use pair order $`(0,1,4,5,2,3,6,7)`$ on the new balanced tree and exchange site values 3 and 4. Both layouts have peak four. The intersection $`\{0,2,4,8\}`$ of their first halves reaches rank 16, the product. The checker counts 30 mixed vertices and 45 projected cuts in total. At 32, 64 and 128 sites the corresponding counts are 50 and 81, 86 and 149, 154 and 281. Each time the peak is 16. Going by a layout that separates even and odd labels costs rank $`2^{n/2}`$ with a flat spectrum. These are enumerations of the route and ranks, using the Bell spectra to price each cut. The checker also compares the exact block contraction on 15 changes of arbitrary signed, noncanonical cores to dense evaluation before and after each change.

**Full factors.** On six pairs negate the double-one component of the first pair. The supplied and requested layouts are

```math
 \begin{aligned}
 T&=(((0,6),((2,3),(4,5))),((1,7),((8,9),(10,11)))),\\[0pt]
 U&=(((2,4),((0,1),(6,7))),((3,5),((8,9),(10,11)))).
 \end{aligned}
```

The converter does not see the pairing. With $`\tau=2^{-20}`$, 19 regroupings and 30 projections peak at raw bond 64 before local projection and stored bond 16 afterward. Every amplitude agrees exactly. Apply the dense square with negative sign only on the all-zero word and then Hadamards. A single all-zero exterior per cut suffices by inspection on this particular sign. The learned tables reproduce the independent width-two OR cores entry for entry. All 4,096 output probabilities agree with the direct integer transform and yield masses $`121/1024,121/512,0`$. Eight midpoint draws agree with their exact cumulative intervals. The pair formula in the [path control](changing-the-wire-order-between-compressed-dense-scores.md#labelled-tests) still computes this law cheaply.

**A real truncation.** Set $`q=1/4096`$ and take two normalized pairs proportional to $`|00\rangle-q|11\rangle`$ and $`|00\rangle+q|11\rangle`$. Convert between $`(0,(1,(2,3)))`$ and $`(2,(3,(0,1)))`$. Both endpoint ranks are at most two. The initial six projections at $`\tau=2^{-18}`$ remove no rank. At the first new join $`\{1,3\}`$ the true smallest singular value is $`q^2/(1+q^2)`$. This projection removes one direction and sets the amplitude at label 15 to zero. The next changes can give it nonzero amplitude again. An initial check expecting exact amplitudes after the input sweep and a permanent zero after that join failed. Keeping the rank can change the rounded basis slightly, and subsequent projections act on different cuts. Across eight alternating conversions the 72 projection calls discard 16 directions. The final measured law after the same sign and Hadamards differs from direct evaluation by less than $`1.2\cdot10^{-10}`$ in TV. Both positive files have true mass about 0.062439 and the negative file has zero.

**Why the exterior is processed.** Take three input bits $`x,y,z`$ in state $`|11+\rangle`$. Convert $`(x,(z,y))`$ to $`((x,y),z)`$. Use positive sign exactly for $`x+y+xy-3z\gt0`$, negative on ties. Use both supported words in every panel. At $x$, the unchanged exterior has $`y=1`$, so both choices merge with representative zero. A test at $y$ using the original $`x=1`$ would merge both choices as well. Evaluating at the two representatives then gives constant negative sign. With the correct $`x=0`$ representative, the two values of $y$ instead separate on $`z=0`$, preserving the relative sign on the two supported words. A Hadamard at $z$ gives label 7 instead of 3, taking $x$ as the low bit. With the same extra XOR by 6 before the verifier fold, the correct tables pass with probabilities $`1,1,0`$ and the unchanged exteriors give three zeros. This deterministic relabelling uses the known accepted word. The comparison tests the sibling dependency, and direct evaluation on two supported words suffices on this input.
