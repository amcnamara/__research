# One affine guard per bit with logarithmically many readouts

Given the order, $m$ flags, $E$ guard dependencies and $k$ binary affine tests, there is a randomized search using
$`O((1+m+E)4^k)`$ small-field operations after parsing the input. It never returns a wrong word. On a feasible instance one trial returns a word with probability at least $`3/4`$. The number of bits per field element is logarithmic in $`2+m`$. The same construction shows why checking equality of two separately chosen labels by a fixed ordered tester costs at least the logarithm of the alphabet size.

This changes the cost of the [acyclic moment algorithm](readout-frontier.md#r1-affine-guards-on-a-directed-acyclic-graph). That algorithm gives a deterministic basis of all requested moments with an exponent depending on $k$. Here we evaluate the responses to particular readouts. We can also test an explicitly supplied sum of products, as below. We do not output the entire moment space or a proof of infeasibility on a miss.

## Interpolating all readout values

All data bits are binary. Read $`x_i`$ as a flag with permission to be zero in every situation. A one requires its guard to be true. Include unconditional bits using the constant guard one. The requirements and readouts are

```math
 g_i=a_i+\sum_{j\gt i}A_{ij}x_j,\qquad
 x_i=1\ \Longrightarrow\ g_i=1,\qquad
 \sum_i B_i x_i=t\in\mathbb F_2^k .
```

Every word respecting the guards can be obtained by setting independent control bits $`z_i`$ and computing $`x_i=z_i g_i`$ from last to first. Many control words may give the same flags.

Use the group algebra of $`\mathbb F_2^k`$ over a characteristic-two field with independent indeterminates $`T_i`$. Its basis has $`X^u X^v=X^{u+v}`$ and $`X^0=1`$. Process the flags from **first to last**, opposite to ordinary evaluation. Form

```math
 Y_i=X^{B_i}\prod_{j\lt i:A_{ji}=1}R_j,\qquad
 R_i=(1-T_i)+T_iY_i,\qquad P=\prod_{i:a_i=1}R_i .
```

Every $`Y_i`$ and $`R_i`$ squares to one. Indeed the basis elements square to one and in this commutative algebra the square of a sum is the sum of the squares. In particular, the products for two affected guards can share earlier factors freely.

Every subset product of the first $i$ responses $R$ is multilinear in the indeterminates. For induction consider a product containing the last response. Expand it into the terms with coefficients $`1-T_i`$ and $`T_i`$. In the latter term, the indices in the earlier product toggle by symmetric difference with the predecessors in $`Y_i`$, because repeated factors cancel in pairs. Both coefficients of this interpolation therefore use earlier subset products only. This proves the assertion even for reconverging paths of arbitrary depth.

At the Boolean specialization $`T=z`$, simplify $P$ by removing the largest index first. At step $i$ its outstanding exponent is $`g_i`$ on the choices already made. It sends $`x_i B_i`$ to the output and toggles the exponents of its predecessors by $`x_i`$. Hence

```math
 P(z)=X^{\sum_i B_i x_i(z)} .
```

A multilinear polynomial is determined by its Boolean evaluations, by interpolation in one variable at a time. Thus the coefficient of $`X^t`$ in $P$ is exactly

```math
 \sum_{z:\ \sum_i B_i x_i(z)=t}
    \prod_{i:z_i=1}T_i \prod_{i:z_i=0}(1-T_i).
```

It is nonzero as a polynomial exactly when a desired word exists. An even number of controls giving that word causes no formal cancellation. Specializing all controls to fair Boolean bits instead can require exponential time. For example, require the first bit of a chain to be one, each bit requiring its successor, the last unrestricted. Only the all-ones control reaches the target.

## A checked witness

Take a field of size $q$ the first power of two at least $`\max(2,4m)`$. Enumerating monic binary irreducibles by trial division is polynomial in $`m+1`$. Use independent uniform $`T_i`$ via fair bits. A nonzero multilinear coefficient of degree at most $m$ vanishes with probability at most $`m/q`$. For the elementary root bound, write a nonconstant polynomial as $`T_i A+B`$ with $`A\ne0`$. Losing $A$ costs at most $`(\deg P-1)/q`$ by induction on the scalar polynomial degree. Otherwise at most one value of $`T_i`$ is bad. Zero variables are immediate.

Suppose the desired coefficient is nonzero in the evaluated state. Start with $P$ and walk in descending index order. The state consists of the direct output from the chosen suffix multiplied by exactly the remaining responses enabled by that suffix. A disabled flag takes zero. At an enabled flag multiply by $`R_i`$ again to remove it. If the target coefficient remains nonzero, set the flag to zero. Otherwise multiply the new state by $`Y_i`$ and set the flag to one. The latter coefficient must be nonzero since the original one interpolates the two possibilities. In either case the invariant holds for the next step. The final state is the target basis element. Check the actual word against every original row.

The [implementation](../experiments/one_guard_readouts_by_binary_group_products.py) uses naive convolution on $`2^k`$ entries. The forward calculation uses one product per incidence and at most one further product per flag. The descent takes at most two more per flag. Storage beyond input and index lists is $`O((1+m)2^k)`$ field elements. A miss is inconclusive for the caller. Repeating independently gives one-sided decision error at most $`4^{-s}`$ after $s$ trials. To list all attainable outputs with joint error at most $`\delta`$, take $`4^s\ge 2^k/\delta`$ and reuse each forward evaluation.

One may also sum, over the binary field, an explicit list of products of up to $k$ affine truth indicators and require this sum to be one. Use the **same** indeterminates and the same guards for every product. Sum the desired coefficients in the field before testing. The resulting multilinear polynomial evaluates at each Boolean control to the value of the given test, hence the same root bound applies. In the descent maintain a separate state per product and choose according to the sum of its requested coefficients. Enabled status is shared across the list. This costs a factor at most the length of the list for one requested Boolean answer.

## Double guards and a total language

The [shared-direction cover](shared-directions-in-the-tails-of-ordered-flags.md#what-happens-at-logarithmic-rank) finds a space of dimension at most $r$ hitting each pair of independent guard tails in time $`3^{O(r)}`$ times a polynomial. Reduce constants and parallel forms first. [Branch on the values of a basis](../experiments/branch_readouts_on_shared_guard_directions.py), adding at most $r$ readouts. On every double guard this fixes one guard or their sum. In the latter case, equal guards leave just one requirement and unequal guards forbid activation. Every valid word lands in exactly one branch. Run the one-guard search in all branches until success. The time is $`2^{O(k+r)}`$ times a polynomial in the input length. Error is still at most one quarter since one fixed feasible branch suffices.

For any fixed constant cap times the logarithm of the padded input length on $`k+r`$, reject malformed inputs and instances over the cap, including failure to find the required cover. This gives a total language in $`\mathrm{RP}`$ unconditionally. Under the external premise $`\mathrm P=\mathrm{BQP}`$ it is in $`\mathrm P`$, since classical randomized polynomial time with this error is within bounded-error quantum polynomial time. It also has deterministic polynomial witness recovery under that premise. Fix a suffix in reverse order, asking whether zero leaves a feasible prefix and using one otherwise. Check guards and readouts already fixed and substitute the fixed values into earlier guards and tests. No new readouts are necessary. Projection of the old cover hits every remaining independent pair, as independence of the projected pair makes the projection injective on its plane. Preserve the input length bound by padding, or keep the old positions as disabled unused flags. This argument does not assume a deterministic simulation of arbitrary search with a promise.

## The cost of comparing labels

Suppose two independent exterior choices $`u,v`$ feed a fixed ordered tester through the constants alone,

```math
 a=a^L(u)+a^R(v),\qquad t=t^L(u)+t^R(v).
```

Absorb any fixed offsets into one side. This allows arbitrary separate encodings, arbitrary internal tester depth, and affine coupling to either side throughout its guards and tests. Keep $`A,B`$ fixed. Work over the rational function field of the common indeterminates. Define

```math
 p_u=X^{t^L(u)}\prod_i R_i^{a_i^L(u)},\qquad
 q_v=X^{t^R(v)}\prod_i R_i^{a_i^R(v)} .
```

The coefficient of $`X^0`$ in $`p_u q_v`$ is the ordinary dot product of their $`2^k`$ coordinates. By the square and interpolation identities, that entry is nonzero precisely when some tester extension accepts the pair. Thus there exists a matrix of rank at most $`2^k`$ having exactly the acceptance support. This argument concerns formal entries, with no numerical-error loss.

If equality on $n$ labels is required, this matrix must be diagonal with nonzero diagonal. Consequently $`k\ge\lceil\log_2 n\rceil`$. Direct tests on binary label codes attain it. The same lower bound holds for triangular acceptance with every diagonal entry present. Simultaneous agreement of $d$ independent labels on each side costs at least $`\lceil d\log_2 n\rceil`$ by using the tuple as a label. The bound concerns a tester entered after fixing separate choices. It leaves open interleaving the choice mechanisms with arbitrary changes to their guards.

## Choosing one vertex per color

Take $`c\ge2`$ nonempty color classes of sizes $`n_i`$, and require a compatible pair for every two colors. First try one odd readout per color with each selected flag forbidding odd parity of later conflicts, including its own color. Within the last color a second-last selected bit would see exactly one later conflict. Thus the last color has one selected vertex. With two colors the final selected bit of the first color must be compatible with that singleton, although additional first-color bits can survive. With three singleton colors, let the first vertex conflict with each of the two others, which are mutually compatible. All three flags pass and there is no valid choice. Giving one separate guard per later conflict instead can use arbitrarily many guards per flag.

The [copy construction](readout-frontier.md#r6-actual-refutations-can-require-linear-degree-in-the-readout-count) uses once-oriented private pairs for all conflicts, including within-color conflicts. With one copy per incident edge and one for an isolated vertex, the equality chains cost $`\sum_v\max(0,\deg(v)-1)`$ readouts in addition to the color tests. Its unrestricted lower bounds allow linearly many tests.

A cheaper exact encoding gives every color pair an ordered list of allowed edges. A selected edge requires even parity of the later selected edges of its own list. Require odd parity on the list. The last-two argument now forces exactly one, and an empty list is rejected. For each color equate the chosen endpoint labels across its lists by binary code, against one reference occurrence. Every bit has at most one guard. The number of readouts is

```math
 \binom c2+(c-2)\sum_{i=1}^c\lceil\log_2 n_i\rceil .
```

The construction is polynomial in the explicit input length. Consistency makes the chosen edges exactly a colorful clique, and each clique gives one word. With three colors, fix both other endpoints and let the two lists touching the first color choose that label independently on complete edges. A separate tester for their consistency already incurs the logarithmic lower bound. This explains why the label cost survives in this representation.

A general decision-preserving encoding using only a function of $c$ tests on ordered single guards, constructible in fixed-parameter time, would give a randomized fixed-parameter algorithm with one-sided error for ordinary clique. Indeed take $c$ copies of the graph and allow edges only between distinct adjacent original vertices. The current binary-label encoding gives a polynomial clock for each fixed number of colors with an exponent depending on the number of colors. Neither observation rules out a different encoding unconditionally.

## Checks

[Direct verification](../experiments/check_ordered_selector_interpolation.py) compared every response coefficient on 600 random systems of up to eight bits and 64 settings of a shared predecessor. Of 2,424 attainable targets in the random systems, 2,114 survived the single fixed evaluations over the field of size 16 and every one yielded a verified word. Those small field tests deliberately include sizes below the algorithmic precision. A 192-bit chain distinguishes an all-zero evaluation from nonzero activity, and a dense 192-bit instance returned a word of weight three. All 4,096 dot products agreed, including a four-label equality. Two-color parity had 192 surplus words at side three. The six-readout edge construction gave exact counts on all 4,096 three-color graphs with two vertices per color, of which 2,397 admitted a choice. The branch partition agreed on every word of 64 small double systems. On the [198-bit towers](shared-directions-in-the-tails-of-ordered-flags.md) it produced a 49-one word on the intact input and no hit on the broken input. The earlier deterministic check establishes the latter negative.

[Lean](../lean/OrderedGuardInterpolation.lean) verifies the square, removal and weighted shared-predecessor step in a commutative ring. It takes the earlier multiplicative subset response and interpolation identity as hypotheses. The induction, rank argument and algorithmic claims above are separate. Lean 4.19 at trust zero reported only `propext` and `Quot.sound`.
