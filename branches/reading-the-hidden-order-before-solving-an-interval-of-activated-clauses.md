# Reading the hidden order before solving an interval of activated clauses

December 14, 2026. Family 947. Use the [single-map promise](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) at `7d533d184`. The sole inputs are the mixed quadratic coefficient rows and their physical dimension. The [new reader](../experiments/ordering_old_bits_of_the_affinely_mixed_cubic_relation.py) recovers the first two-bit plane and every subsequent linear coordinate **in order**. It requires no reference equations or guessed input signs. The remaining six basis choices give a polynomial search for a common zero whenever the activated cubics admit the window decomposition below at logarithmic width. Without this last promise the test can decline. It verifies any returned word against the input.

## Which step needs recovery

Grant the [previous chart](../experiments/recovering_the_activated_cubic_system_from_one_hidden_map.py) at `f7ab6ef3f`, including its layer matrices and the representative of the surviving center slice. It exposes one arbitrary basis for the old bits. Its affine pruning leaves every old assignment in the comparison below. The [older order algorithm](recovering-an-order-before-logarithmically-many-mixed-affine-tests.md) uses a different ordered guard with a fresh variable per nonlinear row. The growing excess in polar dimension here violates that hypothesis.

For the search after a successful change of basis, grant Zabih, [AAAI 1990, Theorems 3.3 and 4.1](https://cdn.aaai.org/AAAI/1990/AAAI90-007.pdf#page=2), on bandwidth and induced width, and Dechter, [UAI 1996, Theorem 1.1](https://cse.sc.edu/~mgv/csce582sp20/Dechter_UAI96_bucket-elimination.pdf#page=1), on generation from a directional extension. Our elementary implementation uses an already ordered binary constraint list. Finding the coordinates of the list under the input transformation is the additional operation.

For that operation grant the [extended-affine and polynomial isomorphism comparisons](recovering-the-activated-cubic-system-from-one-hidden-map.md#comparison-before-using-the-affine-data). I also checked triangular maps, TTM, TTS, invariant oil subspaces, hidden flags and later tensor isomorphism comparisons. In Ding, Schmidt and Yin, [International Journal of Information Security 2006, Propositions 1 and 2](https://archive.ymsc.tsinghua.edu.cn/pacm_download/672/12603-dingjt-j1.pdf#page=4), grant the displayed block shape and the dual coordinate span after the oil subspace is identified. Even given the corresponding old subspaces in this problem, the individual later factors can mix within them. Our extra input is internal to the public map. Every intermediate pair output is linked by its own equation to a specific wedge of old factors. I found no theorem in the searches or corrections that supplied this identification and the ordered lines for the full family. Priority remains open.

## Use the duals of the first equations

Work on the recovered center slice. Write $`x_i`$ for the linear parts of the old coordinates there and $`X_m=\langle x_1,\ldots,x_m\rangle`$. Let $`f_j`$ be the public basis of the first layer of pair equations, with polars $`B_j`$. In hidden coordinates the layer spans the equations for every pair $`i\lt k\lt n`$. Let $`d_j`$ be the public right inverse directions for the first layer. They preserve the center, anchor and old bits. Their changes to the list of first-layer equations are the unit vectors in matching order. For each second-layer polar $Q$ form

```math
 T_Q=\sum_j B_j\otimes Q(d_j,-).
```

The [implementation](../experiments/ordering_old_bits_of_the_affinely_mixed_cubic_relation.py#L15) stores the covectors in the basis indexed by $`B_j`$. Their values are unchanged by adding an arbitrary direction in the kernel of the first layer that preserves the fixed forms. Indeed the old bits and the first pair outputs determine every factor of each residual polar. Changing the basis of the pair equations multiplies the list of their polars by the same invertible matrix and changes the dual directions by its inverse on the right. These cancel in the displayed sum.

Compute the sum in the hidden basis for the proof. A pair equation ending at $n$ gives zero. For the triple $`i\lt j\lt k`$, the residual polar is the wedge of the pair output $`y_{ij}`$ with $`x_k`$. Its only nonzero contribution in this basis is $`(x_i\wedge x_j)\otimes x_k`$. Earlier pair or anchor equations contribute zero. The projected second layer is an invertible combination modulo the earlier equations. Consequently we have recovered the space

```math
 Z_n=\mathop{\mathrm{span}}\nolimits\{(x_i\wedge x_j)\otimes x_k : i\lt j\lt k\le n\}.
```

The full span matters. A basis of triple equations with identifiable individual outputs is unnecessary.

## Descend to the plane

Suppose $`X_m`$ is known with $`3\le m\le n`$. Intersect $`Z_n`$ with the condition that the last factor lie in $`X_m`$. In the displayed coordinates this is exactly $`Z_m`$ because the basis tensors are independent. Collect every contraction on the last factor to get the first support

```math
 A_m=\bigwedge^2 X_{m-1}.
```

Every pair in that prefix occurs with last factor $`x_m`$. The support of these alternating forms, computed by ordinary contractions, is exactly $`X_{m-1}`$ since its dimension is at least two. The simultaneous right partner satisfies

```math
 \{v\in X_m:A_m\otimes v\subseteq Z_m\}=\langle x_m\rangle .
```

In fact the pair ending at $`m-1`$ and starting at one has no other permitted last factor. These subspace tests are linear even though the original coordinates are unknown. The resulting line has a unique nonzero point over the binary field. Repeating through $`m=3`$ recovers all promised coordinates. This step also explains why merely recognizing the full right partner and projecting it out could lose information. Without identification of the pair space with the old wedges, adding $`x_n`$ to $`x_{n-1}`$ preserves the triangular product span with abstract pair labels. The actual first support rules out that change by giving the prefix itself.

The first plane has a real ambiguity. In a presentation with the single active corner $000$ on the first triple, replace $`x_1`$ by $`x_1+x_2`$ in the hidden Boolean coordinates. Add $`x_2`$ to $`y_{12}`$, add $`y_{2j}`$ to $`y_{1j}`$ for $`j\gt2`$, add $`y_{2k}`$ to $`z_{12k}`$, and add $`z_{2jk}`$ to $`z_{1jk}`$ for $`2\lt j\lt k`$. Keep the other coordinates. This is invertible. The pair for the first two bits is unchanged as an equation by Boolean squaring. The new triple starting with that pair differs by a pair equation. The other affected equations are sums of old rows and the corner readout is unchanged. Thus the **full** public row span permits a change of the first line. Swapping the first two coordinates gives another generator of the plane group.

## Recognize and solve the windows

For each of the six orders of an ordered basis of the plane, append the recovered later lines. Re-express the cubic activation span $W$ by interpolation through weight three. Translation of an old bit simply changes the sign convention for its corners. No translation search is required.

For each consecutive interval $I$ of length $w$, solve the linear system setting every monomial coefficient outside $I$ to zero. This gives $`W_I`$, the subspace of equations in $W$ depending only on those positions. Accept this order exactly when

```math
 W=\sum_I W_I .
```

The condition holds if every activated clause fits its own interval of that size in the true order. It can be tested without seeing those clauses. If a choice passes, the conjunction of all the local basis equations has exactly the projected solutions. Scan left to right, adding the next bit and checking every window ending there. Two surviving prefixes with the same last $`w-1`$ bits have the same possible continuations. Keep one actual prefix per state. At the end use the previous chart to lift any survivor and test every physical row. An empty table proves absence on this promise. If no order passes, report `OPEN`.

The work before the scan is polynomial in the explicit input by linear algebra on polynomially many entries. The scan uses $`2^w`$ times a polynomial, including storing and restoring the prefixes. This gives deterministic polynomial time at $`w=O(\log n)`$. The line result alone makes no bound on $w$.

## Recover the triple supports even without a width bound

[The signed reader](../experiments/listing_the_active_triples_on_an_affinely_mixed_binary_map.py) at `73ad68cd6` uses only the physical list. For each of the six choices mark every triple whose cubic coefficient is nonzero on at least one row of $W$. In the true basis, with the origins of the bits still unknown, these are exactly the triples used by some active clause. Each generating indicator has its own triple as its unique term of degree three. Flipping an input bit preserves this highest monomial.

For each marked triple test all eight indicators for membership in $W$. Keep every passing one and accept the presentation only if the retained list spans $W$. This costs polynomial time. At least the true basis passes. In that basis the recovered signs may include extra corners implied by the span. They give the same set of solutions, on the same underlying graph. Every passing presentation gives an equivalent test in its own coordinates and the prior section lifts every satisfying assignment. This argument needs no claim that every passing presentation extends to the full affine map on the physical bits.

On the comparison below the reader recovered two passing lists for each NO and four for each YES. It checked every projected assignment and every successful lift. The true basis had exactly $n$ marked triples at each size. For example at seven bits it retained fourteen forbidden corners on the NO input and thirteen on YES, although each writer activated thirteen rows.

The physical list can fail to identify the original choice of signs even with the old basis fixed. In the four-bit numbering below consider activated indices $`\{0,4,8\}`$ and $`\{0,8,12\}`$. The first two corner indicators in the first list sum to the same two-bit indicator as numbers eight and twelve, so

```math
 L_{12}=L_0+L_4+L_8 .
```

Keep coordinates other than the slack unchanged. For the second presentation set $`w'_4=w_{12}`$, $`w'_{12}=w_4+w_0+w_8`$ and preserve the other slack coordinates. This invertible change carries the new row four to the old row twelve and the new row twelve to the sum of old rows zero, four and eight. Thus even the identical physical list can be generated in both ways by appropriate output mixing. The checker verifies the row identities and retains four corners in the full presentation.

## A comparison with every affine candidate surviving

Use zero-based mask numbering as in the [prior replay](recovering-the-activated-cubic-system-from-one-hidden-map.md#what-changes-in-the-witness-test). On four bits activate

```math
 \{h,7,24,13,22,20,18,11,26,2\},\qquad h\in\{21,17\}.
```

The [checker](../experiments/check_hidden_interval_activations_without_linear_pruning.py) exhausts sixteen points and verifies rank ten modulo all affine functions for each choice. Changing one literal changes an empty answer to exactly the old integer eleven. For every further bit choose one clause on that bit and its two predecessors. Forbid the two predecessor values in the unique continuation together with the opposite of the intended new value. Use the same appended clauses on both sides. The unique continuation now forces the new bit on the feasible side. In any affine combination of clauses the highest new index used would contribute a unique cubic monomial, so none of the new rows can participate. Thus the earlier affine test retains all $`2^n`$ candidates for both inputs.

At `bc38d549c` the mixed lists had identical indexed polars within each pair. Both sides used the same affine coordinate change under seed 473. Each affine test with cap eight declined. No orientation passed width three. Width four proved absence on one side and returned a checked word on the other.

| Old bits | Public equations | Prior basis passes width four | Recovered positions in hidden bit masks |
| ---: | ---: | --- | --- |
| 4 | 58 | yes | 1, 3, 4, 8 |
| 5 | 127 | no | 1, 3, 4, 8, 16 |
| 6 | 238 | no | 2, 3, 4, 8, 16, 32 |
| 7 | 401 | no | 3, 1, 4, 8, 16, 32, 64 |

The seven-bit basis before the test was 32, 72, 40, 9, 98, 79, 24. On the first-plane control only two choices of six admitted width three. Four input scramblings first passed after 2, 3, 2 and 1 trials. The separated single corner on positions one, three and five declined at width three. All four sizes passed the equality-of-spans test for the shear.

The [Lean file](../lean/LastFactorOfTriangularPolarTensor.lean) at `625cd933a` proves `shorten`, `firstSupport`, `recoverLast` and `dualChange`. These check triangular support in coordinates and entrywise cancellation for inverse matrices. Lean 4.19.0, Mathlib `c44e0c8ee`, trust zero, warnings as errors. All four declare only `propext`, `Classical.choice` and `Quot.sound`. The identification from the public layer, the algorithm and its costs use the arguments here. The tool changes acquisition on these hidden instances. Arbitrary cubic witnesses and the main conditional and unconditional goals remain open.
