# Fair cubic label entropy at any guard width

Generate flags $`x_j=z_j g_j`$ with independent fair controls $`z_j`$ and binary affine permissions $`g_j`$ on earlier generated flags. Use $`d\ge1`$ layers. No permission reads a flag from the same layer. The decoder is affine over the binary field and may use every flag. Keep any subset of tapes whose labels belong to

```math
 S_b=\{(x,x^3):x\in\mathbb F_{2^b}\}.
```

The final filter may even use hidden tape bits. Write $`p_y`$ for the probability of a retained tape at label $y$ and $`p=\sum_y p_y`$. All logs are binary.

For either pair of constants

```math
 (a,C)=(1/2,3/2)\quad\text{or}\quad (\log(4/3),4/3),
```

the following bound holds with **no limit on the number of flags**.

```math
 \sum_y p_y^{1-a/d}\le C. \qquad (1)
```

For $`p\gt0`$ put $`D=\log(1/p)`$ and let $Y$ have the retained law $`p_y/p`$. Write $U$ for the uniform law on the graph. Then

```math
 \begin{aligned}
 a H(Y)&\le (d-a)D+d\log C,\\[0pt]
 1-\mathrm{TV}(Y,U)&\le C\, 2^{-ab/d}p^{a/d-1}.
 \end{aligned} \qquad (2)
```

For the first bound, apply Jensen to $`2^{(a/d)\log(1/\Pr[Y=y])}`$ under $Y$. For the second, bound each overlapping mass $`\min(p_y/p,2^{-b})`$ by the weighted geometric mean with exponent $`1-a/d`$ on the first argument. The first choice gives $`H(Y)\le(2d-1)D+d\log(9/4)`$. The second gives the sharper near-total result.

Thus inverse-polynomial success with conditional law a fixed distance below one from uniform requires $`d=\Omega(b/\log b)`$. With success tending to one and distance tending to zero, $`d\ge(1-o(1))b`$. The same entropy obstruction applies if only a bound on the largest conditional atom is supplied, since $`H(Y)\ge-\log\max_y\Pr[Y=y]`$. It controls samplers wider than the [greedy rank argument](how-many-ordered-flags-can-spread-mass-over-the-cubic-graph.md). The zero label is still an immediate witness, and a quadratic decoder on free bits gives the whole uniform graph.

## A whole layer of fresh controls

Fix all the controls outside any one layer. Every flag before this layer is now fixed. In the layer, each flag is either zero or its own fresh control. Every subsequent flag is zero or its full affine guard since its control is frozen. Thus the unfiltered label is uniform on an affine translate of dimension $r$ depending on the outside tape. Neither independent original columns nor a common translate is needed. Freezing later **flags** in place of their controls would fail to account for the changed permissions.

Let $N$ be the number of graph points in the translate, and $`v_y`$ the probability of retention at $y$ on this slice, using all its layer tapes as denominator. Each $`v_y\le2^{-r}`$. There is at most one unordered pair of graph points for each nonzero difference. Indeed a first-coordinate difference $`u\ne0`$ makes the second difference $`u x^2+u^2 x+u^3`$, whose two possible roots differ by $u$. Consequently

```math
 N(N-1)\le2(2^r-1),\qquad 4N^2\le9\cdot2^r.
```

For the second inequality, combine the first with $`(N-3)(N-6)\ge0`$ except at four and five points. Those cases require at least eight and sixteen ambient points respectively. The resulting slice charge is

```math
 \sum_y v_y^{1-a}\le N2^{-r(1-a)}\le C. \qquad (3)
```

For $`a=1/2`$ this is the square bound. For $`a=\log(4/3)`$ and $`N\le2`$ use $`N\le 2^r`$ too, giving $`N^a\le2^a=4/3`$. At $`N\ge3`$ use $`r\ge2`$ and the square bound to get $`(3/2)2^{r(a-1/2)}\le4/3`$. Equality in both occurs on a plane with three valid points.

## Pricing the same label across different layers

The [earlier sliced list](fair-control-mass-on-a-cubic-ordered-image.md#interleaving-many-private-lifts) priced a uniform list length and a discarded fraction per slice. Here a slice can be very long and have no short-kernel guarantee. Its loss in individual probability in (3) pays for that length.

We use the mixed-norm inequality of Blei type, as in [Bayart, Pellegrino and Seoane-Sepúlveda, Remark 2.2](https://arxiv.org/pdf/1310.2834#page=4) with $`m=d`$, $`k=d-1`$, $`q=1/(1-a)`$ and the limit $`s\downarrow1`$ for $`d\ge2`$. In finite dimensions that limit is continuous. One may equalize the numbers of controls per layer by unused bits. For clarity here is the full indicator argument, also covering one layer.

For a fixed label of positive probability let $Z$ be uniform on its retained tapes. Subscripts $i$ and $`-i`$ refer to a layer and to all others respectively. Let $`m_i`$ count its controls, $`v_i(w)`$ denote the slice probability of this label at outside tape $w$, and set

```math
 A_{i,y}=\mathbb E_{\text{uniform }w}\, v_i(w)^{1-a}
        =p_y\,\mathbb E_Z\,v_i(Z_{-i})^{-a}.
```

The second equality weights by the exact number of retained extensions. Its expectation has no zero-probability denominators. Jensen gives

```math
 \log A_{i,y}\ge\log p_y+a\left(m_i-H(Z_i\mid Z_{-i})\right),
```

because each conditional fiber of $Z$ is uniform. The sum of the conditional entropies is at most $`H(Z)=\sum_i m_i+\log p_y`$ by the chain rule and conditioning. Hence

```math
 p_y^{1-a/d}\le\prod_i A_{i,y}^{1/d}.
```

Sum over labels and apply Hölder. Every factor has $`\sum_y A_{i,y}\le C`$ by (3), proving (1). No independence after retention was assumed. The same proof works for any partition of controls on which the decoder is affine in each open group with all other controls fixed.

## Exact depth for total sampling

When $`p=1`$ every open-layer image is entirely on the graph. A plane contains a repeated nonzero difference, so each image has at most two points. In the preceding proof, $`v_i(Z_{-i})\ge1/2`$ and hence $`m_i-H(Z_i\mid Z_{-i})\le1`$. Summing gives $`\log(1/p_y)\le d`$ at every attained label. Full support therefore costs at least $b$ layers.

The size cost in the total case is at least $`2^b-1`$ flags as well. Starting at any tape, reset flags to zero in reverse generation order. Each new word is realizable since zero is always allowed. Each step changing the label uses just one original decoder column, and each column can connect only one unordered pair of graph points. All labels connect to the all-zero flag output. This is the degree-zero case of the [support method](short-moves-between-all-accepted-ordered-outputs.md#connecting-the-image).

A complete binary tree attains both costs. Its root has activity one. At each internal node with activity $h$, generate one flag $`x=z h`$ and pass activities $`h+x`$ and $x$ to the children. They are affine forms on already generated flags. A single leaf is active after $b$ layers. Assign a different graph point to every leaf and XOR the points multiplied by their respective activities. This is affine and uniform on the graph. Only the active path uses its controls, so each label receives exactly $`2^{-b}`$ of all tapes. This construction uses exponentially many flags. The depth bound for inverse-polynomial success does not determine the optimal width or show that a polynomial-length sampler at larger depth exists.

## Checks

[The literal control](../experiments/one_affine_slice_per_guard_layer.py), signed `e2a30258b`, has nine free bits and five further flags with dependent permissions and repeated and zero columns. The fresh free-layer ranks are two and three on sixteen slices each. The dependent-layer ranks are zero, one and three on 128, 128 and 256 slices. Of 16,384 tapes, weights 3,072, 3,072, 1,024 and 1,024 hit the four labels. A tape-dependent filter reduces them to 1,720, 1,749, 576 and 581. The conditional label entropy increases from about 1.81128 to 1.81141 bits. Different retained weights are used throughout the calculation.

The same checker verifies all tapes of 140 ten-bit examples at depths one through five, including one empty retained set. It checks the affine images, fiber sizes and integer slice inequalities exactly and the real powers and entropy with numerical tolerances. It checks equality on the plane and all routing-tree tapes through four layers. It tests every active path on two dead-control fillings through eight layers. The signed archive replay also passed both earlier list suites.

[Lean](../lean/FairLayerSidon.lean), signed `db16b567e`, checks `collision` and `threeQuarters` under the nonzero pair-count premise. The latter verifies that three or more valid points require dimension at least two and fill at most three quarters of the slice. Lean 4.19.0 with `--trust=0 -DwarningAsError=true` reports only `propext` and `Quot.sound` in both declarations. The conditional fiber argument, real powers and tree construction remain mathematical arguments outside these declarations.
