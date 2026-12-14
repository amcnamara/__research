# Resampling only successful tapes on the cubic graph

Use $m$ binary flags in written order. Generate them backwards by
$`x_i=z_i g_i(x_{\gt i})`$, with independent fair controls $`z_i`$ and affine permissions. Decode all flags affinely to $`2b`$ bits. Keep any set of tapes of probability $`p\gt0`$ whose labels lie on

```math
 S_b=\{(u,u^3):u\in\mathbb F_{2^b}\}.
```

Write $Y$ for the label of a uniform retained tape and $`D=\log(1/p)`$. Logs are binary. There is no limit on depth. Hidden lifts and arbitrary final filters, including filters on the controls, are allowed.

Suppose $m$ is at most polynomial in $b$, $p$ is at least inverse polynomial, and $`\liminf H(Y)/b\ge\alpha\gt0`$. Then

```math
 \liminf_{b\to\infty}\frac{mD\log\log b}{b^2\log b}\ \ge\ \frac{\alpha^2}{8}. \qquad (1)
```

In particular this applies with $`\alpha=1`$ when the retained output approaches uniform on the graph in total variation. Indeed couple to uniform with mismatch probability equal to the distance. One binary mismatch indicator and the true label on mismatches suffice to restore the uniform sample. The same conclusion with a smaller $`\alpha`$ follows from a linear lower bound on conditional min-entropy.

* At inverse-polynomial success the size is at least $`\Omega(b^2/\log\log b)`$.
* At success bounded below by a positive constant it is at least $`\Omega(b^2\log b/\log\log b)`$.
* When $`p\to1`$, use $`D\sim(1-p)/\ln 2`$ along the nonzero losses. In particular for $`1-p\le b^{-c}`$ with fixed $`c\gt0`$, the lower bound becomes $`\Omega(b^{2+c}\log b/\log\log b)`$. Negligible rejection rules out every polynomial length.

At total success [the earlier connectivity bound](fair-cubic-label-entropy-at-any-guard-width.md#exact-depth-for-total-sampling) already gives at least $`2^{H(Y)}-1`$ flags. Here we pay for failures without assuming a small support of spurious outputs. We have no matching construction for positive failure. Outside these flag rules a quadratic map of free bits produces the exact uniform law. The zero label gives a trivial individual witness.

## A sweep with the right marginals

Partition the controls into $q$ consecutive blocks, starting at the beginning of the written order. Draw $A$ uniformly from retained tapes. For each block in order, redraw just that block from its conditional law on retained tapes given the others, using fresh randomness. This is the systematic Gibbs sampler, used as a coupling. Computing these conditionals need not be efficient. Each hybrid tape is again uniform on the retained tapes. Let $B$ be the last tape. At step $i$ the unchanged coordinates are exactly $`(B_{\lt i},A_{\gt i})`$.

Write $Z$ for a uniform retained tape and $`Z_{-i}`$ for all blocks except $i$. Every pair of endpoint tapes determines its path. Moreover

```math
 \begin{aligned}
 H(B\mid A)&=\sum_i H(B_i\mid A,B_{\lt i})=\sum_i H(Z_i\mid Z_{-i}),\\[0pt]
 I(A;B)&=H(Z)-\sum_i H(Z_i\mid Z_{-i})\le(q-1)D. \qquad (2)
 \end{aligned}
```

Indeed the fresh draw depends only on the unchanged coordinates. For the inequality, $`H(Z)=m-D`$ and $`H(Z_i\mid Z_{-i})\ge m_i-D`$ for block lengths $`m_i`$. The difference on the second line is [dual total correlation, as defined by Austin](https://arxiv.org/pdf/1809.10272#page=1). Even a single even-parity filter on otherwise free bits attains the bound for every partition into nonempty blocks. The output could be constant on that example.

An independent retained template does not work in this proof. Consider the complete depth-three routing tree from the [total case](fair-cubic-label-entropy-at-any-guard-width.md#exact-depth-for-total-sampling), with its first leaf changed to one spurious value. A left-to-right single-control sweep between two independently retained tapes meets an invalid intermediate on 1,280 of 12,544 pairs. The conditional redraw uses precisely the other 11,264 pairs, with their own weights. It preserves all 112 original successful tapes at every step.

## Counting changes with a fixed final tape

Fix the final template $B$. Immediately before changing block $i$, all earlier controls have their final values. Substitute just these frozen controls. An earlier flag is zero or its affine guard, so this gives one effective affine decoder on the remaining **physical flags**. Its columns depend on the frozen prefix and are independent of the suffix. At a transition the suffix controls are the same before and after. Thus the suffix flags are identical too, and the offset and the entire suffix contribution cancel in the label difference.

If the block has $`m_i`$ controls, its effective columns therefore give at most $`2^{m_i}-1`$ nonzero differences, common to all paths ending at this template. Each such difference connects at most one unordered pair on the graph. A first-coordinate difference $`v\ne0`$ leaves a quadratic with two possible first coordinates of the form $`u,u+v`$.

All paths for this template end at the same label. Their union is connected. More explicitly, for each label other than the terminal one, choose its **last occurrence over the paths**. Its next label has a strictly later last appearance. The associated differences must be distinct, since assigning the same unordered pair in opposite directions would force each last appearance to be later than the other. Therefore, for blocks of size at most $L$, (2) gives

```math
 H(Y)\le I(A;B)+H(Y\mid B)
       \le(q-1)D+\log(1+q(2^L-1)). \qquad (3)
```

This finite bound works at every success probability. With $`L=1`$ it recovers exact connectivity at $`p=1`$. A constant fraction of $b$ in each block already gives a quadratic lower bound on $`mD`$ at linear entropy and polynomial length. One can also group by ranks of the effective columns when certifying the number of differences at a template.

## Paying less than a full block

For (1) we need a longer block. Choose fixed $`0\lt\lambda\lt\theta\lt1/2`$ and $`0\lt\beta\lt1-\lambda/\theta`$. Set

```math
 L=\left\lfloor\lambda b\frac{\log b}{\log\log b}\right\rfloor,
 \qquad q=\left\lceil m/L\right\rceil,
 \qquad \epsilon=2^{-b^\beta}.
```

Use blocks of length $L$ and one possibly shorter last block. For each block and each fixed earlier control prefix, there is a set $V$ of size at most $`2^{o(b)}`$ and a linear subspace $W$ of dimension less than $`2\theta b`$ such that the block's contribution to the effective decoder on a graph hit belongs to $`V+W`$ except on a fraction at most $`\epsilon`$ of all fair block tapes. **The same sets work at every fixed suffix**. The identities of the exceptional tapes can depend on that suffix.

Here is why the uniformity holds. Once the later suffix controls are fixed, the block is an ordered system with modified guard constants, and the suffix adds a constant to its label. Apply the [greedy physical settings argument](how-many-ordered-flags-can-spread-mass-over-the-cubic-graph.md#cost-of-all-earlier-settings) with the fixed effective columns of this block. Retain the first independent columns of the current matrix, bound the high-weight event among their physical flags by freezing all skipped controls, then substitute **every** low-weight physical setting and restore the skipped controls. A setting only changes constants and deletes the chosen columns. The sequence of retained index sets, thresholds and residual column span is therefore independent of all guard and output constants. Let $V$ consist of the contributions of all enumerated sparse settings to these original effective columns, including settings that turn out infeasible. Let $W$ be the span of the undeleted columns at the rank cutoff. The earlier bounds give uniformly $`\log |V|=o(b)`$ and loss at most $`\epsilon`$ for sufficiently large $b$. This uses the setting count before counting graph labels. Just knowing a small output list for each suffix would not establish the claim.

Under an unconditioned fair tape the probability of a graph hit outside the stated cover is at most $`\epsilon`$ by averaging first over suffixes and then prefixes. Each endpoint of each transition is marginally a uniform retained tape. Consequently the probability $e$ of any uncovered transition endpoint in the sweep is bounded by

```math
 e\le 2q\epsilon/p.
```

This is a bound before fixing $B$. Conditioning on a particular final template could change every block's distribution.

For each template keep the paths on which all endpoints are covered. The transition difference now belongs to $`V+V+W`$ for that block and prefix. There are at most $`2^{2\theta b+o(b)}`$ such differences per block. Every surviving path still ends at the same label, so the conditional list of starts on these paths has size at most $`1+q2^{2\theta b+o(b)}`$. Spend one bit on whether the path was covered, and $b$ bits on an uncovered label. Thus

```math
 H(Y)\le(q-1)D+1+\log\left(1+q2^{2\theta b+o(b)}\right)+eb.
```

With the stated polynomial bounds, $`e=o(1)`$ and $`\log q=o(b)`$. Since $`q-1\le m/L`$, the liminf in (1) is at least $`\lambda(\alpha-2\theta)`$ whenever $`2\theta\lt\alpha`$. Take $`\theta=\alpha/4`$ and let $`\lambda`$ approach it from below. This proves (1). It leaves open polynomial length with constant or inverse-polynomial success.

## Checks

[Exact sweep](../experiments/sweeping_the_successful_cubic_tapes.py), signed `a85b02790`, builds the tree at depth three and replaces zero leaves, one leaf or both leaves of a subtree by the same invalid point. Every original leaf has sixteen tapes. It checks endpoint probabilities and every intermediate marginal with rational arithmetic. On one bad leaf the information is about 0.235926 bits against allowance 1.155870 at block length one. The actual difference disagrees with the bare decoder column 9,344 times over the clean path steps with changed labels. The frozen affine decoder gives every difference correctly. With the whole subtree changed, 1,024 of 9,216 independent endpoint pairs encounter a failure at unit blocks. The eight-bit parity filter attains seven, three and one bits of information with block lengths one, two and four.

A further 64 eight-bit runs use small prescribed physical sparsity thresholds to exercise charging on both ends. Eleven retain all paths and 53 have both types. The tester compares the lost mass with twice the unconditioned heavy graph-hit probability summed over blocks and divided by success. It verifies the per-template difference set directly, including last-occurrence injectivity, and checks the entropy bounds to numerical tolerance. The thresholds in these small runs are a control on the accounting. The asymptotic loss estimate uses the prior proof. Both earlier signed suites also passed in the clean archive.

[Lean](../lean/CubicTemplatePaths.lean), signed `fb2d5de3e`, proves `starts` for supplied last occurrences, paths to a common terminal label and uniqueness of unordered differences on the label type. It counts all starts by one plus the size of the difference set. The clean build used Lean 4.19.0, Mathlib `c44e0c8e` and `--trust=0 -DwarningAsError=true`. Its axiom report contains `propext`, `Classical.choice` and `Quot.sound`. The coupling, entropy and block arguments are outside that declaration.
