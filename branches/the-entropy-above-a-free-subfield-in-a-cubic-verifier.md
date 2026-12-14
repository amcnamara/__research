# The entropy above a free subfield in a cubic verifier

[A public collision statistic](detecting-cubic-information-cost-from-visible-collisions.md) charges the same hidden records by relative entropy. A rank drop tests the union of the three line directions without recovering the field coordinates.

When the verifier erases the subfield of half the input width, a product state can supply that many bits of entropy at no cost. Each further bit costs **three** units of summed squared Schmidt and message tails divided by retention, to leading order. This improves the coefficient two from the [arbitrary erasure estimate](what-a-cubic-verifier-can-still-charge-after-erasure.md) and is sharp at every intermediate entropy fraction. The argument keeps the actual filter.

## Geometry after erasing the subfield

Let $`d\ge3`$ be odd, $`q=2^d`$, $`b=2d`$, $`F=\mathbb F_{q^2}`$ and $`K=\mathbb F_q`$. Write $`x=a+\omega h`$ with $`\omega`$ a primitive cube root of unity. The relative trace has kernel $K$ and takes $`\omega`$ and $`\omega^2`$ to one. Thus the visible graph in $`K^2\times K`$ is

```math
 S=\{(a,h,Q(a,h)):a,h\in K\},\qquad Q(a,h)=ah(a+h).
```

Use the three directions in the input plane determined by $`a=0`$, $`h=0`$ and $`a=h`$. A line means a coset of one of these directions. The projected output is binary affine along any such line because $Q$ is binary quadratic and vanishes on each direction. There are $q$ graph labels over each line.

Two incidence estimates suffice.

1. Three distinct translates have at most four points in common unless the three input shifts lie on a line. If two input shifts coincide the intersection is empty. Otherwise use the [two polar equations](what-a-cubic-verifier-can-still-charge-after-erasure.md#two-erasures-of-equal-rank) with $`\lambda=1`$ and differences $`u,us`$. When $`s\notin K`$, the [four-solution proof](../lean/CubicFrobeniusPlane.lean) works without any other condition on $`1/u^3`$. When $`s\in K`$, it suffices that $`u^3\notin K`$. The only remaining directions are exactly the three listed above, since cubing permutes $K$ and the three cube roots of unity account for every nonzero root of such a cube.
2. Restrict prefix totals to ones whose inputs lie on a fixed line. Two suffix totals with inputs in different cosets of that direction have at most two common compatible prefix totals. Indeed along the first coordinate direction the difference equation in a line parameter $z$ has linear part $`\beta z^2+\beta^2z`$ where $`\beta\ne0`$ is the difference of the second inputs. This has kernel $`\{0,\beta\}`$. A given input determines at most one compatible prefix total with a fixed suffix. Permuting $`a,h,a+h`$ preserves the graph and covers the other directions. An offset in the decoder changes no count.

The usual [generalized Sidon condition](https://arxiv.org/pdf/1311.2985v1#page=2) fails at three translates with any fixed common-neighbor cap. Every line here supports a full affine graph. We will list pairs of parallel cosets when they carry significant mass at a cut.

## Point lists and line lists

Use exactly the [quotient tape model](what-a-cubic-verifier-can-still-charge-after-erasure.md#the-observed-graph). In particular all transmitted information and herald failures are charged, and private work stays in the comparison matrices. At fixed cut and transcript take $`r=R\,2^{q_j(C_j)}`$. For each permission action use prefix leverage $`\ell_s`$ aggregated by total $s$, and the conditional suffix distribution $`\nu_v`$ by total $v$. Their sums are at most $r$ and one respectively. The prefix projector is fixed before choosing the action. Use $`0\lt\epsilon\lt1`$ and thresholds

```math
 \begin{aligned}
 \eta&=\epsilon^3/(48r^2),& \sigma&=\epsilon^3/(64r^3),\\[0pt]
 \xi&=\epsilon^2/(72r^2),& \rho&=\eta\epsilon^2/(144r^2).
 \end{aligned}
```

List prefix points above $`\rho`$ and suffix points above $`\sigma`$. Also list lines with aggregate prefix leverage above $`\eta`$ or aggregate suffix frequency above $`\xi`$, in the respective lists. A line contains totals with input on the line, allowing all second outputs. A cut hits if a point hits on either side or **both** sides hit listed lines of the same direction.

The fraction of comparison mass on graph labels missed by this rule is at most $`\epsilon`$. As [before](what-a-cubic-verifier-can-still-charge-after-erasure.md#a-bound-using-several-translates), it suffices to bound the incident weight $`\sum\ell_s\nu_v`$ on missed pairs. Absorb the offset in the incidence indicator $`M_{sv}`$.

**Away from prefix lines.** Restrict $s$ to totals lying in no listed prefix line. Average $`(\sum_s\ell_s M_{sv})^3`$ over unlisted suffix points with weights $`\nu_v`$. In each direction, triples of prefixes lying on one line cost at most $`\eta r^2`$, by requiring even just the first two to be on that line. These terms cover all repetitions too. Every remaining triple costs at most $`4\sigma`$ times its prefix weight by estimate 1. The total is at most $`3\eta r^2+4\sigma r^3=(\epsilon/2)^3`$, giving incident weight at most $`\epsilon/2`$.

**On a listed prefix line.** Let its total leverage be $`l\gt\eta`$. Keep only unlisted prefix points and suffix totals whose line in this direction is unlisted. By Cauchy–Schwarz in the prefix weights, squared incident weight is at most

```math
 l\sum_s\ell_s\left(\sum_v \nu_v M_{sv}\right)^2
 \ \le\ l(l\xi+2\rho).
```

Indeed paired suffix totals in one coset have total pair frequency at most $`\xi`$. Those in different cosets share at most two prefixes by estimate 2. Summing square roots over all listed prefix lines costs at most $`3r\sqrt{\xi+2\rho/\eta}=\epsilon/2`$. Multiple covering only increases this bound.

## The price including the selected information

Use two kinds of records, with a tag distinguishing them.

* If any cut has a simultaneous parallel-line hit, use the first such cut $k$, its transcript $`C_k`$ and permission action $`A_k`$. Write $`U=5q_k(C_k)`$ and $`g=0`$.
* Otherwise use the [two endpoint rule](what-a-cubic-verifier-can-still-charge-after-erasure.md#shared-directions) on the **point** lists, including the empty sides. Record the endpoints $`i,j`$, their two transcripts and only the later action. Write $`U=5q_i(C_i)+3q_j(C_j)`$ and $`g=j-i`$.

Write $P$ for the resulting record. As in the [true incoming message comparison](what-the-quantum-messages-actually-carry-before-a-cubic-filter.md#true-incoming-marginals), summing the prefilter misses and charging the true error once gives

```math
 \mathbb E[g]\le1+\frac{(\sqrt{(m-1)\epsilon}+\sqrt{\Delta+B})^2}{p}.
```

On the first kind of record the retained input coordinates lie in at most $`3r/(\eta\xi)=10368r^5/\epsilon^5`$ possible lines. In each common direction the two listed cosets sum to one coset after the known shift. Each contributes at most $q$ labels.

On the second kind there are at most $`64r_j^3/\epsilon^3`$ listed suffix points. Fix one and use the common prefix projector at $i$. Choose one realization per label. As in the [one-action argument](compressing-cubic-crossings-by-their-actions-on-prefixes.md#forgetting-the-first-action), assign each label to every row reproducing its earlier total under its earlier action. At a fixed row all assigned labels then lie in one affine image of the $g$ gap flags. Indeed one representative later suffix supplies the fixed action through $j$, and the earlier controls are held fixed while back-substituting with free gap flags. The common row weights cost at most $`r_i/\rho_i=6912r_i^5/\epsilon^5`$ times the maximum label count per row. At an empty side use the single empty entry instead.

If the row has $n$ labels, count ordered triples in it with the second label off the first label's three lines and the third distinct from both. Each of the two differences lies in the same space of size at most $`2^g`$. Estimate 1 bounds the number of first labels for those differences. Thus

```math
 n(n-3q)_+(n-2)_+\le4\cdot 2^{2g}.
```

[AlignedCubicTriples.bound](../lean/AlignedCubicTriples.lean) checks this counting step. If $`n\gt8q`$, it gives $`n^3\le16\cdot2^{2g}`$. Hence $`n\le8\cdot 2^{d+g/3}`$ for $`g\le3d`$. For longer gaps the whole graph has just $`2^{2d}`$ labels. Both kinds of records therefore give the retained bound

```math
 \begin{aligned}
 H(Y)&\le d+I(Y;P)+\mathbb E[U]+\log_2(8\cdot6912\cdot64\,R^8/\epsilon^8)\\[0pt]
 &\quad+\tfrac13\left(1+
      \frac{(\sqrt{(m-1)\epsilon}+\sqrt{\Delta+B})^2}{p}\right).
 \end{aligned} \qquad (1)
```

For polynomial $`m,R,1/p`$, take $`\epsilon=p/m`$ when $`m\gt1`$. With $`I(Y;P)+\mathbb E[U]=o(b)`$, rearranging (1) gives

```math
 \Delta+B\ \ge\ 3p\,(H(Y)-d)_+-o(bp).
```

It suffices to check $`(\Delta+B)/p=O(b)`$, since the left side already dominates the target at larger ratios. A one-bit tape has entropy at most one.

## Intermediate entropy on the same visible law

Use $`m=3d`$ open sites with direct binary output and no continuation. Take $`Z_0`$ uniform in superposition on the $q$ inputs with $`h=0`$, a product state. For any nonzero symbol $`e\in K`$ and $`0\le\theta\le1`$, use the pure state

```math
 |Z_0\rangle\left(\sqrt{1-p}\,|e\rangle+
             \sqrt{p(1-\theta)}\,|0\rangle\right)
 +\sqrt{\frac{p\theta}{q(q-1)}}\sum_{a\in K,\ h\ne0}|a,h,Q(a,h)\rangle .
```

Choose $e$ with exactly one bit set, so the entire first term is product. Its squared norm is $`1-p\theta`$, and the two terms are orthogonal. The visible test succeeds with probability $p$, giving

```math
 H(Y)=d+h_2(\theta)+\theta\log_2(q-1),\qquad
 \Delta\le(3d-1)p\theta\quad(R=1).
```

Here $`h_2`$ is binary entropy. This matches the leading lower bound at every fixed mixture fraction. The upper example supplies its state. It needs no hidden cube bits or additional retention.

For a finite separation take $`d=4097`$, $`\theta=1/2`$, $`p=b^{-2}`$. All actions and transcripts are fixed given the cuts. There are at most $`m-1+m(m+1)/2`$ records. The logarithmic term in (1) plus the log of this count is below $`365`$ bits at $`\epsilon=p/m`$. The old leading term $`2(H(Y)-d)`$ is at most $`4099`$. If $`\Delta/p\le4700`$, the last line of (1) is at most $`(1+70^2)/3`$, giving $`H(Y)-d\lt d/2`$, impossible. Thus on the **same retained law** any such open-tape state has $`\Delta/p\gt4700`$, and the example achieves $`\Delta/p\le6145`$.

[The control](../experiments/the_three_cheap_directions_of_a_projected_cubic_tape.py) checks the large comparison by integer arithmetic only. At $`d=3,5`$ it directly tests the field coordinates and all common homogeneous polar fibers. Exactly $`63,1395`$ direction pairs respectively have more than four solutions. Each off-line restriction has two. All cuts were tested on twenty small states. At $`d=5`$, $`p=1/100`$, $`\theta=1/2`$, numerical singular values give $`\Delta/p=5.88286`$ to five decimal places. The finite bound above needs the larger width. Only the discrete triple count and the earlier Frobenius lemma have been checked in Lean.
