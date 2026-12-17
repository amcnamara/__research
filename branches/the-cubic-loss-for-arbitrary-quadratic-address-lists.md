# The cubic loss for arbitrary quadratic address lists

December 17, 2026. BIAS, family 947, r1879.

There is a stronger bound for proving an advantage when even the **number of polar centres** is unlimited. Keep the hypotheses and notation of [the two signed tests](approximating-the-real-pair-with-quadratic-signs.md#from-the-walsh-equations-to-an-address-score), `6c8eb3021`, (2) and its old-cube version. For the real pair, let $p$ be the mean separation indicator of any sampler of the allowed corrected parities on the given print. For the [planted test](when-an-average-address-gain-is-hard-to-certify.md#the-statistic-and-the-charge) take $`p=D,-D`$ or $`D^2`$ for any bounded public score. On the respective whole cube take a certificate

```math
 p-\beta=\sum_i V_i u_i+\sum_j F_j^2+E .
```

Charge $`A_2`$ by the absolute sum of coefficients of binary quadratic signs. Arbitrary affine restrictions on the signs cost no extra, by character expansion. Write $`b=1/2+C_h\sqrt k/m`$ for the simultaneous bound on the pair and $`b=0`$ for the old test. Then on those same examples

```math
 \beta\le b+e^{-an}\left(1+\|E\|_2+\sum_i A_2(u_i)\right)
             +O(n^{-3})\sum_j A_2(F_j)^2 .
 \qquad (1)
```

Here $`a\gt0`$, the norm uses counting measure, and the old size is $`n=\lfloor m/k^3\rfloor`$ at $`c=1`$. Charging the displayed improvement at scale $`\sqrt k/m`$ above $b$, with negligible residual and multiplier terms, now requires square cost at least $`\Omega(n^2/k^{5/2})`$. At a different target excess $`\Delta`$ the corresponding cost is $`\Omega(n^3\Delta)`$ when the other terms are negligible compared with $`\Delta`$. This improves the previous loss $`O(\log^2 n/n^2)`$. It cannot exclude an arbitrary inverse polynomial at polynomial cost. For [few polar centres](when-a-planted-score-uses-many-variants-of-the-same-quadratic.md) use the stronger bound there.

The argument changes only the passage from local positivity to a global inequality. A concentrated part of the coefficient mass can be held constant in that passage. It is the local fraction of mass, rather than the total number of terms, that determines where to do this.

## A weighted estimate

Take a finite pseudometric space with nonnegative **integer** distances $d$ and a symmetric matrix $K$ satisfying

```math
 |K_{ij}|\le C e^{-c_0 d(i,j)},\qquad
 v^\top K v\ge -\xi\|v\|_1^2
 \quad\text{for }v\text{ supported in any ball of radius }N .
```

Assume $`C,c_0\gt0`$ and $`\xi\ge0`$. Then for all $v$,

```math
 v^\top K v\ge-\big(\xi+O_{C,c_0}(N^{-3})\big)\|v\|_1^2 .
 \qquad (2)
```

Use the induced space on the support and normalize $`\mu_i=|v_i|`$ to have sum one. Put $`H=N/8`$. Use closed balls in the **original** distance. For every $i$ collapse each ball $`B(i,r)`$, $`1\le r\le H`$ integral, satisfying

```math
 H\mu(B(i,r))\gt128 r\mu(B(i,H)).
 \qquad (3)
```

Give edges internal to any such ball cost zero. Give every other edge its original length. Use shortest path distance $`d'`$. In particular every selected radius is less than $`H/128`$.

### The lost distance

We have

```math
 d(x,y)\le 2d'(x,y)+H/8 .
 \qquad (4)
```

To see this, take one segment of a path from $x$ up to and including its first vertex at original distance at least $`H/8`$ from $x$. Every collapsed edge on this segment belongs to a selected ball meeting $`B(x,H/8)`$. All such balls lie in $`B(x,H/4)`$, and every one of their reference balls of radius $H$ contains $`B(x,H/4)`$. Choose a disjoint subfamily by decreasing radius, taking a ball if still disjoint. The selected balls in the original family are covered by the threefold enlargements of this subfamily. More precisely each lies entirely in one enlargement, by intersection and radius order. By (3) the disjoint radii have sum at most $`H/128`$, because their masses sum to at most $`\mu(B(x,H/4))`$.

Project each enlargement onto the coordinate $`u\mapsto d(x,u)`$ and enclose its image in the interval about its centre coordinate of radius three times the chosen radius. The total interval length is at most $`6H/128`$. Along the path, any upward jump in the radial coordinate is either paid for or covered by one of these intervals. Every level from zero to the final coordinate must be crossed by an upward jump. Thus the final coordinate is at most the paid length plus $`6H/128`$. Equivalently, on each jump use the radial coordinate less the **union** length of the intervals below it. This function is nondecreasing. Using a sum of interval lengths instead on a downward jump could lose that property. Since the final coordinate is at least $`H/8`$, it is at most twice the paid length. Restart from this final vertex and continue. The last unfinished segment has original displacement less than $`H/8`$. This proves (4) by the triangle inequality.

### Normalizing the weights

Define

```math
 z_i(j)=\sqrt{\mu_j}\max\{0,1-d'(i,j)/(2H)\},
 \qquad w_i=z_i/\|z_i\|_2 .
```

The support at each fixed $j$ lies in $`B(j,N)`$ by (4). Since $`d'\le d`$, we have $`\|z_i\|_2^2\ge \mu(B(i,H))/4`$. The squared distance between two unnormalized vectors is at most $`d'(i,j)^2/(4H^2)`$ by $`\sum_j\mu_j=1`$. Normalizing changes distance by a factor at most $`2/\|z_i\|_2`$ by the reverse triangle inequality. Consequently

```math
  \|w_i-w_j\|_2^2
   \le \frac{4d'(i,j)^2}{H^2\mu(B(i,H))}.
```

If any point at original distance $`r\le H`$ has changed weight vector, then the ball of radius $r$ at $i$ was **not** collapsed. Distance zero cannot give a change. Using the reverse of (3) gives

```math
 \sum_{j:\ d(i,j)=r}\mu_j\|w_i-w_j\|_2^2
   \le 512 r^3/H^3,\qquad 1\le r\le H .
 \qquad (5)
```

Apply local positivity to each vector $`(v_i w_i(j))_i`$, and sum over $j$. The sum of their squared absolute masses is at most one, by the triangle inequality on $`\sum_i\mu_i w_i`$. This tests $`K_{il}\langle w_i,w_l\rangle`$. The cost of removing the extra factor is at most

```math
 \frac12\sum_i\mu_i\sum_l\mu_l |K_{il}|\|w_i-w_l\|_2^2 .
```

Use (5), summability of $`r^3 e^{-c_0r}`$, and the trivial squared bound four for $`r\gt H`$. This proves (2).

For (1), take the [product matrix of quadratic signs](approximating-the-real-pair-with-quadratic-signs.md#why-nearby-quadratic-signs-have-a-common-positive-matrix) at each proposed address and the polar rank distance after its affine pullback. There $`N=\Theta(n)`$, $`\xi=e^{-\Omega(n)}`$, and the decay estimate is uniform. For unlimited lists, one can retain the earlier sampling step exactly. On $`n^4`$ independent terms sampled with replacement by absolute coefficients, with signs retained and mass normalized to one, (2) applies and the diagonal correction is just $`n^{-4}`$. The address mixture preserves the bound. The linear estimates on $p$, the actual violations and $E$ are unchanged.

## What cannot follow just from these hypotheses

For comparison, [Blekherman and Shu, Theorems 2 and 25](https://arxiv.org/pdf/2010.11311#page=3) already obtain $`(\sec(\pi/g)-1)/g`$ for a conical distance with chordal girth $g$ in their graph class. [Shu, version 1, Theorem 3.1](https://arxiv.org/pdf/2107.11436v1#page=5) also treats thickened graphs. Those questions allow a completion at unspecified entries and compare restrictions to specified submatrices. Here all entries are fixed, the test is against an absolute coefficient budget and the local submatrices are metric balls. The cubic scale on cycles suggested checking the effect of the additional sparse positivity in [the signed-list result](charging-a-quadratic-square-with-changing-address-labels.md).

Take an integer $`r\ge8`$, a cycle of $`m_0=4r+4`$ vertices with adjacency matrix $A$, and $`D_0=r^3`$ distinct copies at every vertex. Set

```math
 c_r=\frac1{2(r+1)^2},\qquad
 W=I-(1+c_r)A/2,\qquad K=(I+W\otimes J_{D_0})/2 ,
```

where $`J_{D_0}`$ is the all-ones matrix. Use twice cycle distance plus two for a change of copy label. This is a polar rank metric on $`O(r)`$ variables. Walk twice through $`2r+2`$ disjoint pair products, toggling one per step so a half-cycle complements every pair. To each phase add a product of one extra bit with the linear form specified by the copy label on further bits. A changed label contributes rank two independently of the cycle.

The entries decay with absolute constants since nonzero entries have distance at most four. At radius $`N=2r`$ each ball projects inside a path of at most $`2r+1`$ vertices. The least eigenvalue of $W$ on such a path is at least $`1-(1+c_r)\cos(\pi/(2r+2))\ge0`$, using the sine eigenvectors and $`1-\cos t\ge 2t^2/\pi^2`$ on this interval. Thus there is exact ball positivity.

Even **every** principal submatrix on at most $`2(r+1)^2`$ indices is positive semidefinite. Indeed $`W\succeq-c_r I`$, and summing a vector supported on $s$ indices over the copies has squared norm at most $s$ times its squared norm. Yet for the uniform vector of absolute sum one the value is

```math
                         \frac{D_0^{-1}-c_r}{2m_0}=-\Theta(r^{-3}).
```

This establishes the sharp order under the stated kernel assumptions plus that sparse test. It does **not** give a negative square of this size for the actual signed functional. All the copies of a vertex in this example lie in a single rank-two ball. The stronger bound for an unlimited set of labels at few centres rules out precisely this example for the actual functional.

## Checks

[Lean 4.19](../lean/FlatteningDensePolarBalls.lean) at `c4985eb65` checked the inequality for each increasing jump against the covering intervals and the shell estimate (5), with trust zero and the standard axioms. The jump lemma is used only on increasing jumps. The path union and the normalization argument above are separate.

[The integer and numerical checks](../experiments/charging_the_dense_subsets_of_a_quadratic_address_list.py) at `d54ffc2d1` tested nonuniform weights on 8,193 successive polar forms. The threshold chose 255 balls and collapsed 96 elementary edges. All 160 tested comparisons passed after normalizing the coefficient weights to total mass one. A draft comparing unnormalized shell mass failed. The cycle trial checked the path minors exactly through $`r=256`$, and the literal ranks at $`r=8,16`$. The uniform value times $`r^3`$ was about $`-0.06129`$ at the last size, using the displayed formula rather than materializing its full matrix. A signed archive reproduced the output.

An unrestricted reader may still produce or verify the two genuine assignments without a certificate of the specified form. Neither direction of the class comparison follows.
