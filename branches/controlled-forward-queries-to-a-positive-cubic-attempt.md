# Controlled forward queries to a positive cubic attempt

The [positive attempt test](forward-cubic-attempts-with-a-common-positive-rejection.md) still costs $`\Theta(\sqrt{k}/p)`$ queries with **coherent control and a fixed first-column phase**. This is a worst-case query bound. The tester must work for every unitary completion. Other columns can be complex. The tester can keep private quantum memory and use arbitrary known operations. It has no oracle inverse, conjugate, transpose or circuit description.

Write $`q=2^d`$ with $d$ odd, $`N=q^2`$ and $`D=q^3`$. Keep the same width conditions $`q\ge2^{38}k`$ and $`q\ge128\sqrt k/p`$, with $`k\ge8`$ and $`0\lt p\le1`$. For $`x=(a,h)\in\mathbb F_q^2`$, let $`y_x=(a,h,ah(a+h)+1)`$, and fix $`R=(0,0,e)`$ with $`e\ne0,1`$. For a hidden uniform $s$-subset $A$ of the inputs, used throughout, the column relative to the bypass is exactly

```math
 U|0\rangle=\sqrt{1-p}\,|R\rangle+\sqrt p\,|v_A\rangle,\qquad
 |v_A\rangle=\frac1{\sqrt s}\sum_{x\in A}|y_x\rangle .
```

Grant the tester knowledge of the herald rate and both possible sizes. The two support sizes are $k$ and $`L=2^{\lfloor3d/2\rfloor}`$. Equal coordinates in any of the three directions $`a,h,a+h`$ count as close. For two independent successful draws, the probability of being close is at least $`1/k`$ on the small side. Condition the large side on probability at most $`2^{-24}/k`$. [The conditioning costs less than one thousandth](forward-cubic-attempts-with-a-common-positive-rejection.md#hard-laws-on-the-original-chart), and measuring ordinary attempts already gives the upper bound. The high and low prices of the squared Schmidt tails on the two ensembles are unchanged.

## The observable phase

A query followed by copying its basis word on bypass or making a second query on the active arm gives a control $X$ expectation of

```math
 (1-p)^{3/2}+p^{3/2}/\sqrt s .
```

Indeed the two branches are the diagonal embedding of the first column and its tensor square. A uniform global oracle phase would kill this expectation. [Tang and Wright, v2 Theorem 1.1](https://arxiv.org/pdf/2508.00055v2#page=3) and [Goldin, v1 Section 4](https://arxiv.org/pdf/2611.04573v1#page=26) address phase averaging. Goldin’s [Theorem 6.9](https://arxiv.org/pdf/2611.04573v1#page=43) and [Isogai, Yoshida and Murao, v2 Theorem 3.3](https://arxiv.org/pdf/2609.38403v2#page=17) use uncontrolled forward queries. [Wang, Carolan and Childs, v1 Theorem 1.1](https://arxiv.org/pdf/2610.05389v1#page=2) already identifies the inverse-square cost of distinguishing a single known small rotation under forward access. These preprints inform the comparisons. The lower bound below does not need a query simulation theorem.

## Isolating the column

Purify the computation, including its decision, with $t$ available query slots. Pad unused slots by coherent bypass. Each unknown use acts on a fixed query register after known routing. Choose the following random completion once.

* The span of the $N$ graph words and $R$ has dimension $`N+1`$. Complete the specified column inside this span by $N$ orthonormal columns, in any fixed way given $A$.
* Put these columns and the $`D-N-1`$ other basis words into the $`D-1`$ nonblank input positions by a uniform permutation. Give each nonblank input its own independent uniform unit phase. The first column never receives a phase.

Call the $N$ positions mapped into the specified span hidden. Temporarily replace their columns by zero. The resulting computation is a contraction. In the full circuit, expansion in nonblank phases uses nonnegative powers. Averaging the final density keeps only equal exponent vectors. The contribution with no hidden position used is exactly the truncated density, so the difference after averaging is positive.

Before query $i$, each surviving monomial uses at most $`i-1`$ distinct nonblank inputs. Its coefficient depends on the permutation only through the images of those inputs. This holds inductively since a nonblank use multiplies by its phase, and a blank use or bypass adds no permutation dependence. In the averaged squared norm lost at query $i$, the same phase orthogonality applies. A previously used position is safe. Any fresh position is hidden with conditional probability at most $`N/(D-i)`$ given the images in this monomial. Sum the squared active input components, bounded by one on average. Thus deleting these columns changes any averaged event probability by at most

```math
 tN/(D-t).
 \qquad (1)
```

This argument concerns the unnormalized joint state. A decision conditioned on a rare branch would require its original probability as well.

## Expanding by successful insertions

Fix the permutation and the remaining phases. All surviving nonblank columns are independent of $A$ and orthogonal to both the herald and the rejection words. Multiply just the successful term of the first column by a formal $z$. The final truncated vector is

```math
 F(z,v)=\sum_{j=0}^t z^j B_j v^{\otimes j}.
```

The linear maps $`B_j`$ are independent of $s$. They include $`\sqrt p`$ at every insertion and all rejection amplitudes. Two useful bounds are

```math
 \|B_j\|\le1,\qquad
 \sum_j\|B_j v^{\otimes j}\|^2\le1
 \quad(\|v\|=1).
 \qquad (2)
```

For the first bound give the circuit $t$ additional label registers in an arbitrary joint state and a pointer initially zero. On the insertion part of an active blank, move the next label into the query register, clear the consumed register and advance the pointer. Leave it unchanged on all other terms. On the subspace with consumed registers clear, this is a contraction. Different insertion and rejection outputs are orthogonal, the nonblank outputs lie outside both, and bypass has an orthogonal control. Within the insertion output the pointer determines the old pointer. The two blank branches have squared coefficients summing to one. At final pointer $j$ the map is $`B_j`$ on the first $j$ inputs tensored with identity on the unused registers. This also proves the second inequality on product inputs. Equivalently the second is Parseval on $`|z|=1`$. The pointer is used only to bound the maps. No pointer is measured in the actual oracle model, where $`z=1`$.

On $`|z|=2`$ each query has norm at most $`\sqrt{1+3p}`$. Coefficient extraction on this circle gives

```math
 \left\|F(1,v)-\sum_{j=0}^M B_j v^{\otimes j}\right\|
 \le 2^{-M}\exp(3tp/2).
 \qquad (3)
```

Take $`k\ge2^{24}`$, $`t\le\sqrt k/(4096p)`$, $`M=\lfloor\sqrt{k}/256\rfloor`$. Thus $`M\ge16`$, $`M\ge8tp`$, and (3) is below $`0.001`$. Set $`B_j=0`$ above $t$. At this budget the useful truncation length depends on the product of the attempt limit and the herald rate.

## How the same labels can occur at different lengths

For each insertion count $`j\le M`$, number of distinct labels $`\ell\le j`$ and height $`h\le\ell`$, define

```math
\begin{aligned}
 w_{j\ell}(s)&=\left\{\begin{matrix}j\\[0pt]\ell\end{matrix}\right\}\frac{(s)_\ell}{s^j},\\[0pt]
 \beta_{\ell h}(s)&=
 \binom{\ell}{h}\frac{D_h}{\binom Nh}
 \frac{(s-h)_{\ell-h}(N-s)_h}{(N-h)_\ell},\qquad
 D_h=\binom Nh-\binom N{h-1}.
\end{aligned}
```

Here braces denote Stirling numbers of the second kind, parentheses with subscripts denote falling factorials and $`\binom N{-1}=0`$. We use $`M\le s\le N/2`$, including two auxiliary choices below.

Purify the average over $A$ by a uniform label register. There is a common coordinate system on its used directions in which the vector from the sum in (3) is

```math
 Z_s=\sum_{0\le h\le\ell\le j\le M}
 \sqrt{w_{j\ell}(s)\beta_{\ell h}(s)}\,V_{j\ell h}.
 \qquad (4)
```

The vectors $`V_{j\ell h}`$ are independent of $s$, have norm at most one, and are orthogonal across different heights $h$. All changes of basis here act only on the purifying register. In particular, equal heights can interfere even when the insertion counts differ.

To see (4), group tensor tuples by their exact set of distinct labels. For a fixed set the normalized tuple vector is uniform on all surjections, giving an isometry $`Q_{j\ell}`$ on sets. Empty classes contribute zero. Their total occupation weight over subsets of $A$ is $`w_{j\ell}`$. The normalized incidence matrix from $s$-sets to $`\ell`$-sets has entries

```math
 \frac{{\bf1}_{T\subseteq A}}{\sqrt{\binom Ns\binom s\ell}}.
```

Use [Srinivasan, v2 Theorem 1.2](https://arxiv.org/pdf/1001.0280v2#page=3) for orthogonal chains in the Boolean lattice. The up operator from level $i$ multiplies each normalized chain starting at height $h$ by $`\sqrt{(i+1-h)(N-h-i)}`$ into the next level. There are $`D_h`$ chains starting there by dimension differences. Repeated descent divided by $`(s-\ell)!`$ gives the unnormalized inclusion matrix. Its squared singular values are $`\binom{s-h}{\ell-h}\binom{N-\ell-h}{s-\ell}`$ on these chains. Multiplying by $`D_h`$ and dividing by $`\binom Ns\binom s\ell`$ gives exactly $`\beta_{\ell h}`$.

Consequently $`V_{j\ell h}`$ is the normalized sum over the $`D_h`$ chain indices, with their level $`\ell`$ unit vectors mapped by $`B_j Q_{j\ell}`$ and their conjugate indices retained in the environment. The latter basis is common for every $`\ell,j`$ on the same $s$-set register. Identify it across sizes by the starting height and chain index. This proves (4), including relative signs. By (2), the sum over $j$ of squared norms of the respective $j$ parts of (4) is at most one. This auxiliary estimate never equates that sum to $`\|Z_s\|^2`$.

## Two auxiliary supports pay for the cross terms

Use deficits $`r=j-\ell`$ and $`u=\ell-h`$. For each pair $`(r,u)`$, let $`Z_s(r,u)`$ be the corresponding part of (4). Its different $j$ terms are orthogonal by height, so its norm is unchanged if a further register labels $j$. In that further register the **entire** sum has norm at most one by (2).

Set

```math
 A_s=M/\sqrt s,\qquad H_s=\sqrt{2Ms/N}.
```

The coefficient of each $`V_{j\ell h}`$ is at most $`A_s^r H_s^u`$. For $w$, a partition with $r$ identifications has a spanning forest of $r$ pairs and there are at most $`j^{2r}`$ choices. For $`\beta`$, bound the binomial by $`M^u`$ and use $`(N-s)_h\le(N-\ell)_h`$. This first estimate gives

```math
 \|Z_s(r,u)\|\le\sqrt{M+1}\,A_s^r H_s^u .
 \qquad (5)
```

When both deficits are positive, summing (5) costs at most $`\sqrt{M+1}\,A_s H_s/((1-A_s)(1-H_s))`$. Here $`A_s H_s=\sqrt{2M^3/N}`$. With just one positive deficit the factor $`\sqrt{M+1}`$ could lose the desired order. Use two different supports

```math
 a=4M^2,\qquad b=\lfloor N/(16M)\rfloor .
```

At $a$, discard all terms with $`u\ge1`$ in the further register. At $b$, discard those with $`r\ge1`$. By (5) the two discarded norms are bounded respectively by

```math
 \frac{\sqrt{M+1}\,H_a}{(1-A_a)(1-H_a)},
 \qquad
 \frac{\sqrt{M+1}\,A_b}{(1-A_b)(1-H_b)} .
```

Both are below $`0.001`$. Indeed $`A_a=1/2`$, $`H_b\le1/\sqrt8`$, $`H_a=\sqrt{8M^3/N}`$, $`A_b\le\sqrt{32M^3/N}`$, and $`M^2/q\le2^{-54}`$. Each remaining sum has norm at most $`1.001`$. Its different deficit rows are now orthogonal in the further register, since $`j,h`$ specify the remaining deficit. It follows that

```math
 \|Z_a(r,0)\|\le1.001,\qquad
 \|Z_b(0,u)\|\le1.001 .
 \qquad (6)
```

This passage from a bound with contamination to a rescaled orthogonal row is the [finite Hilbert space estimate](../lean/CoherentAuxiliaryRow.lean) `CoherentAuxiliaryRow.charge`, applied after keeping the appropriate $`j,h`$ indices. The underlying real space suffices.

For every $`k\le s\le L`$ the squared coefficient ratios in these two rows obey

```math
\begin{aligned}
 \frac{w_{j\ell}(s)\beta_{\ell\ell}(s)}
      {w_{j\ell}(a)\beta_{\ell\ell}(a)}
    &\le 4(a/s)^r,\\[0pt]
 \frac{w_{jj}(s)\beta_{jh}(s)}
      {w_{jj}(b)\beta_{jh}(b)}
    &\le 4(2s/b)^u .
\end{aligned}
 \qquad (7)
```

Only nonempty classes are needed. In the first row $`(a)_\ell/a^\ell\ge1-M^2/(2a)`$ and $`\beta_{\ell\ell}(a)\ge1-4Ma/N`$ by the product formula. In the second, $`w_{jj}(b)\ge1/2`$, $`(s-h)_u/(b-h)_u\le(2s/b)^u`$ and $`(N-s)_h/(N-b)_h\le2`$, since $`b\le N/(16M)`$ and $`h\le M`$.

By (6) and (7), single positive deficits cost in total at most

```math
 2.002\left(
 \frac{\sqrt{a/s}}{1-\sqrt{a/s}}+
 \frac{\sqrt{2s/b}}{1-\sqrt{2s/b}}
 \right)\lt0.018 .
```

In fact $`\sqrt{a/s}\le1/128`$ and $`\sqrt{2s/b}\le\sqrt{64M/\sqrt q}\le 1/1400`$. The mixed cost from (5) is below $`0.001`$. Finally $`Z_*=\sum_j V_{jjj}`$ has norm at most $`2.002`$ by (6) and the same lower estimates at $a$. Replacing $`Z_s(0,0)`$ by $`Z_*`$ costs at most

```math
 \|Z_*\|\left(\frac{M^2}{2s}+\frac{4Ms}{N}\right)\lt0.001
```

by orthogonality and the elementary product bounds. Thus the true vector after deleting the hidden columns is within $`0.022`$ of a common vector for the two supports, including (3). The common vector may depend on the surviving completion, whose law is identical on both sides.

The two resulting vectors have norms at most one. Any observable event on the tester differs in probability by at most twice their mutual vector distance, hence by less than $`0.088`$. Bound (1) is below $`0.001`$ per side. Adding back the hidden columns and the conditioning on spread still leaves a gap below $`1/3`$. This rules out bounded error $`1/3`$ on every required completion.

For $`8\le k\lt2^{24}`$, take $`t\le2^{-24}\sqrt k/p`$. Then $`tp\le2^{-12}`$. Extract coefficients on $`|z|=32`$ instead. Discarding every positive degree costs at most $`\exp(1023tp/2)/31\lt0.037`$ in norm per side. The constant term is common, so the same decision comparison applies. Together these bounds give the claimed worst-case order.

## Controls at fixed phase

[The signed replay](../experiments/controlled_positive_attempts_across_all_insertion_counts.py) uses the physical nine-bit chart. At $`p=1/8`$, supports of size two and five give the bypass expectations $`0.849737553`$ and $`0.838251789`$. At $`p=1/36`$ they give $`0.961897681`$ and $`0.960694472`$.

On a separate invariant six-word restriction, all $`120`$ permutations for each of two supports give exact phase-count expansions through three slots. Summing the original squared norms over every monomial gives one. The two average surviving masses are $`0.570712677`$ and $`0.568273064`$. On the full $`512`$-word register and a control, the computation after deleting hidden columns matches the aligned chain decomposition on $`420`$ inputs across eight size and query settings to norm below $`10^{-11}`$. At three calls and support size three the coherent squared norm is $`0.8265215389`$, while separate insertion counts give $`0.8264906362`$.

At $`d=4097`$, $`k=2^{26}`$, $`p=8194^{-2}`$, the analytical bound applies through $`134283272`$ controlled calls. Upward-rounded rational factors verify $`2244`$ comparisons in (7), including the residual factors at empty classes. No circuit at that size was run. Lean checks the row estimate only. This settles an access comparison on prepared laws. Producing them from an unannotated instance remains a separate task.
