# The nearest globally attainable error mask to a proposed matching

The question is whether a locally sampled error matching can be repaired into **any** parity pattern of a raw source word. The output may have row collisions. On the expanding switched sources, every proposed matching has the same unique nearest attainable mask. This extends the obstruction to recovering the planted matching to a model that permits an arbitrary attainable output.

## Exact distance

Work over the binary field. Let the columns of the incidence matrix $A$ be the sites and its rows the signed clause scopes. For a raw word $x$ and right sides $b$ its error mask is $b+Ax$. Suppose $E=b+Aw$ is a matching, meaning that each site occurs in at most one selected row. Write $`G=\ker A`$. Assume $`|Av|\ge a\,d(v,G)`$ with $`a>4`$. The regular tripartite examples with $`D\ge24`$ have $a=7D/36$ and four gauge shifts. [Source hypotheses and construction](decoding-matching-parity-errors-after-variable-switching.md)

Let $Y$ be any proposed matching, including a choice made from the full input. Choose the minimum-weight representative of $v+G$, of weight $j$. Every row of $Av$ touches its support. At most $j$ such rows belong to $E$, and at most $j$ belong to $Y$. The binary Hamming identity therefore gives

```math
d(Y,E+Av)-d(Y,E)=|Av|-2|(Y\mathbin{\triangle}E)\cap Av|\ \ge\ (a-4)j.
```

In particular $`d(Y,b+\mathop{\mathrm{im}}\nolimits A)=d(Y,E)`$, with equality attained only at the **mask** $E$. Its raw preimages are $w+G$. Even an unrestricted correction of radius $h$ reaches a raw lift only if $`h\ge d(Y,E)`$, and then every accessible lift has $`d(x,w+G)\le(h-d(Y,E))/(a-4)`$. At degree 24 the margin is at least $2j/3$. More generally a trial mask of maximum site load $`\ell`$ gives the margin $`[a-2(1+\ell)]j`$ by the same incidence count. Computing the distance on an unknown input still requires global information.

## A sparse matching draw with exact local marginals

Use the signed high-girth family with $s$ rows and $`k=|E|\ge cs`$. For fixed sufficiently small $`\tau>0`$, the reference law independently seeds rows at rate $`\tau`$, keeps isolated seeds, and thins fairly. The published construction supplies laws on actual matchings which meet a prescribed group of checks and agree with this reference on every set of at most $`d=\lfloor\gamma s\rfloor`$ rows for a fixed $`\gamma>0`$. Thus for each $t$-subset $T$ of $E$ with $`t\le d`$, its inclusion probability is at most $`(\tau/2)^t`$. [Common marginal construction](locally-identical-matching-laws-on-large-parity-sectors.md)

Take $`0<\delta<1`$ fixed and choose $`\tau<\delta`$ with $`\tau s/2\le k/4`$. Any correction within $`\lfloor(1-\delta)k\rfloor`$ reaching the global coset requires $`|Y\cap E|\ge\lceil\delta k\rceil`$. Count the $t$-subsets of this intersection with $`t=\min(d,\lfloor\delta k/2\rfloor)`$. The resulting probability bound is

```math
\frac{\binom{k}{t}}{\binom{\lceil\delta k\rceil}{t}}(\tau/2)^t\ \le\ (\tau/\delta)^t.
```

The binomial ratio is at most $`(2/\delta)^t`$ term by term. The union bound multiplies this probability by at most the number of trials, including adaptive trials whose conditional draw laws satisfy the stated marginal hypothesis. Consequently, with polynomially many trials the chance of reaching *any* attainable error mask is exponentially small. The constants may depend on the chosen saving $`\delta`$. This result prices local matching draws followed by row edits. A method that constructs a signed raw word directly may still pass the original clause verifier.

## Two independent finite controls

The [enumerator](../experiments/check_nearest_liftable_matching_flags.py) quotients the raw words by their actual zero shifts. For the complete $`4\times4\times4`$ tripartite scope with a diagonal plant the exact expansion is $16/3$. All 3,809 proposed matchings and 1,023 nonzero shifts obey the distance inequality, for 3,896,607 comparisons and a minimum strict advantage of 12 rows. This small graph checks the distance identity independently of the high-girth construction.

On the five-by-five cyclic Latin square with diagonal plant, take the two disjoint rows $(0,2,2)$ and $(1,0,1)$. This trial lies seven edits from the plant and only two from the global coset. The nearest mask has weight four. Exhaustion covers all 8,192 distinct attainable masks. In the growing Latin construction a supplied full coset draw of sufficiently low weight can already lift to a passing raw word. The ability to sample such a draw and the ability to match small-set marginals are distinct assumptions. [Latin control and its native threshold](all-parity-check-relaxations-for-switched-matching-errors.md)
