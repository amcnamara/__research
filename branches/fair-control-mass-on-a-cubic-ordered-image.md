# Fair control mass on a cubic ordered image

Let $m$ flags be generated in reverse order from independent fair bits by $`x_i=z_i g_i(x_{\gt i})`$, where each $`g_i`$ is a binary affine form. Decode the whole word affinely. A success must pass the supplied tests and land in

```math
 S=\{(x,x^3): x\in\mathbb F_{2^b}\}.
```

Write $p$ for success probability and $a$ for the largest probability of success **at any one label**. Both use the original tape measure before conditioning. A bound on $a/p$ only concerns $`p\gt0`$. The tests may include logarithmically many affine conditions. The estimates even allow arbitrary further deletions.

The [distinct image obstruction](short-moves-between-all-accepted-ordered-outputs.md) counts outputs. Here we bound mass using the short binary dependencies of the decoder. In particular there are explicit full-rank decoders with exponentially many lifts per output in the free model for which **every** ordered guard list fails to put appreciable dispersed mass on the graph. A second bound allows repeated columns in separate groups. The general case of arbitrary interacting private lifts stays open.

## A list outside a small loss

For an affine decoder $`c+Hx`$ and integer $`r\ge1`$ write

```math
 L(m,r)=\sum_{j=0}^{r-1}\binom mj+2\sum_{j=1}^{2r}\binom mj,
 \qquad
 K(H,r)=\#\{u:Hu=0,\ |u|\le 2r\}.
```

Here $`|u|`$ is Hamming weight. Binomial coefficients beyond $m$ vanish. Put $K$ equal to this kernel count or any smaller certified bound on the number of different successful **physical prefixes** with one fixed suffix and one label at the cuts below. In particular a bound on the number of successful whole words per label suffices.

All but at most $`mK2^{-r}`$ success probability lies on a list of at most $`L(m,r)`$ labels. Thus

```math
 p\le L(m,r)a + mK2^{-r}. \qquad (1)
```

Include on the list every valid label decoded from a word of weight below $r$. Also include both ends of every pair of distinct graph points with difference equal to the sum of at most $`2r`$ columns. Each nonzero difference has at most one unordered graph pair. Indeed with first difference $`u\ne 0`$ the second difference $`u x^2+u^2 x+u^3`$ has at most two preimages, paired by adding $u$. This gives the list size bound.

For every remaining success scan from the **first** flag, against the generation direction. Stop at the first cut where the prefix has exactly $r$ true guards. Such a cut exists because fewer true guards would give a word of weight below $r$. Fix the cut and the suffix tape. The physical suffix is determined. All surviving prefixes here have weight at most $r$, so their outputs must be identical by the second list rule. Differences from any one representative are distinct kernel words of weight at most $`2r`$ after zero extension.

Each such physical prefix has conditional probability exactly $`2^{-r}`$ before final filtering. Precisely its $r$ enabled controls are prescribed. Sum over the prefixes, average over suffix tapes and sum over cuts. This last sum pays the factor $m$. The cut need not be predictable from the suffix.

A list can depend on a fixed reorientation of the tape. Complementing control $`z_i`$ replaces the corresponding physical flag by $`x_i+g_i`$ in the new coordinates. Simultaneous changes are triangular affine bijections and preserve the fair law after transforming guards, tests and decoder. One can use any resulting bound in (1).

## Interleaving many private lifts

Partition the control positions into $d$ nonempty groups, with sizes $`m_i`$. Freeze every control outside group $i$. Each frozen position is now zero or its whole affine permission, so descending substitution leaves ordered affine guards in the group and an **effective** affine decoder. The original columns at the group positions alone may give a wrong answer.

For each group use any slice list bound $`L_i`$ with discarded conditional mass $`\epsilon_i`$ averaged over the outside assignments. For example take $`L_i=L(m_i,r_i)`$ and $`\epsilon_i=m_i K_i2^{-r_i}`$ with $`K_i`$ a uniform short-kernel bound for those effective maps. A small image of size $`L_i`$ needs no deletion. Then

```math
 p\le\sum_i\epsilon_i+\left(a\prod_i L_i\right)^{1/d}. \qquad (2)
```

Delete the failed parts for all groups. For a label $y$ let $`f_y`$ be its remaining tape probability. Let $`q_{i,y}`$ be the fraction of outside tapes with at least one remaining extension to $y$. Each slice list bounds $`\sum_y q_{i,y}\le L_i`$. The projection inequality is

```math
 f_y^{d-1}\le\prod_i q_{i,y}\qquad (f_y\gt0).
```

For a direct proof take a uniform tape from this label fiber. Expand the entropy of each projection omitting one group by the chain rule, in group order. Each retained group's conditional entropy is at least its entropy conditioned on **all** earlier groups. Each group occurs $`d-1`$ times. Comparing with log support sizes and cancelling ambient tape lengths gives the inequality. Now $`f_y^d\le a\prod_i q_{i,y}`$. Raise both sides to the power $`1/d`$, sum by Hölder and restore the deleted mass.

For $`m=\mathrm{poly}(b)`$, suppose $p$ is inverse polynomial or larger and $`a/p\le2^{-\Omega(b)}`$. If every $`K_i`$ is polynomial at $`r_i=C\log_2 b`$ rounded up with $C$ large enough to make the total discarded mass at most $`p/2`$, then

```math
 \log_2(p/a)\le \sum_i\log_2 L_i+d+(d-1)\log_2(1/p)
 =O(d\log^2 b).
```

Consequently $`d=\Omega(b/\log^2 b)`$ is necessary under this hypothesis. In particular, a constant number of injective groups cannot work. For an example with many hidden lifts, take one flag per group at each of $`2b`$ times and let the output at a time be their parity. Allow each permission to depend on all strictly later times. Freezing all other groups gives an invertible triangular decoder on each remaining group. When all flags are free, each output has $`2^{2b(d-1)}`$ lifts. With two groups the whole decoder already has a pair of identical columns at every time.

## A systematic high-nullity example

Take $`2b\le m=\mathrm{poly}(b)`$, $`\ell=\lceil\log_2 m\rceil`$ and $`2r\ell\le 2b`$. Give the columns distinct field elements $t$ in $`\mathbb F_{2^\ell}`$ and use their binary expansions of

```math
 (1,t,\dots,t^{2r-1}).
```

Any at most $`2r`$ columns are independent by the Vandermonde determinant, hence also over the binary field. Retain a basis of rows and add independent unit rows to reach rank $`2b`$. This costs polynomial time by binary elimination and arithmetic in a logarithmic degree extension. The kernel has dimension $`m-2b`$ but $`K(H,r)=1`$. Taking $`r=\lfloor\epsilon b/\ell\rfloor`$ for sufficiently small fixed $`\epsilon\gt0`$ gives $`p\le2^{-\Omega(b/\log m)}`$ whenever $`a/p\le2^{-\gamma b}`$ with fixed $`\gamma\gt0`$. Indeed $`\log_2 L(m,r)\le 2r\ell+O(\log b)`$ and one can take $`2\epsilon\lt\gamma`$.

An invertible row change and permutation of columns give $`[I\ A]`$ with the same bound on short dependencies. A coordinate projection also realizes this effective case. Use the first $`2b`$ flags as output, guarded by the rows of $A$ on the suffix. Complement just these first controls. In the new variables the decoder is $`[I\ A]`$. This gives an example whose raw coordinate projection has many zero columns. It does not certify arbitrary guards for that projection.

## Probability checks

[Fair tapes](../experiments/fair_selector_mass_on_the_cubic_graph.py), [crossing effects](../experiments/check_effective_columns_of_the_fair_cubic_slices.py) and [sparse kernel comparisons](../experiments/short_decoder_dependencies_in_fair_guard_slices.py) passed in the signed `971ff3104` archive.

* A free bit enables one of two pairs of optional bits. One affine parity test makes the four bits one-hot. Decode to one of four field inputs with second coordinate zero, so only input zero works. Give five more flags permission exactly at one designated label. Designating a valid or invalid label yields 32 or one valid **word** out of 35. Either way, each of the four labels gets 128 of 1,024 tapes, so the test passes with probability one half and $`p=a=1/8`$.
* With $`2b`$ free bits and no test, every label, valid or spurious, has mass $`2^{-2b}`$ and $`p=2^{-b}`$. With a common free switch enabling just the $b$ input flags and a constant zero second coordinate, every nonzero input is spurious with mass $`2^{-b-1}`$ while $`p=a=(2^b+1)/2^{b+1}`$. Both checks ran at $`b=3,5,8`$.
* In a three-group test with six times and one parity condition, 131,072 of 262,144 tapes pass. The four correct labels have counts 4,288, 5,088, 4,320 and 5,664. All 28 other passing atoms are printed individually by the checker. The largest successful physical fiber has 72 words, each effective slice at most one per label. Allowing a same-time permission preserves all raw columns yet gives six physical lifts on one slice, effective nullity four and 15,516 total successes. The first instance gave 19,360 successes. An earlier version with one always-free group had 16,384 and all 32 passing atoms equal. The tests also check 150 mixed instances.
* The 64-column field test has initial rank 13 and extended rank 32 with all 2,081 sums of up to two columns distinct. Duplicating each binary basis vector instead gives the same rank with 33 such sums equal to zero. The larger arithmetic check at $`m=65536`$, $`b=4096`$, $`r=64`$ has a 1,333-bit list bound and loss at most $`2^{-48}`$ for the field construction. Thus $`a/p\le2^{-2048}`$ forces $`p\le2^{-47}`$. Only the parameters were evaluated at this size.

The estimates do not charge every false label the same mass. Private lifts can differ arbitrarily. An unresolved case is a dispersed success law with many short dependencies in every effective grouping. A count of false labels alone does not price those tapes. No separation for decision algorithms follows.
