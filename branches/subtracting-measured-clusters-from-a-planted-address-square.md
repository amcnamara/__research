# Subtracting measured clusters from a planted address square

December 17, 2026. BIAS, family 947, r1879.

For the genuine two-word and planted comparisons of [the unrestricted list bound](the-cubic-loss-for-arbitrary-quadratic-address-lists.md), replace the last loss in (1) by

```math
                     O\left(\frac{\log^{13} n}{n^4}\right)
                       \sum_j A_2(F_j)^2 .
 \qquad (1)
```

The list size in each square is arbitrary. With the same lifted family, the identity being tested is

```math
 p-\beta=E+\sum_i V_i u_i+\sum_j F_j^2
```

on the whole respective cube. Here $`V_i`$ are the actual clause violations and $`A_2`$ charges the absolute coefficients of binary quadratic signs with arbitrary affine restrictions. On the printed pair, $p$ is the mean separation of any distribution on the allowed corrected parities chosen on that print and $`b=1/2+C_h\sqrt{k}/m`$. On the old cube use [the planted score](when-an-average-address-gain-is-hard-to-certify.md#the-statistic-and-the-charge) $`p=D,-D`$ or $`D^2`$, with $`b=0`$. This includes scores using the whole generation of the compiled observations. We bound $`\beta-b`$ by (1) plus the inherited $`e^{-an}(1+\|E\|_2+\sum_i A_2(u_i))`$, with $`a\gt0`$ and counting norm.

Thus at $`c=1`$, $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$, the cost of the squares for an excess $`\Delta`$ is at least $`\Omega(n^4\Delta/\log^{13} n)`$ if the other terms contribute $`o(\Delta)`$. For example an excess at scale $`\sqrt{k}/m`$ above the simultaneous upper needs $`\Omega(n^3/k^{31/2})`$. This still leaves arbitrary polynomial cost open. An algorithm that directly verifies both true words need supply no identity at all.

We combine two features of this particular signed law. A few heavily weighted groups can be removed by measuring common signed permutations. What remains has small **operator norm on balls**, by comparison with the original input there. Using that norm in the localization step saves a further factor over the [cubic loss](the-cubic-loss-for-arbitrary-quadratic-address-lists.md). The measurement and the metric used in this step must agree across outcomes.

## Preparing one list

Use the [signed functional and outer layer](charging-a-quadratic-square-with-changing-address-labels.md#what-we-retain-from-the-lift) of `423cc3b81` throughout. We call an error negligible if it is $`e^{-\Omega(N)}`$, where $`N=\Theta(n)`$ is the logical size. We call it small if it is $`2^{-\Omega(\log^2 n)}`$. Only negligible errors will be multiplied by $`e^{o(N)}`$. The constants in the lift can be chosen once, independently of the square. We prove (1) by bounding the signed mean of one square from below, normalizing its charge to one.

Fix the proposed parameters of the signed test and use the affine pullback to the raw variables. Expand all flats in characters with mass one. It suffices to handle a list of $`n^5`$ unrestricted signed phases with total absolute coefficient mass at most one. Indeed sample independently with replacement by absolute mass, keeping signs and using a zero term for unused mass. For the random average the expected square is $`1-n^{-5}`$ times the original square plus the diagonal term bounded in signed mean by $`n^{-5}`$. All choices so far precede the substitutions.

Write $`r_{ij}`$ for the polar rank distance on the raw variables. Put

```math
 l=\lceil\log_2 n\rceil,\quad L=C l,\quad w=l^2,\quad
 S=\lfloor n^2/l^8\rfloor,\quad \theta=1/S
```

with $C$ a sufficiently large integer constant. Keep selecting a remaining term whose closed $L$-ball has remaining absolute mass at least $`\theta`$, removing that ball. There are at most $S$ selected centres. Expand each removed term about its centre in affine twists. This is exact with at most $`2^L`$ twists and mass factor at most $`2^{L/2}`$, by [the quadratic Fourier calculation](approximating-the-real-pair-with-quadratic-signs.md#two-consequences-for-any-fixed-questions). We call the selected groups dense. Write $`\mu_i`$ for the absolute coefficients of all remaining terms, called light. In particular

```math
              \sum_{j\ {\rm light},\ r_{ij}\le L}\mu_j\le\theta
                 \quad(i\ {\rm light}).
 \qquad (2)
```

Expose the outer substitution with coins $x$ of dimension $d$, leaving the lower variables $z$ and signed expectation $`\ell`$. Keep the original good-event indicator unnormalized. Use the uniform coin inner product. The outer test gives the following.

* For pairs of original terms and centres at distance at least $`R_0=N/8`$, require coin rank at least $`\gamma R_0`$. Failure costs negligible error even times the absolute bound $U$ for $`\ell`$. Such pairs have negligible entries even with coin translations, character twists and total mass $`e^{o(N)}`$.
* On a raw ball of radius $`3R_0`$ use local positivity up to negligible error for the same operations and mass, determined before the lower substitutions. In particular the original Gram entries $`K_{ij}=\ell\langle\sigma_i,\sigma_j\rangle`$ for phases with their real coefficients omitted satisfy $`|K_{ij}|\le 1+\text{negligible error}`$ by the two signs of the local square or by the preceding far test.
* For $`L\lt r_{ij}\lt R_0`$, require coin rank at least $`\gamma r_{ij}`$. Failure probability is at most $`n^{-50}`$ by increasing $C$, using the same first rank test and a union bound on the original list. This time use the preceding **entry** bound on failure, before any expansion about the dense centres. On success $`|K_{ij}|\le n^{-40}`$ for all $`r_{ij}\gt L`$. The relative estimate below with a cutoff $`n^{-45}`$ proves this for the intermediate pairs, taking $C$ still larger if necessary.

Here are details of the relative estimate we will use repeatedly. Consider two coin rays with maximal unsigned stabilizer spaces $`W_i,W_j`$ for signed translations and modulations. Put $`d'=d-\dim(W_i\cap W_j)`$. Initially $`d'`$ is coin polar distance. Allow either term to be zero and extend its eigenlabels as in [the unsigned grouping](charging-a-quadratic-square-with-changing-address-labels.md#grouping-without-knowing-the-labels). A fixed signed permutation of Pauli type on a ray changes its labels and preserves its unsigned space. The two rank-one projectors $`P,Q`$ have $`\mathrm{tr}(PQ)\le 2^{-d'}`$ for every label choice. More generally for any two group projectors with this trace bound replaced by $`\alpha^2`$, use [the compression identity (8)](charging-a-quadratic-square-with-changing-address-labels.md#closing-the-small-clusters) at $`s=\alpha^2`$. The bound must hold uniformly in $z$. For a vector $`v=Pv`$ built from a single raw ball,

```math
              \ell\|Qv\|^2\le\alpha^2\ell\|v\|^2
                     +\text{negligible error}.
 \qquad (3)
```

We require $`1/\alpha=e^{o(N)}`$. The projectors are averages of signed translations with affine twists in $z$. Equation (3) and signed Cauchy on $`Qv,v'`$ for $`Qv'=v'`$ bound twice the absolute inner product in signed mean by $`\alpha`$ times the two individual energies plus negligible error, provided both terms are in one ball. The same statement holds after inserting a common scalar weight between zero and one with admissible positive expansions for the weight and its complement. Indeed apply the squared norm tests to its positive expansion, and bound the individual weighted energies by the original ones using the complement. For intermediate pairs above take $`2^{-\gamma L}\le n^{-90}`$.

## Using the same measurements in all branches

Run [the grouping and large-cluster test](charging-a-quadratic-square-with-changing-address-labels.md#removing-a-large-cluster) only on the dense centres. Carry every light term along all branches without using it to choose a cluster or count a hit. We give the details of the changes. In that argument use $`\eta=2^{-w}`$, $`r=\lceil\sqrt S\rceil`$, $`j=\lceil10w\sqrt S\rceil`$, and the same decreasing polynomial $H$ of degree $`2j+1`$. Write $`\nu=8S e^{-20w}`$ for its bound on $`[1,S]`$.

1. At each level, merge using the unsigned rule (4) there until reaching size $r$ or exhausting all merges. For a large cluster measure $w$ independent uniform elements of its common group, sum over every outcome and remove the cluster. The measurement tuple at each level is selected once across **all** outcome histories. This is allowed because updating an unsigned space depends only on the generators. Every zero term keeps its formal stabilizer data. Ties use a fixed order. Thus the level count, surviving centres and the unsigned spaces of the light terms are determined by these generator choices alone. The previously prescribed marginal law along each history is preserved. In particular, sharing the choices does not change the sum of expected potentials.
2. Use [one hit per centre](when-a-planted-score-uses-many-variants-of-the-same-quadratic.md#why-many-labels-can-cost-only-one-hit) as in `a991193a9`. Each expanded label differs from the centre by a fixed coin character and a scalar affine sign of $z$. On the common group these label differences are fixed offsets, also after each measurement. Deduplicate within each centre before counting a hit. Let $`B_y`$ be the total count so far in history $y$, and $`v_{iy}`$ the coin vector after the corresponding projector sequence, without the filter $`H(B_y)`$ or the coefficient. The original affine twists are included. The sum over outcomes of individual energies is at most one up to negligible error for each surviving term, by orthogonality, and the same upper bound holds after filtering. The potentials are signed squared norms of the coefficient sums with this common filter.
3. There are at most $`S/r`$ measurement levels and $`e^{o(N)}`$ outcomes in total. Every common space used has codimension $`O(w\sqrt S)`$ relative to $d$, and there are $`O(w\sqrt S)=o(N)`$ measured elements. Pairs originally at distance at least $`R_0`$ still have $`d'\ge\gamma R_0/2`$. This includes light terms. Put $`P_0`$ equal to a polynomial bound on the number of expanded labels plus light terms and their total absolute coefficient mass, enlarged to cover the counts of centres and comparisons. The mass of each polynomial and its positive expansions is bounded by $`\exp(O(j\log(2P_0)))=\exp(o(N))`$, since $`\log P_0=O(l)`$. The polynomial is recomputed on the accumulated count, as in the original proof.
4. The large-cluster comparison still loses only a small error in expectation. In detail, the decrement of the squared filter for one measurement is nonnegative on the sum within raw distance $`R_0`$ of a cluster anchor, up to negligible error. For a distant term, the mean weighted energy summed over outcomes costs at most $`P_0 2^{-w}`$ times its previous energy plus negligible error, by the uniform test of each label in (6) there and the surviving intersection bound. A removed label after a hit has energy at most $`\nu^2`$ times its outcome energy plus negligible error. These assertions use the positive expansions of the decrement and of the interval bounds. Signed Cauchy on pairs with factors $`2^{w/2}`$ and $`2^{-w/2}`$ therefore costs at most a polynomial times $`2^{-w/2}`$ summed over the levels. This also prices all light terms, since there are polynomially many. The small factor multiplies sums of **energies**, with no outcome-count factor. Only the negligible errors have to absorb all histories and polynomial expansions.

It suffices now to lower bound the final potential for every fixed set of generator choices. Use $y$ for a complete outcome history. Put $`u_{iy}=H(B_y)v_{iy}`$, and $`V_y`$ equal to their sum weighted by the surviving coefficients.

## Subtraction at the terminal clusters

At each $y$, for each remaining dense cluster $I$, let $`P_a`$ range over the full group projectors prescribed by its labels, deduplicated within each centre. Suppress $y$ in these operators. Put

```math
 M_I=\sum_{a\in I}P_a,\qquad D_I=1-H(M_I),\qquad T=1-\sum_I D_I .
```

In this sum $a$ runs over labels. A centre contributes a single projection after adding its orthogonal projectors, so $`M_I\le S`$. For later use there is a scalar expansion

```math
 D_I=\sum_{a\in I}g_a(z)P_a,\qquad
 g_a=f(m_a),\qquad f(t)=\frac{1-H(t)}t .
 \qquad (4)
```

Use the polynomial value at zero. Here $`m_a`$ counts the selected labels in the same cluster agreeing with $a$ on the full common group. The proof is $`P_a M_I=m_a P_a`$, also for powers. Each count is at least one by self-agreement, and at most the number of centres by disjoint offsets. Each centre indicator is a sum of disjoint affine tests. Both it and its complement have positive expansions by squaring the indicators. In particular $`m_a-1`$ and $`S-m_a`$ do as well. The [polynomial integral](charging-a-quadratic-square-with-changing-address-labels.md#a-polynomial-for-all-the-previous-measurements-together) from zero to $`m_a`$, divided by $`m_a`$, gives a positive expansion for $`f(m_a)`$. Use $`1-f(m_a)=H(m_a)+(m_a-1)f(m_a)`$ for its complement. These have the previous mass bounds.

We claim that up to a small error the final potential is bounded below by the quadratic form on the remaining **light** coefficients with entries

```math
 G_{ij}=\sum_y\ell\langle u_{iy},T_y u_{jy}\rangle .
 \qquad (5)
```

First subtract $`\sum_y\ell\langle V_y,D_I V_y\rangle`$ for each $I$. This can increase the potential only negligibly. Keep terms within raw distance $`R_0`$ of one anchor of $I$, and use (4) and local positivity there. A distant term has $`\|P_a v_{iy}\|^2\le 2^{-\gamma R_0/4}`$ pointwise, by the common-space codimension and intersection bounds. Apply ordinary Cauchy to its product with any other vector before paying $U$. Choose the support fraction in the original lift small enough to absorb $U$ even with the square root of this exponential.

Now any surviving dense term $`u_{iy}`$ of cluster $I$ lies in the range of its individual $`P_a`$. Thus

```math
 T_y u_{iy}=H(M_I)u_{iy}-\sum_{J\ne I}D_J u_{iy}.
```

In signed energy the first term costs at most $`\nu^2`$ times the original by the interval bound on the range. In every other cluster use (4) and (3) with $`\alpha=\eta`$, since the merging test ended. Thus each $`g_bP_b u_{iy}`$ costs at most $`\eta^2`$ times the original energy. The complements of the squared scalar weights also have positive expansions. Compare to each other term by signed Cauchy with factor $`1/\eta`$ on the suppressed energy within a common ball. For distant pairs expand all operations and use the original far test. After summing individual energies over outcomes and allowing polynomial factors, every comparison involving a dense index costs only a small error. This proves the claim.

For the light indices the following statements hold for the same matrix $G$.

On any subset in a raw ball of radius $`R_0`$ we have

```math
                   -\delta\,\mathrm{Id}\preceq G
                       \preceq K+\delta\,\mathrm{Id}
 \qquad (6)
```

with small $`\delta`$. For the upper bound, all $`D_I`$ are positive in the local tests. Remove the filter using $`1-H(B_y)^2`$, then undo the measurement sum by orthogonality. For the lower use the exact ordered identity

```math
              T=T^2+\sum_I(D_I-D_I^2)-\sum_{I\ne J}D_I D_J .
 \qquad (7)
```

The first two parts have positive expansions on the ball since $`D_I-D_I^2=(1-H(M_I))H(M_I)`$. Expand the last part by (4). Apply (3) between the individual projectors from different clusters, with $`\alpha=\eta`$, then signed Cauchy. For example, move $`P_b`$ onto $`g_a P_a u_{iy}`$, comparing with $`g_b P_b u_{jy}`$. This costs $`\eta`$ times the sum of the two original energies up to negligible error. The polynomial number of comparisons and the passage from absolute coefficient mass to Euclidean norm cost only polynomial factors. The energy sums again absorb all histories. This proves (6) without assuming that $T$ is positive pointwise.

For the **final** unsigned distance $`d'(i,j)`$ on the light terms, there is a constant $`C'`$ with

```math
                |G_{ij}|\le n^{-40}\qquad(d'(i,j)\gt C'l).
 \qquad (8)
```

This distance is the same over every $y$ and every $z$. It is a pseudometric by the dimension inequality for intersections. Far raw pairs already have negligible entries. For a near pair, expand each $`P_a`$ in (4) into its Pauli average. For each group element, strip the affine sign and include it in a twist of the second vector. This does not change its unsigned space. The scalar weight $`H(B_y)^2 g_a`$ admits the positive tests in (3), as does $`H(B_y)^2`$ alone for the identity part. Take $`\alpha=n^{-A}`$ with a fixed $A$ large enough to pay every label and still save $`n^{-41}`$. Then choose $`C'\gt 2A`$. Use (3) on the two rank-one projectors with that cutoff, and sum the individual energies over outcomes. This step uses the scalar form (4). Expanding the entire polynomial with its absolute coefficient mass here would not give (8).

## Localizing at relative operator cost

Write $Z$ for the diagonal matrix with entries $`\sqrt{\mu_i}`$. Set $`M=ZGZ`$ with entries at $`d'`$-distance greater than $`C'l`$ zeroed. The truncation error in norm is at most $`n^{-40}`$, by (8) and $`\sum_i\mu_i\le1`$. Each $`d'`$-ball of radius $`R=\gamma R_0/8`$ has original diameter less than $`R_0`$, by the surviving intersection bound. On each such ball

```math
              -n^{-30}\mathrm{Id}\preceq M
                    \preceq(\theta+n^{-30})\mathrm{Id}.
 \qquad (9)
```

In fact, the absolute weighted row sums $`\sum_j |K_{ij}|\mu_j`$ are at most $`\theta+O(n^{-40})`$ by (2) and the intermediate test. Apply the Schur bound to $`ZKZ`$ with weights $`\sqrt{\mu_i}`$, omitting zeros. Equation (6) gives (9).

On the light index set put $`w_i`$ equal to the unit vector obtained by truncating

```math
               \big(\exp(-100(\log n)d'(i,j)/R)\big)_j
```

at distance $R$ and normalizing. The removed vector has norm at most $`n^{-90}`$ and the initial norm is at least one. The triangle inequality bounds coordinate ratios before truncation. Hence

```math
      \|w_i-w_j\|\le \tau=O(\log^2 n/n)
                 \quad\text{if }M_{ij}\ne0 .
```

Let $`M'_{ij}=M_{ij}\langle w_i,w_j\rangle`$. The bounds (9) hold **globally** for $`M'`$ by summing the localized tests with diagonal multipliers $`(w_i(a))_i`$ over coordinates $a$.

The operator estimate we need must be independent of the number of entries at short distance in a row. Compare [Špakula and Willett, version 2, Lemma 6.4](https://arxiv.org/pdf/1408.0678v2#page=20) on sums of commutators for partitions of unity. The ball-cardinality factor in that estimate could exceed our entire improvement. Here a second difference and one scalar projection give

```math
                \|M-M'\|\le O(\tau^2\log n)\|M\| .
 \qquad (10)
```

Indeed for independent uniform signs $`\epsilon_a`$ put $`t_i=\langle w_i,\epsilon\rangle`$. Then $`\mathbb E(t_i-t_j)^2=\|w_i-w_j\|^2`$. For $J$ the maximum absolute jump on nonzero entries, or zero for empty support, $`\mathbb E J^2=O(\tau^2\log n)`$. Each jump has tail at most $`2e^{-u^2/(2\tau^2)}`$ at $`u\ge0`$ by multiplying the cosh moment bounds, and there are at most $`n^{10}`$ jumps. Integrate the minimum of one and the union bound.

For fixed scalar values with $`J\gt0`$, group indices by half-open intervals of length $J$. The matrix $`((t_i-t_j)^2 M_{ij})`$ has only three block diagonals. On each block, subtract the same endpoint from both sets of values, leaving absolute values at most $`2J`$. Expanding the square as left and right diagonal products bounds the block norm by $`16J^2\|M\|`$. Each block diagonal has norm at most this maximum. Sum the three bounds and take half the expectation to obtain (10), including zero jumps.

It follows from (9) on $`M'`$ and (10) that $`\|M\|\le 2(\theta+n^{-30})`$ for large $n$. Use (10) again for the lower bound. The negative loss is at most

```math
      n^{-30}+O(\theta\log^5 n/n^2)=O(\log^{13}n/n^4).
```

Test on the vector of signed square roots of the light masses. Undo truncation, (5), the large-cluster comparisons, the exceptional events, and the independent sampling step. The unnormalized good-event weight costs at most two to normalize. Summing over all squares and applying the original linear estimates proves (1).

## Limits of the metric test and checks

Even adding positivity on arbitrary unions of the earlier number of small polar balls does not by itself give an arbitrarily high polynomial power. Consider the discrete square torus of period $`m_0=4s+4`$, with twice the sum of the cycle distances. Use disjoint sets of pair products for the [two cycle embeddings](the-cubic-loss-for-arbitrary-quadratic-address-lists.md#what-cannot-follow-just-from-these-hypotheses). Write $P$ for simple random walk and take

```math
                     K_0=1-(1+m_0^{-2})P ,
```

where $`1`$ denotes the identity. The nonconstant Fourier modes of $`1-P`$ have energy at least $`(1-\cos(2\pi/m_0))/2\ge4/m_0^2`$. A unit vector supported on half the vertices or fewer has squared constant component at most one half by Cauchy. Hence those submatrices of $`K_0`$ are positive semidefinite. This covers every ball of radius $`2s`$ and every union of $`s^{2-\epsilon}`$ balls of radius $`s^{\epsilon/8}`$ for fixed $`0\lt\epsilon\le1`$ and large $s$. The uniform vector of absolute sum one has energy $`-m_0^{-4}`$. This kernel has finite range. It is only an obstruction to inference from those positivity and decay conditions. It has not been realized by an address functional.

[Four Lean lemmas](../lean/SubtractingMeasuredPolarClusters.lean) at `8f333a241` check (7) without commutation, the power identity in (4), the scalar block expansion and the norm absorption step. Lean 4.19 at trust zero reported standard axioms only. The signed analytic estimates above are separate.

[The integer control](../experiments/subtracting_polar_clusters_in_the_planted_address_test.py) at the same revision uses the six free coins from [the genuine reduced input](charging-a-quadratic-square-with-changing-address-labels.md#checks-and-limits). Two commuting flips with character corrections give 16 histories over four latent values. Eight have collisions across centres, and freezing the second label to its zero-input value changes twelve. The ordered identity holds exactly even though every history has a negative probe on $T$. An earlier draft used a shift in the radical and incorrectly expected every overlap to be nonzero. The displayed control uses shifts on the four nondegenerate coordinates instead, giving trace $`1/16`$. The earlier incompatible-generator stress test checks the label update algebra only. In the unsigned removal rule a measured generator remains in all surviving spaces, so the later common generators commute with it. The small case tests the subtraction, without the asymptotic separation premise. The torus check used exact ratios through period 1,028. A signed archive replay matched.

The universal gap on genuine pairs remains open. In particular these bounds do not exclude a reader that recomputes and verifies a genuine completion.
