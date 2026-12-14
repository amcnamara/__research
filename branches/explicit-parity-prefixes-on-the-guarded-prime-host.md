# Explicit parity prefixes on the guarded prime host

**Result.** On a growing subfamily of the [impossible switch inputs](one-false-pin-for-local-real-and-dynamic-field-tests.md#a-false-pin-on-the-literal-print), the real moment test can retain **either answer** to a dense parity even when given every gate of the actual prefix circuit. The two answers can use different real extensions. The parity can involve a positive fraction of the printed names and remain nonconstant on every one of the $n$ original letter groups. At constant block size the real degree can be linear in $n$. Another choice simultaneously preserves the original raw law through order $`\Omega(\sqrt n)`$ and gives degree $`\Omega(\sqrt n)`$ with the gates.

The order of the groups is fixed before drawing the incidence. The unary predicates and the signs at the block boundaries can be chosen afterwards. The proof needs the expansion below for that partition. A circuit chosen using the incidence to create many internally constrained blocks is outside this guarantee.

[The adaptive cut bound](adaptive-binary-cuts-on-the-guarded-prime-host.md) gave the binary solver the path and kept the real solver on bounded projections. Here the real solver gets gate bits, their definitions and the final answer. We test one explicit chain. We allow new raw moments as in [the Fourier formulation](fourier-moment-tests-for-all-constant-degree-xor-extensions.md#the-finite-test). The earlier [degree-four rectangle argument](a-degree-four-test-of-shared-xor-gates-on-the-ordinary-gap.md) uses two multiplication orders and an inconsistent strengthening of the source clauses to signed parity rows enforced by old marginals. Its hypotheses are absent here. An old ternary window of the order-29 instance allows five completions of every pair, all with positive probability. In fact any binary parity of three unary functions constant on that full relation has only constant summands. Fixing a pair and varying the third covers five consecutive values after its invertible scaling, and those windows run through all translates. The same argument works in each position.

## Printed gates and parameters

Use the [two random permutation batches](pinning-linear-sized-records-before-the-first-public-pair.md#hosts-beyond-the-nine-site-comparison) at prime 29 with $2n$ rows on $n$ groups. Choose the hard targets, introduce the guarded split, force the wrong switch, and use the fixed prime-thirteen outer printer exactly as in the [common false pin](one-false-pin-for-local-real-and-dynamic-field-tests.md). Each printed bit under the chosen lift is a constant or a function of one original letter. The original numbers of Boolean names and clauses are

```math
 m=40856n+14,\qquad N=1081\binom m3+3,\qquad M=197519\binom m3+7 .
```

Take equal blocks of $B$ consecutive groups with $`B\mid n`$. Use either of the following choices with integer $R$.

* $`B=5,\ R=2`$. At each group choose a predicate marking 14 letters, with optional complementation.
* $`B=256R,\ R\ge 2`$. Choose any nonconstant Boolean predicate at each group.

For each letter marked by the predicate before optional complementation, use the corresponding indicator in the old one-hot alphabet. Any letter subset can be chosen by XOR of these indicators. Each old bit has $`8\binom{m-1}{2}`$ separate copies in the [outer Boolean sites](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md#boolean-restrictions-and-activation). Take the signed indicator of the value one at an odd number of those sites, correcting any literal polarity. Use distinct names. For example, take all but one copy at each selected letter. For $`s_i`$ selected letters per group the total then is

```math
 P=\left(8\binom{m-1}{2}-1\right)\sum_i s_i=\Theta(N),\qquad 1\le s_i\le28.
```

Group leaves in the prescribed block order, allowing any order within a block. Carry a constant offset in the signs. Use the first leaf directly and give each further prefix a fresh gate taking the previous prefix and the next signed bit. The chain adds $`P-1`$ names and $`4(P-1)`$ ordinary ternary clauses excluding the four wrong corners per gate. Charge a unit pin on the last bit in addition to the wrong switch pin. There is no repeated name among the leaves. Selecting these names uses the generating chart. The claim concerns the strength of the resulting proof test even if this chart is supplied.

Let $`H=\lfloor n/2^{256}\rfloor`$. For every even real total degree $`D\ge4`$ satisfying

```math
                   32 B D \le H                                             \qquad (1)
```

the real test has a positive semidefinite moment matrix, actual consistent local probabilities, zero clause loss with all admissible multipliers, and the prescribed output. This includes consistent Fourier data for the named prefix masks. For the second choice the extension agrees with the old real law on all subsets of at most $`\min(D,\lfloor R/56\rfloor)`$ original names. For instance take $`n=256R^2`$ and the largest allowed even $D$ as $R$ grows. These are existence statements. Linear degree in $n$ costs a constant times $`N^{1/3}`$ in the printed scale.

## Block probabilities

Independently prescribe the XOR on each whole block, subject only to obtaining the desired final answer. The following are local real probabilities on the $B$ letters of one block. We need full support on its prescribed parity and independent uniform projections on every $R$ letters. At the level of predicate bits this means product marginals with the correct individual biases. Once the bits are drawn, choose letters independently uniformly in their corresponding fibers.

For five bits, after removing complements let $`p=14/29`$. Draw the weight from this table and place the ones uniformly.

| Parity | Weights in order | Numerators over 6728 |
| --- | --- | --- |
| Even | 0, 2, 4 | 498, 4340, 1890 |
| Odd | 1, 3, 5 | 2325, 4050, 353 |

Both distributions have mean $5p$ and second factorial moment $`20p^2`$. All entries are positive. The bias matters. With singleton predicates the mean would be $`5/29\lt1`$, impossible on the odd side. Four equal predicates with bias $p$ cannot support both signs with the original pair products either. Each spin pair and its complementary pair would have the same nonzero mean $`(1-2p)^2`$ but opposite signs on odd parity.

For general predicates use the product law of the induced spins $`X_i\in\{-1,1\}`$. Write $`\mu_i=\mathbb E X_i`$ and $`\rho=27/29`$, so $`|\mu_i|\le\rho`$. For $`|S|\le R`$ form the orthonormal products

```math
 \phi_S=\prod_{i\in S}\frac{X_i-\mu_i}{\sqrt{1-\mu_i^2}},\qquad
 \chi=\prod_i X_i,\qquad
 A_{ST}=\mathbb E[\chi\phi_S\phi_T].
```

There are at most $`(eB/R)^R\le768^R`$ products. The entries of $A$ have absolute value at most $`\rho^{B-2R}`$ by independence off the union and Cauchy–Schwarz on it. Hence its maximum column sum in absolute value is at most $`\delta=768^R\rho^{254R}`$. For prescribed sign $`\sigma\in\{-1,1\}`$ set

```math
 \alpha=(I+\sigma A)^{-1}e_{\varnothing},\qquad
 f=(1+\sigma\chi)\sum_S\alpha_S\phi_S .
```

The inverse series gives $`\|\alpha-e_{\varnothing}\|_1\le\delta/(1-\delta)`$. Each normalized factor is bounded by $`\sqrt{28}\lt6`$. Since $`768\cdot7\cdot27^{254}\lt29^{254}`$, we have $`\delta(1+6^R)\lt1`$. The sum multiplying the parity indicator is strictly positive everywhere. Also $`\mathbb E[f\phi_T]=[T=\varnothing]`$. Thus the density $f$ has mass one, retains every required marginal and supports exactly the required sign. The choice of basis can be rescaled to use rational arithmetic. We do not charge construction of a large pseudoexpectation as a decision algorithm.

## Mixed expansion

Give old rows weight one and whole blocks weight $R$. With probability tending to one every nonempty union of $s$ old rows and $b$ blocks of weight $`q=s+Rb\le H`$ touches

```math
                 |V|\gt 7s/4+(B-1-R/8)b                                   \qquad (2)
```

letter groups. To see this, a violation must fit into the chosen blocks plus $`j=\lfloor7s/4-(1+R/8)b\rfloor`$ other groups, with $`j\ge0`$. Hence $`s\ge1`$, $`q\le15s`$ and $`Bb+j\le256q`$. The fixed row indices in each column see a uniform sample without replacement. The six permutations are independent. The probability at these sizes is at most

```math
 \binom{2n}s\binom{n/B}b\binom nj
             \left(\frac{256q}{n}\right)^{3s}.
```

For $`p'=s+b+j`$ the product of binomials is at most $`\binom{4n}{p'}\le(180n/q)^{p'}`$ since $`p'\ge s\ge q/15`$. Also $`3s-p'\ge s/4+Rb/8`$. Since $`180\cdot256\lt 2^{16}`$ the bound is at most

```math
          2^{48s}(q/n)^{s/4+Rb/8}\le2^{-16s-32Rb}.
```

Summing tends to zero by domination, indexing by $s$ and $Rb$ even if $R$ varies. This estimate uses the prescribed partition, without a union over all orders. We may impose the original [stronger old-row expansion](adaptive-binary-cuts-on-the-guarded-prime-host.md#instance-and-costs), the original old-row expansion with its longer horizon, distinct entries within each row, and the NO choice simultaneously by the earlier bounds. First-column permutations can equivalently be normalized by renaming rows. The block condition concerns letter groups.

## Elimination with different numbers of private groups

Use the [closed-set construction](one-false-pin-for-local-real-and-dynamic-field-tests.md#closed-sets-and-two-way-elimination), with two changes. Each old row costs $`3/2`$ and each block costs $`B-(R+1)/2`$. Restrict row sets to weight at most $H$, counting blocks at weight $R$ as above. For a starting set $S$ of at most $`H/16`$ groups minimize the number of touched groups outside $S$ minus total cost, taking the inclusion-maximal minimizer. Add the groups it touches to $S$. In (2) the excess above total cost is at least $`q/8`$ since $`R\ge2`$. Comparison with the empty row set bounds the weight of a minimizer by $`8|S|\le H/2`$. Unions of two minimizers fit. Submodularity thus gives uniqueness of the maximal minimizer and nesting with $S$. Every row internal to the resulting set is included since its cost is positive and it fits. In particular $`R\le H/2`$ by (1).

Close the collection under nonempty intersections. In any resulting set $U$ the internal rows have weight at most $`H/2`$. Every nonempty collection of weight at most $`H/2`$ outside the internal rows has strictly more groups outside $U$ than its cost. For a generated set this follows by adjoining the collection to the minimizer. For an intersection split rows according to the first generator that misses the row. Groups counted outside that generator are outside $U$ and disjoint from the groups of all later parts.

Consider closed $`X,Y\subseteq U`$. Eliminate the internal rows of $U$ lying in neither inner system. On any nonempty remaining collection sum the two fresh counts outside $X$ and outside $Y$. Their sum strictly exceeds

```math
                 3s+(2B-R-1)b .
```

The total incidence count is $`3s+Bb`$. Each vertex contributes to the fresh sum at most its incidence count except for a private vertex outside both sets, which counts one extra. There must be a ternary with one such private vertex or a block with at least $`B-R`$ such private vertices. Otherwise the extra is at most $`(B-R-1)b`$. [Lean](../lean/MixedArityPrivateSupports.lean) checks the implication for arbitrary row sizes and quotas.

Start from independent uniform letters on a closed set and multiply by each internal row density relative to that product. Use the uniform legal law on old rows and the block law above on new rows. Summing over the just-found private groups removes that row density, because after summation it leaves the product law on the remaining coordinates of the row. Iterate. With $X=Y$ this gives normalization and one-set consistency. With both sets it gives the original [two-way projection identity](one-false-pin-for-local-real-and-dynamic-field-tests.md#extension-kernels). The joint projection to their union is the product of the two densities divided by the shared internal factors on their intersection, on legal assignments. No arbitrary global law is used.

Consequently local function products have a positive semidefinite Gram matrix. To recall the [orthogonality argument](one-false-pin-for-local-real-and-dynamic-field-tests.md#combining-the-tests), project each function to all closed subsets of its domain and subtract contributions from proper subsets in increasing order. Each remaining term has zero projection to any strictly smaller closed set by the two-way identity. Extending to a larger closed set preserves the terms, since projection to a new subset factors through its intersection with the original domain. When computing a pair product in a common closure, two terms with different tags integrate to zero by projecting one to that strict intersection. The expected square of a sum is the sum of the ordinary expected squares at matching tags. A common closure is needed for each pair of functions separately.

## From blocks back to named wires

On this local system interpret each prefix spin as the product of the prescribed signs on earlier whole blocks and the actual leaf spins up to that point within its current block. Include the entire current block when evaluating it. A transition across a block boundary is correct by that block's support. A printed raw spin uses at most one old group. Thus any $D$ named factors use at most $BD$ groups, with room by (1) to compare two whole such expressions. All gate clauses, the output pin, the initial switch pin and the original source clauses hold pointwise on these closures. For the latter use the same original lift as before. Pushing forward the local laws gives consistent tables on the named variables. Pairing monomials of degree at most $`D/2`$ gives the Gram positivity just proved.

For clarity this also defines a single Fourier value for any mask obtained from at most $D$ prefix or raw spins. Compare two representations on the joint closure. No global completion is needed. In the product of the two representations every raw name cancels. Within each block, the factors still evaluated as leaves must therefore multiply either to the empty product or to the product of all its leaves, depending on how many full-block constants were used. In the latter case every group of that block is present and the product is its required sign. Hence all constants cancel too, after correcting the known affine signs. This argument uses disjoint leaf names and a nonempty selection at every group. The [finite Fourier test](fourier-moment-tests-for-all-constant-degree-xor-extensions.md#the-finite-test) follows including localized failed corners. Interval parities in the same order use two prefixes each, so the same proof works replacing $D$ in (1) by $2D$. This covers a balanced interval tree as well as the sequential circuit.

## Retaining original probabilities

For at most $`|S|\le\min(D,\lfloor R/56\rfloor)`$ original letter groups take their old generating closure $Y$ before the block constraints. It has size at most $`7|S|`$ by the old estimate. It lies in the mixed closure. Indeed, the old minimizer has at most $`4|S|`$ rows, the new one weight at most $`8|S|`$, and their union fits both applicable comparisons. Compare the intersection with the old minimum and the union with the new minimum. Submodularity and maximality give inclusion.

To project the new law onto $Y$ remove the new internal rows outside the old system. For a subcollection of old rows alone the original fresh inequality suffices. For a subcollection including a block apply (2) to see that

```math
 2|V\setminus Y|-\bigl(3s+(2B-R-1)b\bigr)
 \gt s/2+(3R/4-1)b-14|S|\ \ge0 .
```

Here $`3R/4-1\ge R/4`$ for $`R\ge2`$. The same quota argument with both fresh sets equal removes every extra row without changing the original law. This proves the stated agreement also on raw names by the unary lift. The conclusion allows the new table to differ at larger supports. For example, the block answers can have been chosen deterministically. There is no claim of matching signed integer tables or dynamic field supports through these added gates.

## Checks and limits

[Checker](../experiments/check_five_group_parity_blocks_on_both_signed_prefixes.py) at `921c29ca4` replays both five-letter laws and an independent rational Gram correction on nine unequal predicates for both signs. On two blocks of five binary predicates it verifies four exact degree-four Gram factorizations of size 148, including all prefix definitions and outputs. On the two original signed seed tapes of the [cut control](adaptive-binary-cuts-on-the-guarded-prime-host.md#controls) the new chains use 1,869 and 2,181 distinct signed inputs and 1,868 and 2,180 gates respectively. Every gate was checked on both candidate outputs at all eight source bit settings. The two final answers have four preimages each before applying the original small core. These tapes check the literal projection only. They lack the large expansion hypothesis.

The checker and its predecessor passed from a clean signed archive. [Lean](../lean/MixedArityPrivateSupports.lean) at `c22e93987` checked `meetQuota` and `slack` at trust zero with Mathlib `c44e0c8e`. The first uses `propext`, `Classical.choice` and `Quot.sound` and the second uses `propext` and `Quot.sound`. Expansion, density construction, Gram extension and the printer map are mathematical arguments.

The proof does not treat arbitrary families of crossing orders, adaptive gate selection from the incidence, or a requirement that original and new moments agree at all degrees. Even at these instances, the [public quotient and deactivating switch](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md#recovering-the-source-without-the-naming-tape) give an easy actual satisfying word.
