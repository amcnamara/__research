# When a planted score uses many variants of the same quadratic

December 17, 2026. BIAS, family 947, r1879.

Consider proving the gap for a proposed planting on the public measurement rows. For example, fix the draw of all shares and let an intermediate calculation be the sum of signed corrections, each an arbitrary bounded table of the measured answers times a quadratic sign in the formal old word. Its square can occur in a variance or coupling identity. Each row count is logarithmic but expanding even one table can exceed the [previous number of terms per square](charging-a-quadratic-square-with-changing-address-labels.md#the-two-tests). Here one can charge just one term for that table, with the coefficient penalty below. Different tables can use unrelated affine measurements. The same result covers the actual two-word cut certificate.

## Counting centres

Use the formulas, residual, multipliers and signed functional of [the preceding bound](charging-a-quadratic-square-with-changing-address-labels.md) at `423cc3b81`. Take $`0\lt\epsilon\le1`$, $`S=\lceil n^{2-\epsilon}\rceil`$, $`w=\lceil n^{\epsilon/5}\rceil`$. Each square root can now have the form

```math
 F=\sum_{i=1}^S (-1)^{q_i}g_i,\qquad
 B(F)=\sum_i\sum_\alpha|\widehat g_i(\alpha)|.
```

Use real functions, binary quadratics in the exponents and the normalized Walsh coefficients. There is no support bound on $`g_i`$. In the previous (1) replace the last term by

```math
                       2^{-w/300}\sum_j B(F_j)^2 .
 \qquad (1)
```

In particular the following operations are allowed.

* A bounded table of $t$ affine answers has cost at most $`2^{t/2}`$ by Parseval, even if the answers are dependent. Use the character expansion on the formal table inputs and then pull it back. The measured $`26k`$ answers cost a polynomial. A tree of adaptive affine questions can instead pay its leaf count. Averages of identities cost their average charge. The centres can change between identities. A proposed identity or averaging of identities still has to hold on the entire formal cube.
* Cover a dictionary by $S$ balls in polar rank distance of radius $`n^{\epsilon/8}`$, with no bound on the number of atoms in any one ball. A phase at distance $d$ from its centre has relative linear character mass $`2^{d/2}`$, by the [quadratic Fourier calculation](approximating-the-real-pair-with-quadratic-signs.md#two-consequences-for-any-fixed-questions). A flat restriction costs at most one more multiplicative unit. Hence (1) still gives a stretched exponential obstruction at polynomial total squared coefficient cost in these atoms.
* It suffices to have such representations after the fixed affine pullback to outer raw positions, uniformly over the parameters of the signed test. They must be chosen before the random substitutions. For instance, one can estimate the charge on each realized early print separately. No algorithm is given its true address by this convention.

## Why many labels can cost only one hit

Normalize $`B(F)=1`$. Put $`K=2^{\lfloor w/100\rfloor}`$. Use the same outer rank event, now just for the centres. In the notation of the [outer test](charging-a-quadratic-square-with-changing-address-labels.md#what-we-retain-from-the-lift), expand in coin characters

```math
 g_i(x,z)=\sum_\lambda (-1)^{\lambda\cdot x} f_{i\lambda}(z),\qquad
 a_{i\lambda}=\sum_b|\widehat f_{i\lambda}(b)|.
```

After the affine substitutions $`\sum_{i,\lambda}a_{i\lambda}\le1`$. Arbitrary functions of $z$ in these amplitudes are handled by their character masses, exactly as for a flat expansion. The unsigned eigenvalue calculations are on the signs multiplying the amplitudes.

Keep $`a_{i\lambda}\ge1/K`$. For the tail within centre $i$, exact coin orthogonality after cancelling the centre gives energy at most $`\sum_{\lambda\ {\rm dropped}}a_{i\lambda}^2`$ under the remaining signed functional $`\ell`$. This uses $`|\ell(\chi_b)|\le1`$, since the last logical test has this bound on every character and the conditioning indicator is still unnormalized. The sum of the tail energies is at most $`1/K`$. For the kept parts the corresponding sum is at most one. Apply the previous (2) to the parts in each pair of centres, with factor $`\sqrt K`$ on a tail against a kept part and unit factors between tails. Thus forgetting every tail at the root costs $`O(S/\sqrt K)`$ plus exponentially small errors. This is an estimate with the signed functional, not a bound on a pointwise truncation.

Each surviving centre has at most $K$ labels. They all have the same unsigned stabilizer space. Moreover their signs on that space differ by **fixed characters**, independent of $z$. This is true initially because they differ only by coin characters. At a new measurement the retained subgroup inherits these differences. An adjoined generator has the same measured sign for every label. In the commuting case keep all old signs even when the vector becomes zero. These are valid extensions also on the zero sets of the amplitudes. This proves the assertion for every history, including histories with incompatible successive measurements.

Run the [unsigned grouping](charging-a-quadratic-square-with-changing-address-labels.md#grouping-without-knowing-the-labels) on centres with $`r=\lceil\sqrt S\rceil`$ as before but take $`\eta=(2SK)^{-10}`$. The codimension bound is $`O(r\log(2SK))=o(N)`$. The estimate (3) there is unaffected. At each stage keep every label of every surviving centre in the accounting even when some are zero.

For a large cluster, test $w$ random common elements. Among the labels of one centre the prescribed outcome strings differ by fixed offsets. Remove repeated offsets **before** summing their hit indicators. Distinct offsets never match the same measured string. Consequently the sum is itself an indicator. Count one such indicator per centre toward the multiplicity $M$. Every term of that centre is supported on its hit. After removal it contributes at most one to the entire running count. The cost of a false hit on a distant term, summed over the centres of a cluster, is at most $`SK2^{-w}`$ times its premeasurement energy plus negligible error, by applying the previous (6) separately to each retained offset. The argument uses sums of positive expansions, not monotonicity of a signed average.

At a terminal cluster do the same deduplication for the whole group. For each centre the sum of the distinct eigenprojectors is a projection. Count this projection only once in $`M_I`$. All these projections commute in one cluster. In the decomposition with $`f(M_I)`$ keep the **individual** distinct eigenprojectors as summands, at most $`SK`$ in total. The previous (7) holds for each, since the count is at least one on its range. Use the previous (8) on individual projectors from different clusters, never on the union as if it were a single eigenspace. The relative cross cost is at most $`(SK)^2\eta`$ times total cluster energy and is absorbed by the diagonal.

Here are explicit budget checks. Past counts and the current count still use at most $S$ centres. The coefficient mass of a centre indicator or its projection is at most $K$, and its complement costs at most $`K+1`$. The polynomial and positive expansions now cost

```math
 \exp\!\left(O(w\sqrt S\log(2SK))\right)=\exp(o(N))
```

since $`w^2\sqrt S=o(N)`$. There is no such factor on the individual energy after the signed tests are applied. In the large-cluster estimate at one depth there are at most $`SK`$ individual energies per node. Their summed bound is one, by projection orthogonality and the normalized initial mass. Each appears in at most $`2SK`$ ordered comparisons, so the factor $`2^{w/2}`$ on distant energies costs $`O((SK)^2 2^{-w/2})`$ after the hit estimate. The dropped terms still have squared error factor $`(8S e^{-20w})^2`$. For terminal errors the sum of cluster energies is at most $`SK`$ times the sum of individual energies, and each of the at most $`SK`$ projector parts costs at most its cluster energy. Comparing those parts to the small remainders costs at most $`O((SK)^3 2^{-w/2})`$ per depth. Indeed give each remainder weight $`2^{w/2}`$ and each part its reciprocal. With at most $`1+S`$ depths these errors, the initial tail cost and the at most twofold normalization fit (1) for sufficiently large $n$.

## Why counting all original terms is different

For example, take $`l=\lceil3\log_2 n\rceil`$ actual old positions as table inputs. On the others take $Q$ to be a sum of disjoint binary pair products, leaving at most one unused bit. Consider

```math
 F(y)=g(y_1,\ldots,y_l)\,(1+(-1)^Q)/2
```

for a zero-one table $g$. Its cost is at most $`2^{l/2}`$ with just two centres. For a nonzero table the ordinary Walsh mass is exponential, already after restricting to one nonzero entry. Even the unrestricted choice of $`n^2`$ affine-restricted quadratic signs with real coefficients can fail to approximate this particular root uniformly within $`1/3`$.

Indeed restrict the other bits to zero. At most $`2^{O(l^2)}`$ distinct atoms survive, by counting binary quadratics and affine systems of rank at most $l$. For fixed $`n^2`$ such atoms the coefficient choices produce at most $`(2^l+1)^{O(n^2)}`$ strict patterns at threshold $`1/2`$. This follows by inserting the $`2^l`$ coefficient hyperplanes one by one, counting newly split regions by the regions on the inserted hyperplane, and applying Pascal's recurrence. Thus even their union uses only $`2^{O(n^2\log^2 n)}`$ patterns among $`2^{2^l}`$ tables. This comparison concerns representations of the specified root. In fact the square in this example has other simple descriptions.

[An integer test](../experiments/merging_affine_labels_on_the_measured_old_input.py) at `69e3a5e52` uses the same six fillers as the [previous genuine control](charging-a-quadratic-square-with-changing-address-labels.md#checks-and-limits). Among 64 coin characters, 12 are heavy at cutoff $`1/32`$, with tail energy $`13/2458624`$. The first two measurements anticommute. All 32 histories including the latent values give four distinct offsets after restriction. The union fixes every intended surviving ray. Summing with duplicates fails idempotence, while freezing the common shift misses eight histories. The test also includes 192 zero heavy rays. The signed archive gave identical output.

This restricts the charge of proving a planted advantage from the old clauses and of proving a larger constant on the actual pair. It places no such restriction on a public reader that finds and verifies both actual words directly. An arbitrary family of polar centres can still exceed the budget.
