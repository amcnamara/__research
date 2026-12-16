# When the quantum filter finds a local law instead of the unique answer

December 16, 2026. QBIAS, family 947. Use the [recovered tables and normalized consistency filter](paying-for-an-orientation-by-relations-on-the-recovered-tables.md). Their unique exact kernel has polynomial overlap at both ends. There is a different vector with an exponentially small defect, supported on small subsets. A small defect by itself would **not** bound the amplitude arriving at the other end.

Here the near-zero projection of the empty ket is exponentially close to an explicit multiple of this second vector. The proof uses an inverse on functions of subsets with a **supremum norm** bound. It permits a direct test of the physical response with both filter outcomes, imperfect erasure and the public parity phase. The graph can be nonbipartite and scrambled. The estimate concerns the specified collective filter and phase. A different public algorithm gets the sign on these very inputs.

## A quantitative test

Keep (1) from the [row construction](paying-for-an-orientation-by-relations-on-the-recovered-tables.md#a-useful-vector-difference), including its notation $`B,H,\Lambda,K,C_k,e,t`$. Each of the $K$ tables has at most $d$ entries. Let $`A_S`$ be the set of legal choices on a subset $S$, and $`\ell_S=|A_S|`$. Assume that restrictions are legal, with exactly one full choice. Fix $`1\le L\lt K/2`$. Assume uniform restriction through $L$ and measure its last level as follows.

1. Each restriction onto a smaller set sends the **uniform** law on legal choices to the uniform law there.
2. The mean reciprocal on the last small level satisfies
```math
 b^2=\frac1{C_L}\sum_{|S|=L}\ell_S^{-1}.
```

We will use exponentially small $b$. There is no condition on uniform extensions above $L$, and none of the uniform states is supplied as a preparation. Put
```math
 w(S,a)=\frac1{\sqrt{C_k}\ell_S}\quad(k=|S|\le L),\qquad
 w(S,a)=0\quad(k\gt L),\qquad
 Z=\|w\|^2\in[1,L+1].
```
Then $`Bw`$ vanishes below the last small level, while $`\|Bw\|=\sqrt{K-L}\,b`$. In particular **every** certificate (2) in the positive test must have $`D\ge1/(\sqrt{K-L}\,b)`$, by pairing with $w$. This includes coefficients depending on every value of every record.

Let $`P_0`$ be the spectral projection of $H$ through $`1/(4L)`$, including zero. Then
```math
 \|P_0(e-w/Z)\|\le
 \sqrt Z\,2^{-L}+4L\sqrt{\Lambda(K-L)}\, b .\qquad (1)
```
This concerns the particular input $e$. A global condition number estimate would not suffice. For instance, to recover $`P_0 e`$ itself add at most $`4L\sqrt{\Lambda(K-L)}\,b/Z`$ to the right by applying the bound on $`Hw`$ off this band.

### Inverting on the small subsets

For a real function $g$ on subsets of size at most $L$, write $`Vg=w g`$ on the small levels, zero elsewhere. The squared norm uses mass
```math
 \mu_S=\frac1{C_k\ell_S},\qquad \sum_S\mu_S=Z.
```
Temporarily keep only rows whose parent is strictly below $L$, and write $`H_{\rm in}`$ for their Gram matrix on columns. The uniform subspace is invariant. In a parent row adding $j$, uniform children occur with multiplicity $`\ell_{S\cup\{j\}}/\ell_S`$. Thus $`BVg`$ in that row equals $`w(S,a)(g(S)-g(S\cup\{j\}))`$. Conversely a child restricts to just one parent there, so the adjoint also maps the corresponding uniform row subspace back into the uniform column subspace. Consequently
```math
 H_{\rm in}Vg=V\mathcal L g,\qquad
 (\mathcal L g)(S)=\sum_{T\sim S} p_{ST}\big(g(S)-g(T)\big)
```
where neighbors add or remove one table, the up rate is one, and the reverse down rate is the ratio of the lower to upper masses. The operator is self-adjoint for $`\mu`$, with constants its entire kernel by connectivity.

Put $`h(S)=|S|`$. Each down rate from a nonempty set is at least $`(K-k+1)/k`$ since restriction is onto. The sum of up rates is at most $`K-k`$. Hence $`\mathcal L h\ge1`$ away from the empty set. For a centered $g$, this implies
```math
 \|g\|_\infty\le 2L\|\mathcal L g\|_\infty .\qquad (2)
```
Indeed, for $`c\gt\|\mathcal L g\|_\infty`$, each of $`\pm g-ch`$ must attain its maximum at the empty set. Take the limit and use centering to bound the value there by $`L\|\mathcal Lg\|_\infty`$. The estimate depends on neither the smallest mass nor a lower bound on the full operator gap.

Set $`g_0=1_{\{\varnothing\}}-1/Z`$, so $`Vg_0=e-w/Z`$. Recursively solve for the centered $`g_{i+1}`$ with $`2L\mathcal L g_{i+1}=g_i`$. This is a proof construction only. Every supremum norm is at most one. Since the omitted rows applied to $`Vg_{i+1}`$ have norm at most $`\sqrt{K-L}\,b`$, their Gram contribution has norm at most $`\sqrt{\Lambda(K-L)}\,b`$. Thus for $`E_i=\|P_0 Vg_i\|`$,
```math
 E_i\le \tfrac12 E_{i+1}+2L\sqrt{\Lambda(K-L)}\,b,\qquad
 E_L\le \sqrt Z .
```
Iteration gives (1). [Lean 4.19](../lean/UniformTableLayer.lean) checks `UniformTableLayer.centeredInverse` given the drift and centered measure, and `tail` for the last iteration. The subspace and spectral comparisons are handwritten.

### Cost on both branches

Let the [whole coherent detection](paying-for-an-orientation-by-relations-on-the-recovered-tables.md#which-filter-is-paid-for) use a power of two $`P\ge 4\sqrt{L\Lambda}`$ and $J$ repetitions, then copy its decision and uncompute. Assume $`P,J`$ polynomial. Write $`\mathcal U`$ for this isometry including all work and $`|0_c\rangle,|1_c\rangle`$ for the two clean flags. On an eigenvector of eigenvalue $`\lambda`$, its squared distance to each clean flagged copy is twice the probability of the opposite outcome, because the clean amplitudes are $`1-F(\lambda),F(\lambda)`$. The planes for distinct data eigenvectors are orthogonal.

On $`e-w/Z`$, comparison to clean rejection costs in norm at most
```math
 2\|P_0(e-w/Z)\|+\sqrt2\,2^{-J}.
```
Indeed, the input has norm at most one and $`F\le4^{-J}`$ above the band. On $`w/Z`$, comparison to clean success costs at most
```math
 \frac{\sqrt{2J}\,P}{\sqrt\Lambda\, Z}\|Bw\|.
```
For the latter use $`1-F(\lambda)\le JP^2\lambda/\Lambda`$. The loss in squared magnitude of the average phase is an average over pairs of times $`u,v`$ of $`2\sin^2((u-v)\theta)`$, bounded in the mean by $`P^2\sin^2\theta`$. These estimates add to bound the distance from $`\mathcal Ue`$ to
```math
 (w/Z)|1_c\rangle+(e-w/Z)|0_c\rangle .\qquad (3)
```
This comparison keeps the rejected amplitude and the dirty work. It would not follow from a condition on a normalized accepted vector.

For the ring test use the [actual mask coordinates](reading-the-mask-after-erasing-checks-on-a-nonbipartite-switch-graph.md#the-graph-the-seed-and-the-mask-coordinates) of the occupied records. A mode on $k$ tables represents $k$ vertices. Apply one shift phase at the end of the filter and any subsequent processing independent of the distinguished shift, including the inverse filter. This allows arbitrary further dependence on the *other* mask data and work controlled by the mode without changing the queried index. The reference (3) has exactly zero shifted score on good histories. No two of its modes can differ in all $K$ true records. Allowing an orthogonal control to omit the phase still gives zero there. By the [Walsh comparison](reading-the-mask-after-erasing-checks-on-a-nonbipartite-switch-graph.md#a-test-that-does-not-require-a-word-at-the-output), the absolute conditional signed mean for the actual circuit is bounded by twice the distance just obtained plus $`O(M2^{-M})`$. This also applies with a separate fair answer on failure. A gate error budget in norm adds twice that budget.

With $L$ a positive power of $K$, exponentially small $b$ in $L$, and $`J\ge L`$, the bound is exponentially small in $L$ for exact operations or sufficiently accurate synthesis. This holds even for arbitrarily large fixed polynomial degrees in the time and repetition bounds. Elementary block sizes are constant, and the geometric tests use polynomially many controlled reflections, so exponentially small synthesis error requires only polynomially many bits of precision. Round the two inequalities on $`P,J`$ up. This is a restriction on how the actual circuit uses the recovered constraints and the shift. Charge the same trial printing, inactive inputs, both polarities, failure records and whole inverse as in the positive test. No bound is claimed for arbitrary phase labels inserted before the query.

## A growing challenge with all local tables present

Use $n$ old primary data bits, with $n$ independent binary XOR checks each of weight seven. Add two old primary bits $`p,q`$, pinning them to zero and one respectively. For each data bit $`x_i`$ include the proper clause $`(p,q,x_i)`$. Use the $`n+2`$ checks including pins at a legal old width. The old data have a unique solution for every right hand side. These histories are tests of the **new** reader with its entire law. We need no frequency estimate for these histories at the old source. Construct the graph and the signed ring print exactly as in [the parent](when-four-site-switches-carry-the-entire-forced-sign-problem.md#the-old-rows-determine-a-public-graph), with new site names in any order. The graph has clause cliques. The new input has the promised dominant product. Recover all the predicates from its signed clauses. The pair of pins makes every clause automatic, including after the possible bit complements in recovery.

There are $`K=9n+4`$ tables from the unaries, clauses, six gates and one pin per check and the two direct pins. The number $M$ of records is $`34n+6`$. To test a partial choice on $S$, start with the union $U$ of data bits occurring in the affine predicates of its **tables**, using all entry predicates. These include the appropriate prefixes for carry names. Thus $`|U|\le 7|S|`$. Always use the two direct pins. Close $U$ by repeatedly including all seven sites and the equation of any check with at most two sites still outside. Include all checks with zero missing sites too. Test the specified entries for simultaneous feasibility under these equations on the closure. This is ordinary binary elimination. The law of choices on $S$ induced by a uniform solution of its closure is uniform on $`A_S`$, since the complete observed tuples are affine images, labeled injectively by their records. Every solved partial assignment gives one record in each included table. Every local clause passes and each included chain pin has its full row in the closure.

### Small closures

Use $`L=\lfloor n^{1/3}\rfloor`$. Choose checks for which every set of $s$ rows, $`1\le s\le 10L`$, touches at least $`23s/4`$ sites. Existence is shown below. Including a row during closure adds at most two sites. Thus at every stage with $`s\le10L`$ we have $`23s/4\le |U|+2s`$, so $`s\le4|U|/15`$. At the stated small levels the process cannot reach $`10L`$.

Closures nest by monotonicity. For two nested sets of at most $L$ tables, all extra rows in the larger closure are linearly independent on sites **outside** the smaller closure. Indeed every extra row has at least three incidences there, so a nonempty dependent subset of $s$ extra rows would have at least $`3s`$ incidences in columns of multiplicity at least two. Its union has size at most $`7s-3s/2`$, a contradiction. Consequently all assignments of a smaller closure have equally many extensions to a larger one. This proves the uniform restriction hypothesis. Legality is downward closed even at large levels, by nesting.

For $u$ selected data unary tables, close just those $u$ sites first. At most $`4u/15`$ equations were included. Their projection onto the original $u$ sites has dimension at least $`u-4u/15`$, since projection loses at most the number of fresh sites. By extension these projections still occur in the full small level. Therefore $`\ell_S\ge 2^{u/2}`$. Drawing $L$ tables in order without replacement, the conditional chance of a data unary is always at least $`1/20`$ for large $n$. Applying this to $`2^{-u/2}`$ one draw at a time gives
```math
 b^2\le (79/80)^L.
```
Thus the filter fails on this sequence with all the table tests. The failure is in the preparation itself, before imposing any restriction to checking a designated final word. In particular [the needed bound on the difference certificate](paying-for-an-orientation-by-relations-on-the-recovered-tables.md#a-useful-vector-difference) is false for these tests. At the **same** inputs, using all the recovered equations together in Gaussian elimination instead of only those in the current closure gives a verified orientation directly. The checks being discarded by the filter are public.

For context grant the small-subgraph marginal rule of [Kothari, Mori, O'Donnell and Witmer, v1, Theorem 5.12](https://arxiv.org/pdf/1701.04521v1#page=21) on their closure and the [earlier conditional comparison](conditioning-a-common-prime-closure-at-the-original-site-budget.md) on its particular laws. The argument here uses elementary binary extension on a greedy closure. The inverse estimate and the charge for the returned state need more than a consistent assignment of local distributions. We use no sum-of-squares positivity assertion.

### Existence with full rank

Draw $`m=\lceil A n\log n\rceil`$ independent uniform seven-subsets for a sufficiently large fixed $A$. For a nonzero vector of weight $`v\le n/2`$, the probability of an odd intersection with a row is at least $`c v/n`$ for an absolute $`c\gt0`$, by drawing one site in its support followed by six outside. For $`v\gt n/2`$ draw all seven in the support. The same lower bound holds after decreasing $c$. The union bound over weights gives full column rank with probability tending to one, using $`\binom n v\le n^v`$.

For $`r=\lfloor23s/4\rfloor`$ the probability of any bad set of $s$ rows is bounded by
```math
 \binom m s\binom n r (r/n)^{7s}
 \le \big(C\log n\,(s/n)^{1/4}\big)^s
```
with fixed $C$, by $`\binom ab\le(ea/b)^b`$. The sum up to $`10L`$ tends to zero. Take any basis of $n$ rows. It inherits the expansion. In particular the width of the actual printed checks is legal. The preliminary random draw is only an existence proof and is never requested of the reader.

## Finite checks

The [signed program](../experiments/filtering_every_recovered_table_on_the_public_four_site_product.py) at `833010afb` ran two separate controls.

* On $`64`$ bits use cyclic translates of $`\{0,1,4,10,18,23,25\}`$. The $`2182`$ permuted graph vertices recover $`580`$ tables and an invertible system. On all $`167910`$ pairs of tables the exact ranks of both one-table projections agree before and after extending to the pair. Their joint support sizes $`1,2,4,8,16`$ occur $`2278,13311,41185,61696,49440`$ times. This tests the row and observation definitions. It does not assume expansion through $`10L`$ in this finite example.
* To test the filter itself over more levels, group the choices differently. Use even $n$, with each equation containing all data bits except one, still with the two pinned bits and the same clauses. The matrix is invertible since its square in characteristic two is the identity. Take one binary choice per data unary, checking all remaining tables by the same closure rule starting on just the selected bits. At the top compute all other records. Every partial word through $`n-4`$ selected bits is allowed, since each check still has at least three missing inputs. Any larger set closes to all the bits. Here use the $`2n`$ shift coordinates of the data unaries only. The full target has $n$ records.

For the grouped test, permutations in error coordinates fix the empty start and preserve the equations (1) of the row construction. A sector indexed by size $k$ and number $a$ of wrong bits has multiplicity $`\binom n k\binom k a`$ when allowed. On normalized sector sums, the row for $`k,a`$ has parent coefficient $`\sqrt{n-k}`$. The coefficients at children $`k+1,a`$ and $`k+1,a+1`$, when present, are
```math
 -\sqrt{\frac{(n-k)(k+1-a)}{k+1}},\qquad
 -\sqrt{\frac{(n-k)(a+1)}{k+1}} .
```
This follows by including $`n-k`$ possible table choices per parent and the ratio of sector multiplicities. At $`n=8`$ the lifted column Gram matrix agreed on every sector with the action from all $`7744`$ rows and $`1790`$ columns, to below $`10^{-12}`$ in maximum entry. The grouping changes the implementation. It is not used in the growing seven-site proof.

For these last numerical tests use cutoff $`1/(4(n-4))`$, $`J=n`$, and the smallest dyadic $`P\ge 4\sqrt{(n-4)\Lambda}`$ with $`K=n,d=2`$. Compare the sharp low projection of the empty ket, the true geometric filter and the local law through $`n-4`$. Only all-correct subsets and their complements contribute to the sharp projected paired envelope. In the table, the dirty column is probability, and the joint column is norm distance of the **whole** geometric response to (3).

| Data bits | Power | Paired envelope on the sharp component | Dirty work | Joint distance |
|---|---|---|---|---|
| 8 | 128 | 0.111111 | below $`10^{-14}`$ | 0.900020 |
| 16 | 512 | 0.000168700 | 0.215044 | 0.715624 |
| 24 | 1024 | 0.000002416 | 0.007923 | 0.089403 |
| 32 | 1024 | $`1.22\cdot10^{-8}`$ | 0.00002364 | 0.004862 |
| 40 | 2048 | $`6.04\cdot10^{-11}`$ | $`2.96\cdot10^{-7}`$ | 0.000544 |

For the grouped model $`n-4`$ exceeds half the levels for large $n$. The proof of (1) and (3) did not use the half-level condition. For the signed score truncate the reference law again before $`n/2`$, costing exponentially small norm since the squared mass at level $k$ is $`2^{-k}`$. The entries in the table use the untruncated reference. These are floating-point controls, not proofs of decay. The tests and Lean declarations replayed from a clean signed archive of `833010afb` with `--trust=0` and the three standard axioms on the formal checks.

The singular estimate is a limitation of an explicit reader. It does not eliminate high-frequency coherent dynamics, arbitrary nonlinear use of the supplied rows or a second use of the shift. No general conditional or unconditional class implication follows. Priority remains open.
