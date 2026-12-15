# One retained qubit helps when the report is just the number of failed clauses

**Result.** A connected formula of 24 distinct unweighted signed triples on seven bits has a unique satisfying word. In the one-target preparation below, a first operation retaining one qubit gives verified success $0.977458174706$ to twelve places. Any complex scalar phase with the same input has success at most $0.977433915279$ rounded up. The gap is strictly greater than $1/44000$. The formula has three occurrences of the target and seven different counts. Both numbers are minimal for a gap in this unique-word model. A second example with 27 clauses uses both signs of the target.

## Access and prior comparisons

Use the [one-report preparation](preparing-a-signed-witness-from-the-failure-pattern-alone.md#which-operation-sees-the-controls) with a designated target bit. Start uniformly on all original bits with positive amplitudes. The first operation preserves the word and produces a unit work vector $`v_j`$ depending only on the **ordinary total** $j$ of failed clauses. A scalar assigns one complex number of modulus one to each count. Temporary computation must be cleared or included in the stated work. The second unitary commutes with Pauli $X$ on the target. Within each of its two sectors the entire remainder, including all the other input bits and work, can be changed jointly. Measure and test the original word and optional final pin. No postselection or replacement of the measured word is allowed. Preprocessing knows the public formula. This is a constraint on preparation, even when the answer is easy to find.

On $N$ assignments of the remaining bits, put one undirected edge per assignment between the two counts obtained by flipping the target. Include loops and multiplicity. Use real dot products of real and imaginary coordinates. The minus probability and best possible verified probability at that minus probability are

```math
 q=\frac{1}{2N}\sum_{ij\ \mathrm{edges}}(1-v_i\cdot v_j),
 \qquad A(q)=\tfrac12+\sqrt{q(1-q)} .
```

This follows by taking the target difference and applying the [sector erasure formula](testing-when-scalar-phases-suffice-for-independent-signed-reports.md#reduction-to-a-plane). For the matching upper bound the solution is unique. For attainment send the conditional vector in each nonzero sector to the correct remaining word with the work zeroed, including the relative sign of the target answer. This is permitted separately in the two sectors. All phases see the same count before this step. The optimization compares the raw success **before** any iteration of the verifier.

[Hogg's conflict phase, section 4.2](https://arxiv.org/pdf/1105.5459#page=10) already gives certainty under a suitable distance report. The present comparison allows an arbitrary phase function. [Montanaro, thesis section 6.4.1](https://people.maths.bris.ac.uk/~csxam/papers/thesis.pdf#page=72) considers a conflict oracle hiding longer clauses and an unknown assignment. Here the signed input is public and proper triples are required. Searching also under rank-constrained Max-Cut and extreme Gram dimension matters. The [wheel of Bhardwaj and Narayanan, preprint version 1, Theorem 4.1](https://arxiv.org/pdf/2610.34324v1#page=6) gives the [earlier arbitrary-label comparison](testing-when-scalar-phases-suffice-for-independent-signed-reports.md#why-individual-clause-names-matter). The graph on our positive counts is the already known $`F_3`$ of [E.-Nagy, Laurent and Varvitsiotis, Theorem 4.2, version 2](https://arxiv.org/pdf/1205.2040v2#page=19). Their result concerns general objectives on that graph. The test here requires particular **positive integer edge multiplicities produced by actual unweighted clauses**, a unique solution, and a probability below the half point where $A$ stops increasing.

## Two sharp requirements

**At least seven counts.** Zero is a leaf in the count graph because exactly one word satisfies the formula. Delete that leaf. Any optimum on the remaining graph extends optimally to the leaf by an antipodal vector. If at most five vertices remain, there is a planar maximizing Gram representation. For instance, [Theorem 5.1 in the same paper](https://arxiv.org/pdf/1205.2040v2#page=27) excludes the two required six-vertex minors. Directly, choose an extreme optimal unit-diagonal Gram matrix of rank $r$. The row vectors of a full-rank factor have outer products spanning the real symmetric matrices of order $r$. Otherwise small perturbations of the identity in both signs along an orthogonal symmetric direction split this Gram matrix. Thus $`r(r+1)/2\le5`$. A plane gives complex phases. Continuously moving their angles from zero reaches any smaller desired minus probability, including half if necessary.

**At least three occurrences of one sign.** If each polarity occurs at most twice, changing the target alters the count by at most two. The graph is a subgraph of the square of a path, allowing parallel edges. This is the chordal situation of [Theorem 5.4](https://arxiv.org/pdf/1205.2040v2#page=28) for paths with at least six vertices. Any triangle uses three consecutive vertices and its two extremes cannot have a second common neighbor. Thus it contains no $`F_3`$.

There is a direct construction in this case. Fill unused count positions by arbitrary unit vectors. Walk down the path preserving each consecutive dot product. At each new vertex choose its perpendicular component relative to the preceding vector opposite to that of the vertex two positions back. The new distance-two dot product is minimal subject to the two already specified consecutive products, by Cauchy–Schwarz. Either perpendicular direction works when the old residual vanishes. No longer edge needs checking. The planar realization can therefore only increase $q$. Again interpolate down to half if needed.

## The signed inputs

The [literal arrays](../experiments/retaining_work_on_the_actual_count_of_failed_signed_clauses.py) `THREE` and `BASE` are the complete certificates. Name seven is the target before renaming. The first has these three target clauses, written as signed names.

```text
(-7,6,1)   (-7,6,-2)   (-7,6,-3)
```

The second uses four.

```text
(6,-1,7)   (6,-2,7)   (6,-3,7)   (6,3,-7)
```

Each input has all four clauses $`(-6,\pm1,\pm2)`$, so the sixth bit must vanish on a satisfying word. The other 17 or 19 clauses supply the background counts. One way to find them is to prescribe a histogram for each absolute count difference, then select distinct proper background rows by Boolean constraints on their sums. In the first case the three firing indicators are fair and independent when bit six is zero. Among 64 control words the nonzero lengths one through three occur 12, 12 and 4 times. In the second case the difference up to sign in that branch is $`x_1+x_2+2x_3-1`$, giving 12, 8 and 4. The search used a finite constraint solver. Verification only needs the printed arrays.

On each array enumerate all 128 words. The sole solution is the all-zero word. The nonloops consist of a single edge between counts zero and one and the nine edges below. Each row gives central labels $`i,j`$, a third label $k$ and the weights $`(d,a,b)`$ on $`ij,ik,jk`$. The final columns give the central dot product to be realized.

| Count triple | 24 clauses | 27 clauses | Dot on 24 | Dot on 27 |
|---|---|---|---:|---:|
| $`(2,3,1)`$ | $`(3,4,4)`$ | $`(1,1,1)`$ | $-1/9$ | $-1/2$ |
| $`(2,4,5)`$ | $`(2,3,3)`$ | $`(1,1,5)`$ | $1/8$ | $-1/10$ |
| $`(3,4,6)`$ | $`(1,1,6)`$ | $`(4,3,6)`$ | $-1/12$ | $-11/16$ |

At counts one through five the loop multiplicities are $`(3,12,10,10,1)`$ and $`(2,11,13,10,4)`$ respectively. There are no other edges. The counts and the unique word are unchanged up to the corresponding bijection on words under site permutations, individual sign reversals and row shuffles. The experiments place the target at name one and use both query signs.

## Sharp vector value and a certified scalar deficit

For one row write $`x=v_i\cdot v_j`$. Minimizing the weighted sum of edge dot products over the third unit vector amounts to placing it opposite $`a v_i+b v_j`$. The resulting minimum and its unconstrained critical point are

```math
 D(x)=d x-t,\qquad t=\sqrt{a^2+b^2+2abx},\qquad
 m=ab/d,\qquad x_*=\frac{m^2-a^2-b^2}{2ab}.
```

In every row $`-1\lt x_*\lt1`$ and the table gives this value. The difference from the minimum obeys

```math
 D(x)-D(x_*)=\frac{(t-m)^2}{2m}
 \ \ge\ \frac{2md^2}{(a+b+m)^2}(x-x_*)^2 .
```

Indeed $`(t-m)(t+m)=2md(x-x_*)`$ and $`t\le a+b`$. The three central dot products $`x,y,z`$ have Gram determinant $`1+2xyz-x^2-y^2-z^2`$. At the optima it is $5015/5184$ and $1271/6400$ respectively. All two-by-two principal minors are positive too. Thus the three central vectors exist in real dimension three. Choose the three remaining vectors independently as above, then the count-zero vector antipodal to count one. These choices are globally optimal. A real unit vector $`(a,b,c)`$ can be stored in **one qubit** as $`(a+ib,c)`$ while preserving every real dot product.

Including the leaf, the minimum sums of nonloop dot products are $-17$ and $-297/20$ with respectively 28 and 24 nonloops. Consequently the two optimal minus probabilities are $45/128$ and $777/2560$. Even if every nonloop were antipodal the probabilities would be at most $28/64$ and $24/64$, so the verifier score is strictly increasing on both feasible ranges.

A scalar phase forces determinant zero because its real dimension is at most two. On the 24-clause instance the sum of squared deviations from the three displayed central optima is at least $`(3/8)^2`$. Otherwise all three absolute dots are less than $1/2$, giving strictly positive determinant. Each coefficient in the quadratic bound is at least $12/169$. Divide by $128$ to obtain a minus deficit of at least $27/346112$.

On the 27-clause instance the coefficients are $`2/9,10/121,64/81`$. A total weighted deficit below $1/1800$ would put the deviations within $`1/20,1/12,1/36`$ respectively. Then the absolute dots are at most $`11/20,11/60,103/144`$, also forcing positive determinant by substitution of the worst signs. The minus deficit is at least $1/230400$.

On the interval from zero to an optimum $`q_*\lt1/2`$, the decrease in $A$ is at least $`1-2q_*`$ times the decrease in $q$. This follows by rationalizing the difference of square roots, whose sum is at most one. The two strict verified gaps therefore exceed $1/44000$ and $1/600000$ respectively. The bounds compare even with random choices of the entire scalar-phase circuit.

## Verification, padding and costs

The optional growing control adds a private name $z$ at a time. For each new name choose eight different unordered pairs from the six nontarget sites. On each chosen pair $`a,b`$ include all four rows $`(-z,\pm a,\pm b)`$. All rows remain distinct. This forces $z$ to zero and contributes exactly eight failures when it is one, for every assignment of the pair sites. The extra 32 rows per site implement an effective weight by distinct clauses. The sharp small examples require no padding.

For each fixed padding string the count graph is translated by eight times the number of erroneous added sites. Every bound applies separately and averages over the padding strings, since the target minus probability is calculated before the mixer. A single state table indexed by the **total count modulo eight** attains the optimum in every translation. The response is therefore independent of the padding, which remains uniform and can be reset separately. This extension gives arbitrarily long connected inputs at the same constant gap. It does not amplify the gap.

From signed rows alone the reader identifies the unipolar nontarget names, checks all eight groups of four sign variants per such name and recovers their required bits. It tries all 128 assignments on the remaining seven sites, checks the counts and obtains the word. The classical solution costs just this scan and the final verification. For a quantum preparation, reversibly count the failures and condition a one-qubit unitary on the result. For a normalized column $`(a,b)`$ the second column can be $`(-\bar b,\bar a)`$. Clear the count and its computation. In each target sector the remaining six original controls and that qubit have dimension 128. A Householder reflection with a scalar correction sends their known conditional vector to the required address and clean qubit. Control these two blocks in the target $X$ basis. Signed Hadamards on padding and a final computational readout finish the procedure. The inverse reverses these operations. For the scalar upper bound even a joint erasure across the core and all padding is allowed.

An ordinary reversible counter needs at most $`O(M\log M)`$ gates for $M$ clauses with direct local wiring. Here three low bits also suffice. The fixed-dimensional unitaries have constant ideal size. [Finite synthesis as in the signed comparison](preparing-a-signed-witness-from-the-failure-pattern-alone.md#cost-and-checks) can use operator errors summing below $`10^{-8}`$ to preserve the strict gaps. Prepare the column on the retained qubit conditioned on the count, keeping the count computation exact. The table and erasures use the known public answer. None of these trials discovers an unknown word faster than the reader.

| Original clauses | Scalar upper | Qubit | Four clock bins | Named failures |
|---:|---:|---:|---:|---:|
| 24 | 0.977433915279 | 0.977458174706 | 0.640432054699 | 0.996078370825 |
| 27 | 0.959774058391 | 0.959775913224 | 0.485820816104 | 1 |

The upper bounds are rounded upward. Both signs passed with the same probabilities, and all dead pins gave zero. The fourth-root phase $`i^j`$ with optimal sector erasure has minus probability $5/16$ and $1/4$. With the full named failure pattern, the nonloops split into two colors so opposite phases give minus $7/16$ and $1/2$. In the latter instance eight of the forty equal-count pairs actually have different named reports. The [four-bin clock](preparing-a-verified-witness-from-the-signed-public-input.md) retains the failed branches and costs up to seven attempts or inverses plus checks and reflections. This is a comparator only. The proved advantage concerns the raw preparation.

The [checker](../experiments/retaining_work_on_the_actual_count_of_failed_signed_clauses.py) recovers both formulas without chart metadata. It evaluates every raw word through ten sites, every one-qubit block, both sector inverses and the full verifier on all core outcomes. At 135 sites it checks every core address at three padding settings with the signed 4,120 and 4,123 rows. Padding contraction at that size is analytic. The [Lean calculation](../lean/SignedCountWorkGap.lean) covers the planar determinant, interior values, triangle bound, deficits and arithmetic. Eight declarations pass Lean 4.19 at trust zero using `propext`, `Classical.choice` and `Quot.sound`. The graph realization, quantum argument and literature transfer are outside Lean.

```sh
python3 -B experiments/retaining_work_on_the_actual_count_of_failed_signed_clauses.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SignedCountWorkGap.lean
```

The count comparison leaves unrestricted quantum SAT search and the conditional objective under $P=BQP$ unchanged.
