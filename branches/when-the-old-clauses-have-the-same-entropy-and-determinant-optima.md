# When the old clauses have the same entropy and determinant optima

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [old kernel comparison](which-old-moment-kernels-can-be-maximal-after-the-aggregate-is-fixed.md) allows maximum rank. A score could instead maximize a continuous function of the entries. On a bounded-degree family, **one and the same set of old local probabilities can maximize every closed local entropy and an entire family of determinants**, even under the full conditional proof test at each proposed address. The determinant optimizer on each specified space is unique as a matrix.

Use the [genuine input](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $c=1$, with $n$ old positions. Use either endpoint or both with one old word. Keep all old clauses and fix the guard to zero, or remove its private contradiction with the markers zero. Allow the [matched real and signed integer tests at adaptive histories](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#the-proof-and-its-budget), including their iterated polynomial identity rule. Set
```math
 N=3\left\lfloor\frac{n-3}{165}\right\rfloor,\qquad
 K=\lfloor N^{1/25}\rfloor,\quad e=\lfloor N^{29/100}\rfloor,\quad
 d=\lfloor N^{7/20}\rfloor,\quad b=\lfloor e/2000\rfloor .
```
Keep the 55-bit encoding of each letter, with all remaining old bits fixed pads. The multiples of three simplify the incidence construction. The results hold at every proposed aggregate, simultaneously except on $`2^{-\Omega(N)}`$ of the measurement draws. The only assumption on those draws is again the support bound $`N/4`$ on every nonempty raw combination. The actual unused shares are still present in every table.

## A bounded-degree source with a unique old word

Choose the planted letter vector arbitrarily. A layer is a uniform random permutation of the $N$ sites grouped into consecutive disjoint triples. A row on sites $i,j,l$ requires the translated sum
```math
                   x_i+x_j+x_l-c\pmod {29}
```
to be in $`\{0,\ldots,7\}`$. Choose $c$ so the planted record has a specified digit in this range. Layers are independent.

For any fixed number $D$ of layers, with high probability
```math
               20|V(J)|\gt39|J| \qquad (1\le |J|\le \eta_D N)
```
for a positive constant $`\eta_D`$. For $j$ particular rows to lie inside $v$ given sites, sampling without replacement within each layer gives probability at most $`(v/N)^{3j}`$. Use the [same expansion sum](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#the-planted-incidence-structure), now with $`DN/3`$ rows. Also any two incidence cycles on at most 16 rows each have disjoint row-site unions with high probability. For a fixed configuration of $t$ distinct rows on $v$ sites the expected number is $`O_D(N^{v-2t})`$ by the same permutation sampling. Overlapping distinct cycles have $`v\le2t-1`$. Delete one row per such short cycle after completing the construction. Each site loses at most one row.

First use ten layers of planted digit zero and ten of digit seven. Fix $`0\lt\delta\lt\eta_{20}/20`$. For a change on $a$ sites with $`1\le a\le\delta N`$, let $t$ count rows in these layers with two or three changed sites. They use at most $`a+t`$ sites, and $`t\le10a`$. Thus $`19t\le20a`$ by expansion. Each changed letter has at least ten incident rows that would reject that change alone. The sets of allowed differences at digits zero and seven intersect only at zero. At most $`3t`$ of the $`10a`$ rejecting incidences can be lost to collisions. More than $a$ distinct rows still reject.

For all larger changes take a sufficiently large further **constant** number of layers with independent uniform planted digits. One nonzero residue change appears at least $`\delta N/28`$ times. Expose the first $`\lfloor\delta N/200\rfloor`$ rows of each new layer. At every exposure a constant fraction of the sites still have this change. Thus the probability of three copies of it, conditional on the preceding exposures, is bounded below by a positive constant depending only on $`\delta`$. Three copies change the sum. At least one of the eight planted digits is lost. The row rejection count therefore dominates a binomial with constant parameter on all these exposures, by sequential coupling. Take enough layers that the probability of at most $N$ rejections for a fixed alternative is less than $`29^{-2N}`$. Sum over all alternatives. The choice of $`\delta`$ used only the first twenty layers, so there is no dependency on the final expansion constant.

After deletion each nonempty change loses at most $a$ of its rejections. Fix an incidence system realizing uniqueness and expansion with the final constant $`\eta_D`$ and the girth above. Degrees are bounded by $D$ and each site retains at least nineteen rows. The old constraints are printed as before, using each forbidden triple and the exact one-letter encodings. This is a proper uniquely satisfiable old input.

## Which probabilities are to be attained?

Use the [coarse closures](which-old-moment-kernels-can-be-maximal-after-the-aggregate-is-fixed.md#the-old-vector) with generators on up to $`2b`$ sites, hence with at most $`20b`$ sites in a closed set. Use uniform weights on the 29 digits and uniform weights on the legal triples. On a coarse closed set $G$ this gives **uniform mass on every legal assignment**. Their number is
```math
                   29^{|G|-|E(G)|}8^{|E(G)|}.                       \qquad (1)
```
Indeed the extension kernel from the empty set has this reciprocal at each such assignment. These marginals define a consistent linear functional on all old polynomials of degree through $`2b`$ and on the individual local tables. We want the old moments through degree $b$ to extend **exactly** to feasible tables under any proposed aggregate, including every gate. It is important to retain all legal assignments, even very rare ones, in the following construction.


## Keep the measurements adjustable without changing small tables

Use the extra base constructions from the old kernel comparison, with no held sites and only the $R$ raw outputs in $Y$. Start by choosing a set $C$ of sites at pairwise distance at least 200. We call these centers. We specify the choice below. Each center and its incident rows form a star. The other two vertices in each such row form a pair, disjoint over all the rows and centers.

Independently at each center draw a label consisting of a uniform digit $t$ and one independent uniform residual $`w_j\in\{0,\ldots,7\}`$ per incident row. If the row shift is $`c_j`$, impose on its pair the sum
```math
                              c_j+w_j-t .
```
Partition the labels into classes. For each digit $t$ put
```math
                (t,0,\ldots,0),\quad (t+1,1,\ldots,1)
```
in the same class. Every remaining label stands alone. These pairs of labels are disjoint and give exactly the same pair sums. Conditional on a double class, the choice inside it is a private fair bit. Each particular double class has probability at least $`2/(29\cdot 8^D)`$, a fixed positive constant.

For a vector of classes contract the pairs and take the full eight-digit law on the surviving rows, as in [the two-threshold argument](which-old-moment-kernels-can-be-maximal-after-the-aggregate-is-fixed.md#two-closure-thresholds). For now do not impose any measurement values. For every coarse closed $G$ its quotient image $G'$ is fine closed. A removed row with two vertices in $G$ lies entirely in $G$ by the strict coarse growth condition on a single outside row.

The law on $G$ before imposing answers is exactly (1). To see why, fix the drawn center labels. The assignments on $G'$ correspond bijectively to the legal assignments on $G$ with its center digits and its internal removed residuals fixed to the drawn values. If only one member of a contracted pair occurs, it is an invertible affine function of the quotient letter. Every other internal row of $G$ survives and there is no new internal row. Thus if $a$ centers and $j$ removed rows lie inside $G$, the counts change by
```math
                 |G'|=|G|-a-j,\qquad |E(G')|=|E(G)|-j.
```
The quotient count is the same for every choice of those labels. Multiplying the reciprocal by $`29^{-a}8^{-j}`$ gives the reciprocal in (1). We have used only the joint marginal on stars meeting $G$, at most $`20b`$ of them.

Two obstacles remain. Most choices of the classes may have **some** singletons. Also the desired measurement equations could bias the private bits.

### Good class vectors

Put $`T=\lfloor N^{11/20}\rfloor`$. Require two properties of the random classes.

1. Every nonempty sum of the raw outputs uses more than $`20b`$ distinct private bits.
2. Every sum of at most $`10d`$ primitive names adjusted by any raw combination with support greater than $T$ uses at least one private bit.

Support is on old letters before contracting. A site with a nonconstant contribution has a neighboring pair of digits where it changes. Its corresponding double class suffices to give a nonzero coefficient there. Apply the [independent mark argument](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#which-long-parities-retain-a-private-bit) with bounded degree. Separate sites by more than 400 steps, keeping a constant fraction of the support. Each selected trial provides a private bit independently with probability bounded below. For the first property the support is at least $`N/4`$. The second property needs at most $`(1+2^K)^{10d}2^R`$ trials, with logarithm $`o(T)`$. Hence there is a fixed spaced set $C$ for which the product law of the classes gives bad vectors probability at most $`\exp(-\Omega(T))`$, by averaging. This argument uses existence after seeing the vocabulary. It incurs no further probability of failure on the public input.

At a good class vector prescribe any raw outputs consistent with the aggregate. The private bits realize them at every formal assignment. Moreover any set of up to $`20b`$ of the bits remains uniform under the conditioning, since otherwise a nonzero combination of raw masks would be supported on that set. This preserves the preceding calculation on each $G$ conditional on its class vector. These are valid bases of the full proof, with a choice of two increments zero or one at each double class and the sole digit at each singleton.

### Erasing only the bad vectors

We need an exact correction. Give each class vector $x$ product mass $`\mu_x`$, with single-star marginals $`\mu_i`$. On the product alphabet define
```math
  L(x,y)=\sum_{|S|\le20b}\ \prod_{i\in S}
                   \left(\frac{{\bf1}_{x_i=y_i}}{\mu_i(y_i)}-1\right).
```
For every function $f$ on at most $`20b`$ stars,
```math
                     \sum_x\mu_x f(x)L(x,y)=f(y).
```
Terms involving another site cancel and the remaining sum expands the normalized indicator of agreement. Every entry is at most $`\exp(O_D(b\log N))`$ in magnitude by the fixed alphabet sizes and minimum masses.

Let $`q_y`$ be $`\mu_y`$ on bad vectors and zero elsewhere. The matrix $`B_{xy}=L(x,y)q_y`$ has absolute row sums at most $`1/4`$ for large $N$. Solve $`u=1+Bu`$ over the rationals. The row bound gives invertibility and $`1/2\le u_x\le2`$. Use masses
```math
                             (\mu_x-q_x)u_x .
```
These are positive precisely on the good vectors. The reproduction identity gives
```math
 \sum_x \mu_x u_x f(x)
     =\sum_x \mu_x f(x)+\sum_y q_y u_y f(y).
```
Thus the corrected masses sum to one and keep every required marginal exactly. Unlike a total variation estimate this preserves equalities on arbitrarily small events.

[KeepingTheSmallStarMarginals.lean](../lean/KeepingTheSmallStarMarginals.lean) at `239b32663` checks the rational solution, the weight bounds and exact cancellation given the reproducing equations. The weighted average of the corresponding positive base tables will be called $`P_0`$. Its old restriction through degree $`2b`$ is the desired uniform functional.


## Add every history without disturbing the old moments

$`P_0`$ by itself need not contain a dedicated witness to every live history. Include all its constituent bases with positive weights in the [full induction](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#one-induction-on-all-histories), along with all the ordinary dedicated bases of that induction. Denote the resulting feasible positive root by $`P_*`$. All the base lattice evaluations used in $`P_0`$ satisfy the resulting guarded lines with their budgeted multiples.

There is a rational mass-one combination $W$ of those latter lattice evaluations agreeing with $`P_*`$ on old moments through degree $b$. Here signed coefficients are allowed. Indeed, restrict the evaluations to these moments, including the constant. If an old polynomial $f$ annihilates all of them, then all the class vectors of $f$ vanish in each of these bases, by the [lattice test](what-the-positive-and-integer-address-tables-can-imply-together.md#simultaneously-testing-all-linear-conditions). Thus $`P_0(f^2)=0`$. On this square $`P_0`$ is exactly the uncontracted uniform law from (1). Its squared norm vanishes only for the zero old component vector, since every relevant legal record has positive mass. To compute the norm one can lift two domains to a common closure of their generating sets, of total generator size at most $`2b`$. The [old kernel direction](which-old-moment-kernels-can-be-maximal-after-the-aggregate-is-fixed.md#the-old-vector) gives $`P_*(f)=0`$. Finite linear duality on the restricted coordinates proves the span assertion. All data are rational and the constant fixes the sum of coefficients to one.

Now use as root
```math
                              P=P_0+t(P_*-W)
```
for a sufficiently small positive rational $t$. It has the old moments of $`P_0`$ through degree $b$. At every history $H$, including the empty one, test the unnormalized matrix obtained by inserting the indicator $`I_H`$. Any kernel direction of the matrix from $`P_0`$ has zero squared norm in **each** of its bases after multiplying by $`I_H`$. Each lattice evaluation in $W$ therefore kills that matrix direction, including against arbitrary other columns in budget. This is the same [guarded kernel argument](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#preserving-the-ordinary-conditional-relation). Hence the matrices of $`P_0-tW`$ are positive semidefinite, by strict positivity on each kernel complement and finiteness. Adding $`tP_*`$ gives exactly the kernels of $`P_*`$, since its mixture already includes all bases of $`P_0`$. The same reasoning works for the larger root matrix.

Live masses and supports are therefore precisely those of $`P_*`$. Every required real equation still holds, including in the normalized conditionals, since the guarded equations hold in every summand. Retain the signed matches of $`P_*`$. They meet all the equations and have the same kernels and supports as the new positive tables. This constructs the required package after closure, without imposing any auxiliary probabilistic relation on the integers.

## Two optimization tests

On every coarse closed set of at most $b$ letters, the law of this root is uniform on the legal records. Indeed every record has an indicator of degree at most $b$ in the one-hot bits. The probability is fixed by the old moments. Every feasible root has an ordinary nonnegative distribution on that same set supported on the legal records, by the local clauses and indicator squares. Thus the constructed root simultaneously maximizes Shannon entropy on each such set. Maximizing a sum with strictly positive weights forces **each** of the marginal laws to be uniform.

For the determinant test take any nonempty family of coarse closed sets, each of size at most $`\lfloor b/2\rfloor`$, including all their coarse closed subsets. In each set $G$ take the subspace of functions on legal records projecting to zero on every proper closed subset, with the uniform positive maps. Use an orthonormal basis there, representing each function by its indicator expansion. Take all these bases together. This is the space generated by all functions on the selected domains, modulo the old zero-vector relations. At our constructed root the moment matrix on this list is the identity, since products use at most $b$ letters and distinct components are orthogonal.

For **every** feasible root, the trace on this list is its size. On a fixed $G$, the bases with indices contained in $G$ give a complete orthonormal basis on its uniform finite domain. The pointwise sum of their squares is the number of legal records, as is seen by using the normalized point indicators and orthogonal invariance. Its expectation is this number under any legal law on $G$. Subtract the sums belonging to the proper component indices, inductively in size. Each separate component thus contributes its dimension. No description of joint probabilities on all the letters at once was needed.

With nonnegative eigenvalues of fixed sum equal to their count, the determinant is at most one, with equality only at the identity. Changing to **any** fixed basis of the same space multiplies determinants by the same positive constant, so the optimizing matrix remains unique. This is a finite version of the constant evaluation-norm test for optimal design. Compare [De Castro, Gamboa, Henrion, Hess and Lasserre, Theorem 4.3](https://arxiv.org/pdf/1703.01777v1#page=8). Here the uniform data on all domains used in the proof have to extend into the conditional signed-clause test, despite the absence of a global solution at a false aggregate.

There is also a stability bound. For any unit direction let $x$ be its quadratic form in the normalized matrix $`G_0`$. Complete it to an orthonormal basis. Hadamard's inequality on the diagonal and $`y\le\exp(y-1)`$ on the other entries give
```math
                          \det G_0\le x\exp(1-x).
```
For the normalized indicator of any local event of uniform mass $`p\gt0`$ in one of the included domains, $x$ is the ratio of the returned probability to $p$. This bounds even changes in the probabilities of individual rare records.

[DeterminantsOnClosedOldLetters.lean](../lean/DeterminantsOnClosedOldLetters.lean) at `60cfa212a` checks the trace subtraction, product bound and strictness. Both Lean files used version 4.19 at trust zero with the standard axioms. The planting, incidence, probability, projection, linear duality and optimization arguments connecting these lemmas to the clauses are mathematical arguments here.

For scores bounded by one using only these optimized laws, matrices or values as the proposal-dependent answers, the [signed difference](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) has magnitude at most $`2^{-\Omega(N)}`$. Permit arbitrary old input processing and adaptive selection of the specified tests held the same in the comparison. Changing a basis, including the use of signed physical coordinates, is allowed when it spans the stated space. The proof gives no assertion for an arbitrary smaller span, for the determinant of the full moment matrix on **all** physical and intermediate names, or for the behavior of an arbitrary solver at a selected maximizing table. The general gap and the class question remain open.
