# The finite optimal reverse moment for complete private-field outputs

On the switched disjoint triples, the optimal worst-switch reverse second moment at **every finite query cap** is the value of a semidefinite program of polynomial dimension in the number of clauses. Its value has a deterministic relative approximation in time polynomial in the input table bit length, explicit clause count and requested precision in bits, for fixed raw and private alphabets. The program includes all row-permutation symmetry sectors. On a two-row slice a test using symmetric amplitudes alone can miss a factor of two in event probability. [Full printed output, private fields and oracle](whole-row-queries-for-the-complete-five-row-output.md)

Let $q=8$, $n$ be the number of disjoint clauses, and $P(y,z)$ the normalized target in reference coordinates. Translation by the unknown switch acts on the raw word $y$. The private label $z$ can be a string of 27 field vectors, each with three entries in $`\{0,1,2\}`$. The exact restoration kernel for the complete physical names and fair anchor costs no further sign queries. Let $K$ be the orthogonal projection in raw counting measure onto Walsh masks with at most $T$ occupied rows, $`0\le T\le n`$. The finite formulas below also hold for a nonproduct table. The polynomial-size reduction assumes invariance under simultaneous row permutations and efficient access to the target type masses, as in the two printed products.

## Matching finite primal and dual

For each $z$ choose a real symmetric matrix $`X_z\succeq0`$ such that $`KX_zK=X_z`$ and $`\sum_z\mathop{\mathrm{tr}}\nolimits X_z=1`$. The covariant output probabilities are exactly $`Q(y,z)=(X_z)_{yy}`$. Indeed a spectral decomposition gives normalized square amplitudes and a mixing rule. The signed Walsh query protocol realizes each component on every switch. Switch averaging an arbitrary adaptive algorithm yields the same form by purification and translation of its amplitudes. Real and imaginary parts can be separated. Convexity of the reverse moment in the proposal therefore gives the exact worst-switch optimum
```math
 C_T(P)=\min_X\sum_{y,z}P(y,z)^2/(X_z)_{yy}.
```
A positive target atom with zero proposal mass has infinite cost. Zero target atoms contribute zero. Independent fair raw outputs and a positive private law give a finite feasible point. The minimum is attained by compactness. For a linear-objective SDP use an epigraph variable $v$ per output with the two-by-two matrix of diagonal entries $v,Q$ and off-diagonal entry $P$ positive semidefinite, then minimize $`\sum v`$.

The normalized dual formula is
```math
 \boxed{\sqrt{C_T(P)}=\max_{u\ge0}\;\sum_{y,z}P(y,z)u(y,z),
 \qquad K\mathop{\mathrm{diag}}\nolimits(u(\cdot,z)^2)K\preceq K\quad\hbox{for every } z.} \qquad (1)
```
Any feasible $u$ satisfies $`\sum Q u^2\le1`$ for every feasible $Q$, so Cauchy–Schwarz proves one direction. At an optimal $`Q_*`$ the one-sided derivative along each segment to another feasible $Q$ is nonnegative. This gives $`\sum Q(P/Q_*)^2\le C_T(P)`$ with the ratio set to zero on zero target atoms. Test this inequality against a single normalized amplitude at any one label. The resulting operator norm bound proves feasibility for $`u=(P/Q_*)/\sqrt{C_T(P)}`$, which attains equality. Equivalently the conditional optima $`C_{T,z}`$ on the normalized slices separate,
```math
             \sqrt{C_T(P)}=\sum_{z:P_Z(z)>0}P_Z(z)\sqrt{C_{T,z}}.
```
An optimal proposal chooses the private word with mass proportional to $`P_Z(z)\sqrt{C_{T,z}}`$.

## Polynomial dimension and bit complexity

Average the dual test in (1) over all row permutations. This preserves the objective for the printed product targets and preserves feasibility, since $`\|\mathop{\mathrm{diag}}\nolimits(u_z)K\|_{\rm op}\le1`$ is a convex constraint. Each remaining variable is indexed by the joint counts of the raw symbols and private letters. For rational affine tests use also a type variable $`s(y,z)\ge u(y,z)^2`$, a two-by-two positive semidefinite constraint. Impose $`K\mathop{\mathrm{diag}}\nolimits(s_z)K\preceq K`$. It suffices to test one ordered private representative for each vector of private counts. Both the number of representatives and the number of variables are polynomial for fixed alphabet sizes.

Here is a rational reduction of every operator inequality to matrices of polynomial dimension. In the cap-frequency basis the matrix to test is $`G=I-K\mathop{\mathrm{diag}}\nolimits(s_z)K`$ restricted to the frequency range. It commutes with permutations $H$ within the equal-label sites of $z$. For each orbit of an allowed mask under $H$, choose a representative $m$. Test the quadratic form of $G$ on the subspace fixed by the stabilizer of $m$. If $G$ has a negative eigenspace, its spectral projection $E$ commutes with $H$. Some frequency basis vector $`e_k`$ has $`Ee_k\ne0`$. A permutation carries $k$ to a representative $m$, and $`Ee_m`$ is a negative test vector fixed by its stabilizer. This proves sufficiency of all the tests.

In a stabilizer test, group the sites by their pair of private letter and reference mask symbol. An unnormalized sum of Walsh basis vectors of each allowed mask type within these groups gives an orthogonal basis for the fixed subspace. Its squared norm is the number of masks in the type. Its value at a raw word is $`q^{-n/2}`$ times a signed integer depending only on the raw type within those same groups. For a group with raw counts $`a_y`$ and mask counts $`b_c`$, that integer is the coefficient of $X^b$ in
```math
                 \prod_y\left(\sum_c(-1)^{c\cdot y}X_c\right)^{a_y}.
```
Multiply across groups. Thus each entry of $q^nG$ in the unnormalized test basis is its known diagonal norm times $q^n$, minus a sum over raw types of their multiplicities times $`s_z`$ and the two signed coefficients. Count compositions and extract coefficients by dynamic programming. The number of groups is at most $27q$ and all counts are at most $n$. The number of arithmetic operations is polynomial in explicit $n$ at fixed alphabets, with integer bit lengths polynomial in $n$. These high-dimensional polynomial bounds are intended as uniform complexity guarantees. [Independent reduced and full matrix checks](../experiments/check_private_query_orbit_compression.py)

For the primal, average each matrix over its label stabilizer and transport it to the other private words of that type. The remaining entries are indexed by counts of the ordered pair of raw symbols at each private letter. In the cap-frequency basis one may instead index by pairs of allowed mask symbols and drop all entries outside the cap. Positive semidefiniteness is checked by the same representative-stabilizer argument. Sums for the raw-word diagonals group a mask pair and the reported raw symbol in each private letter, with explicit multinomial counts and Walsh signs. The normalization and the objective use the private and raw orbit sizes. This is the direct finite primal of polynomial dimension. Symmetry reduction for semidefinite programs via matrix algebras is classical. [de Klerk, Pasechnik and Schrijver](https://ir.cwi.nl/pub/11819/)

For completeness the reduced dual has an explicit Euclidean interior ball of radius $1/16$ about $u=1/4,s=1/2$ in all type coordinates. This follows pointwise before any Gram compression. The constant cap vector gives $`q^{-n}\sum_y s(y,z)\le1`$ on every label. Hence $`0\le s\le q^n`$ and $`0\le u\le q^{n/2}`$, giving an enclosing ball of polynomial logarithmic radius. The target type objectives are rational of polynomial bit length for the native products. Exact rational elimination tests each reduced pencil, including zero pivots, and produces a rational separating vector on failure. A negative quadratic form gives a separating linear constraint in the type variables. The well-bounded-body separation-to-optimization theorem now gives deterministic additive accuracy for (1) in polynomial bit time. Since $`\sqrt{C_T(P)}\ge1`$, squaring a sufficiently accurate bracket gives relative precision $`1+\epsilon`$ in time polynomial in $`\log(1/\epsilon)`$. This computes the optimal value. The query-class representation permits arbitrary amplitude preparation. [Grötschel, Lovász and Schrijver, optimization from separation](https://www.zib.de/userpage/groetschel/pubnew/paper/groetschellovaszschrijver1988.pdf)

## A positive finite control and a missing symmetry sector

For a full-support private example, independently draw a fair private bit on each of two rows. Let the first raw bit match it with probability $15/16$, and draw the two remaining raw bits fairly. Conditional on the private bits, the two mismatches have probabilities $(225,15,15,1)/256$. A label-controlled change of raw names removes the private bits. Discarding the unused fair raw bits preserves the degree cap on these two mismatch bits by restriction of each amplitude to the other coordinates. Restoring fair unused bits attains the converse. At caps zero and two the optima are $12769/4096$ and one. At the interior cap one the exact optimum lies strictly between $1.103782214428$ and $1.103782214429$.

A witness uses the degree-one amplitude $(2+r,1,1,-r)$ at $r=704451932/10^9$. Its normalized square gives a rational primal value. The likelihood ratio of the target to that law, evaluated in the three-dimensional degree-one Walsh basis, gives a dual bound within $`10^{-14}`$ by positive leading-minor tests. The checker also characterizes the exact optimum by a stationary root and checks all 256 positive joint atoms. [Finite primal, dual and circuit support](../experiments/check_finite_private_query_examples.py)

On two rows with the same private label, the difference of the two low-bit Walsh characters is an antisymmetric cap-one amplitude supported entirely on opposite low bits. A symmetric cap-one amplitude has the form $`c+h(y_1)+h(y_2)`$. Its squared density has nonnegative correlation with the product of the low-bit characters, since the only surviving terms contribute $`2|\mathbb E h\chi|^2`$. Thus every symmetric amplitude puts at most half its mass on the opposite event. A dual test equal to $6/5$ there and $1/5$ elsewhere passes the symmetric-subspace inequality and violates the true inequality. Allowing mixtures and symmetrizing their laws preserves optimality. Restricting every individual amplitude to the symmetric subspace can change the answer.

These finite results price access to a known switched family. They leave construction of a uniform passing procedure on the complete SAT reduction image open.

## A necessary query budget at positive temperature

The [strict-fraction theorem](whole-row-query-threshold-for-complete-private-field-moments.md) proves that each registered positive printer has a reverse-moment threshold $`\Theta`$ strictly above its total-variation threshold $`\kappa`$. Its variational supremum is attained at a positive, finite tilt $`s_*`$. For every finite $n,T$ the worst-switch cost therefore obeys
```math
                   C_T(p^{\otimes n})\ \ge\ \exp[s_*(n\Theta-T)].
```
In particular bounded cost requires $`(n\Theta-T)_+=O(1)`$, and polynomial cost requires $`(n\Theta-T)_+=O(\log n)`$. These one-sided bounds leave the sufficiency of the rounded cap open. The wider necessary windows for the zero-temperature laws arise at a different variational endpoint. [Ground-state window and positive-temperature upper comparison](query-caps-on-the-native-private-faces.md)

Write $`J=I-|+\rangle\langle+|`$, $`B_s=e^{-sJ}`$ and $`u_z(y)=\sqrt{p(y\mid z)}`$. Normalize each nonnegative test $`D_z=\mathop{\mathrm{diag}}\nolimits(d_{zy})`$ by $`D_zB_sD_z\preceq I`$. This condition is equivalent to $`D_z^2\preceq B_s^{-1}`$ by comparing a matrix times its transpose in the two orders and applying congruence by $`B_s^{-1/2}`$. Cauchy–Schwarz and the exact inverse give
```math
   (\mathbb E_p d)^2\le \mathbb E_p d^2
    \le \sum_z p_z\langle u_z,B_s^{-1}u_z\rangle
    =1+\kappa(e^s-1).
```
The log of the last expression has derivative $`\kappa`$ at zero and second derivative bounded by $1/4$ at every $s$, since it is the log moment generating function of a Bernoulli variable. Thus the optimized ratio $`2\log\mathbb E_p d/s`$ is at most $`\kappa+s/8`$. Also $`B_s\succeq|+\rangle\langle+|`$ gives $`\sum_y d_{zy}^2\le8`$, so the ratio is at most $`\log(8)/s`$. The strict gap excludes maximizing sequences tending to either endpoint. The remaining $s,d$ lie in a compact set after allowing zero diagonal entries, which are limits of positive tests by convex mixing with $I$. The constraints are closed and their objective is continuous at any maximizing sequence with positive mean. This proves attainment and the explicit estimates
```math
    8(\Theta-\kappa)\le s_*\le\log(8)/\Theta .
```
At the registered penalty the left bound exceeds $`2^{-2319}`$ on either printer.

Now use the maximizing product test on the finite cap. For its switch average, the expected squared test under any proposal is at most $`e^{s_*T}`$, while its target mean on every switch is $`e^{n s_*\Theta/2}`$. This follows by inserting $`e^{-s_*\sum J_i/2}e^{s_*\sum J_i/2}`$ on a cap-supported amplitude. It also supplies a feasible witness for (1) after dividing by $`e^{s_*T/2}`$. For an arbitrary algorithm and a deficit $`b=n\Theta-T>0`$, Markov's inequality gives cost at least $`e^{s_*b/2}`$ on a fraction at least $`1-e^{-s_*b/2}`$ of switches. Thus even sublinear deficits growing faster than $`\log n`$ give superpolynomial cost on most switches. On the published positive eight-letter toy, a rational test already certifies cost greater than $(10/7)^j$ at $40$ rows and $11-j$ queries for every integer $`0\le j\le11`$. [Finite transfer and deficit checks](../experiments/check_finite_private_query_examples.py)
