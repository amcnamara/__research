# Changing the address without changing the rank of the full moment test

December 17, 2026. BIAS, family 947, r1876. Working proof.

**On a family of genuine prints with a unique old word, the maximum rank in the ordinary real moment test on all physical names is the same at every proposed address, through order $`\Omega(\sqrt{n/\log\log n})`$ for old arity $n$.** This includes the rank of the whole tested matrix, with no loss of even one degree to condition on the boundaries of the raw measurement chains. It also holds on all lower orders, and for the dimension of the space of identities in table entries with a total weight bound.

The [first-order determinant comparison](the-determinant-of-all-first-order-signs-in-an-address-trial.md) used a basis of signs which become orthogonal. There is a difficulty in using that argument on products. A product can hold the partial sum of earlier raw outputs while another factor traverses the next chain. At the last site one can combine them into a new partial sum and start traversing the next chain. Following such comparisons all the way around can leave a sign depending on the proposed aggregate. We use **different** operations on the relations according to the first component they miss. Their combination is an involution. There is no need for a common diagonal sign change on the full Gram matrix.

Here the test uses positive semidefinite real moments and the actual clause equations at the specified degree. This result does not assume that the operations preserve the separate signed integer and history tests of the earlier calculation.

## The trial and its degrees

Use the [actual family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$ and the [signed comparison](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress). There are $`n=\lfloor 2^k/k^3\rfloor`$ old positions. The first measurements have $`R=26k(s+2)`$ raw rows with independent fair binary coefficients, $`s=O(\log k)`$. Their totals in groups of $`s+2`$ give the aggregate $z$ when the markers are zero. A proposal fixes those totals and the corresponding later values on the indicated endpoint. One can impose both endpoint displays on a common measured source. Set the guard to zero or remove its private contradiction and keep the unused private bits and the markers zero. Use all the signed old clauses in either case.

For a bit use its sign in $`\{1,-1\}`$. Work on Boolean functions with the multilinear degree filtration, so each sign squares to one. Take any literal polarities and permutations. Through degree $`2D`$ use a real linear functional $P$ satisfying

* $`P(1)=1`$ and $`P(f^2)\ge0`$ for $`\deg f\le D`$,
* $`P(mC)=0`$ for every forbidden pattern indicator $C$ of a printed clause or supplied pin and every monomial $m$ with $`\deg m+\deg C\le2D`$.

Use the complete truth tables of XOR and copy gates. Short clauses have their full proper padding. We can use fixed initial pads for the old encoding and for padding the measurement copies, or include their unpadded equations too. The signs and order do not affect the filtration. We specify a printer with a copy at a zero coefficient, padding independent of the ignored name. Keep all its helpers. On both displays use the same old and raw measurement variables up to aliases, with separate copies of later gates.

For $`0\le j\le D`$ use every monomial of degree at most $j$, including one, in the matrix with entries $`P(uv)`$. Denote the maximum rank over this test by $`r_{D,j}(z)`$. The same rank is obtained using ordinary bit monomials by the invertible filtered change of basis. A second statistic uses polynomials of the entries $`P(m)`$, where $`1\le\deg m\le 2D`$, of weight at most $w$, giving each such entry weight $`\deg m`$. It is the dimension of the subspace vanishing on **every** feasible table. Since this feasible set is convex, its polynomial identities are those of its affine hull. We compare dimensions with the given grading.

Put $`\lambda=\lceil\log_2(R+2)\rceil`$. Choose any number of components $B$ and size $N$ as follows.
```math
 1\le B\le\left\lfloor\sqrt{\frac{n}{55\lambda}}\right\rfloor,\qquad
 N=3\left\lfloor\frac{n-3}{165B}\right\rfloor .
```
Use $B$ separate components of $N$ letters each. In each take the [bounded-degree order-29 planting](when-the-old-clauses-have-the-same-entropy-and-determinant-optima.md#a-bounded-degree-source-with-a-unique-old-word) with 55 bits per site, in any fixed order within the component. The remaining bits are fixed pads at the start. This gives a proper unique old input without making any measurement choices. Each chain traverses the components in order. Include a separate prefix even at a zero coefficient.

For some absolute $`\delta\gt0`$, with probability at least $`1-\exp(-\Omega(N))`$ over the measurements, every proposal is feasible and the two statistics are independent of $z$ for
```math
     3\le D\le\delta N/\lambda,\qquad 0\le j\le D,\quad j\lt B,\qquad
 0\le w\le 2D,\quad w\lt B .
```
Taking the largest $B$ and small enough $`\delta`$ gives $`2D\lt B`$ and the full-order result stated above. At fixed $B$ feasibility and the lower-order comparisons go up to test order $`\Omega(n/\log\log n)`$. We allow the exhaustive moment test in the comparison, with no polynomial clock assumption on solving it.

## An operation with two boundary signs per raw row

Fix one component. Its internal positions are its old bits and the raw measurement prefixes **strictly** between the incoming and outgoing boundaries. The last update of a row therefore writes a boundary variable. The boundaries stay in the outside algebra. Write $`a_r,b_r`$ for the incoming and outgoing sign in row $r$. Locally strip off the incoming factor from each interior prefix. Call the resulting bits and old bits local names. Write $`y_r`$ for the prescribed change, so
```math
                            (-1)^{y_r}=a_r b_r .
```
We will use a positive local functional $`L_y`$ for every full vector $y$. We need control of how its entries vary with these bits. Pointwise positivity separately at every $y$ would not be enough.

Use the [private changes](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#making-many-private-changes-at-once) with no held letters. In detail, take spaced centers at mutual distance at least 200, fix a base digit at each, and let it vary by an independent increment of zero or one. On each row through the center fix the other pair's sum so the translated base sum is zero. The pairs are disjoint and their equations allow both increments. Contract each pair to one formal letter with the appropriate affine labelings. Take the surviving triples with their allowed translated sums zero through seven. Every local name now has the form, in bits,
```math
                        f(X)+h\cdot u ,
```
where $X$ are the quotient letters and $u$ the private increments. The function $f$ is a sum of one-letter functions and a constant. The total row changes similarly have form $`F(X)+Au`$. Use $`h_p,f_p`$ for the mask and function of a parity $p$ of local names. A product of signs is indexed by this same parity.

Let $`h_0=\lfloor\eta N\rfloor`$ be the expansion horizon of the planting. By the [quotient count and uniform extension maps](which-old-moment-kernels-can-be-maximal-after-the-aggregate-is-fixed.md#two-closure-thresholds), there is a linear expectation $L$ on sums of local functions on the quotient with the following properties. For terms involving up to $`h_0/256`$ groups it uses the empty component of the uniform maps. It agrees with honest laws on each sufficiently small closed domain, supported on legal assignments. It is positive on squares of sums of terms of individual support at most $`h_0/1024`$, by orthogonality of the [closed components](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#what-a-low-degree-zero-means). We will only need these facts with slack. Set $`T=\lfloor h_0/10000\rfloor`$.

### Two simultaneous requirements

First, for every parity of at most $`2D`$ local names adjusted by any sum of full component rows, if the adjustment uses a row $r$ for which the parity uses **no** internal prefix, its support on the physical letters before any contractions exceeds $T$. Indeed the still fresh row $r$ contributes independent fair binary coefficients. Compare the digits zero and one at each site. The probability of support at most $T$ is exponentially small in $N$, for each fixed choice of positions and adjustment. For the second requirement, choose the spaced centers so that **every** such adjusted parity with support above $T$ sees at least one private increment. Here we allow every parity of at most $`2D`$ local names and every adjustment, whether or not a row was omitted. For any one long support the [independent mark argument](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#which-long-parities-retain-a-private-bit) costs at most $`\exp(-\Omega(T))`$ in failure probability, using the bounded degree. In particular $A$ has full row rank, by applying both requirements to the empty parity with any nonzero adjustment.

Both counts use at most $`CNR`$ local names for an absolute constant $C$. The number of tests is bounded by
```math
             2^R \sum_{\ell=0}^{2D} \binom{CNR}{\ell}
             \le 2^R\left(\frac{3CNR}{2D}\right)^{2D}.
```
The logarithm at $`D=\lfloor\delta N/\lambda\rfloor`$ is at most $`O(\delta(1+\log(1/\delta))N)+o(N)`$. Use this largest $D$ for both counts and take $`\delta`$ sufficiently small. The factor $`\lambda`$ in the degree bound pays for the increasing number of chains. Sum the first failure probability over the $B$ components. The second calculation needs only existence after the draw. All choices work simultaneously for the smaller degrees.

### Local evaluation

Prescribe $`Au=y+F(X)`$. For each formal $X$ average uniformly over its private preimages. If $`h_p`$ is not in the row span of $A$, a local monomial with parity $p$ averages to zero. Otherwise write $`h_p=A^\top t`$. The conditional sign is
```math
                (-1)^{t\cdot y}(-1)^{f_p(X)+t\cdot F(X)} .           \qquad (1)
```
The second sign has support at most $T$ on the quotient by our choice of centers. Apply $L$ to it. This defines $`L_y`$ by linearity through degree $`2D`$, including $`L_y(1)=1`$.

All internal constraints hold under $`L_y`$ with the available multipliers. To see this, fix incoming signs and take outgoing signs given by the change $y$. On the formal substitution all prefix updates including the final one are identities, as are the one-site gates. Rows through centers hold at both choices. A surviving row is imposed on its three quotient letters. For its verification take the product with a monomial. If that multiplier averages to zero, the row uses no private bits and the average stays zero. Otherwise take the common closure of the row and the support in (1), of size within the slack of the local extension result. The row holds on the entire legal domain there. Fixed pads can be treated as constants for the local equalities they encode, or both signs of the padding literal can be left in the proper clauses. In the latter case the unpadded relation already vanishes. For identities proved by formal substitution the evaluation of the sum is unambiguous, since $L$ acts linearly on sums of these functions.

### Coherent phases at no extra degree

For products up to degree $D$ group the local monomials by their mask modulo the row span of $A$. Distinct groups are orthogonal for $`L_y`$. Within one group choose a reference $`p_0`$ and set $`h_p+h_{p_0}=A^\top t_p`$. Use $`p_0=0`$ in the group containing one. Put $`M_{pq}=L_0(pq)`$, using parity labels also for sign monomials. In each group
```math
                     L_y(pq)=(-1)^{(t_p+t_q)\cdot y} M_{pq}.         \qquad (2)
```
The matrix $M$ is positive semidefinite. On a group, use the second sign in (1) for each difference $`p+p_0`$. Its Gram matrix under $L$ is the block of $M$ since the reference signs cancel. Each term has support at most $T$. This also shows positivity at every $y$ by (2).

There is a freedom in (2). Translate every $`t_p`$ of one group by the same vector. On row $r$, any two monomials in that group using no internal prefix of $r$ have the **same** phase bit there. Otherwise $`p+q`$ with adjustment $`t_p+t_q`$ has large support by the first requirement and zero mask by definition, contradicting the second requirement. Therefore choose a translation separately at each row so that the adjusted bit $`t_{p,r}`$ is zero whenever $p$ uses no such prefix. In the group of the constant this preserves $`t_0=0`$.

Restore the incoming signs. If $p$ uses $`q_r`$ prefixes in row $r$, the row factor in its Gram representation is
```math
                 a_r^{q_r}(a_r b_r)^{t_{p,r}} .
```
It uses zero boundary signs if $`q_r=0`$, one if $`q_r=1`$, and at most two otherwise. Thus the product $`U_p`$ of these factors costs at most the number of interior prefix occurrences. This is a bound on **each side of a square separately**. Just expanding a general conditional answer on the $R$ boundary pairs could lose this bound.

## Positive projections on the full print

Let $`Q_i`$ replace the internal positions of component $i$ by this local expectation with its own incoming and outgoing boundary values. Leave every other variable, including the boundaries, unchanged. This defines a linear map on functions through degree $`2D`$. It is the identity on functions independent of the internal positions. For an internal monomial $p$ through degree $`2D`$, its image is zero or a scalar times one boundary product of the preceding kind, by (1) with the zero reference. The same unused-row argument applies against the empty parity. Thus degree never increases. The operation commutes with multiplication by outside variables when the terms fit. The $`Q_i`$ commute and are idempotent, since even shared boundaries are left alone.

For a monomial of degree at most $D$ write it as $`m_p p`$ with $`m_p`$ the outside part and $p$ the interior part, restoring the incoming signs on the latter. We may index by the whole monomial, repeating local indices in $M$ as necessary. For a linear combination $`f=\sum_p c_p m_p p`$ put $`v_p=c_p m_p U_p`$. By (2), now as functions of the **actual outside signs**,
```math
 \begin{aligned}
         Q_i(f^2)&=\sum_{p,q} M_{pq}v_p v_q,\\[0pt]
         Q_i(f)&=\sum_p M_{p0}v_p .
 \end{aligned}                                                     \qquad (3)
```
Here the constant index $0$ may be adjoined before repeating the entries. The first formula uses products of local signs with their possibly repeated factors canceled. The incoming sign exponents agree modulo two. For the second formula the phase at zero in its group is zero. Both $M$ and $`M-M_{\cdot 0} M_{0\cdot}`$ are positive semidefinite since the constant has norm one. Factoring them in (3) gives sums of squares of degree at most $D$ per square root, because every $`v_p`$ has that bound. For any permitted positive outside functional $P$,
```math
                  P Q_i(f^2)\ \ge\ P((Q_i f)^2)\ \ge\ 0.             \qquad (4)
```

The functional $`P Q_i`$ is feasible at the same proposal whenever $P$ is. Equation (4) deals with positivity. For an outside clause, pull the clause out of the local average and use degree preservation on the multiplier. For an inside clause use the local calculation, with both boundary values left arbitrary. This includes the last edge writing each outgoing boundary and the first edge reading the incoming one. Source clauses not involving the measured chains are either local old constraints, outside constraints, or fixed by the supplied pins. A zero-coefficient copy in the later circuit has no argument in the interior. All these assertions persist if the later fixed display equations are also imposed by substitution.

[BoundaryFactorsOnMeasuredPrefixes.lean](../lean/BoundaryFactorsOnMeasuredPrefixes.lean) at `d03bc0fe1` verifies the rowwise correction, its count, and the positive contraction for a factored matrix and any permitted degree subspace.

## Changing the proposal

Compare $z$ and $`z'`$ at the very same print. Choose a bit vector $v$ on the raw rows whose group totals equal $`z+z'`$. For component $i$ change the outgoing boundary signs by $`(-1)^{v_r}`$ and propagate those changes through **all subsequent** prefixes. Change each partial aggregate by the corresponding partial sum. Change every later fixed bit to the value for the other specified display. This is coordinatewise sign multiplication, even on outputs of nonlinear gates, since these later inputs and outputs are fixed on the trial. No old letter changes in this sign operation.

Write $`T_i`$ for that involution on outside functions, and $`S_i=T_i Q_i`$. Thus the incoming boundary in the local expectation is unchanged and the outgoing one uses the adjusted signs. For $P$ feasible at $`z'`$, the functional $`P S_i`$ is feasible at $z$, and conversely. The square argument (4) holds with $`S_i`$ by applying the outside sign change to the factors. Internal equations still hold for arbitrary boundary data. Outside copy and XOR equations on varying names map to their corresponding equations since the sign changes respect their updates. On the fixed part, any required forbidden pattern is excluded by at least one fixed bit. Its pin can be used with the remaining factors and multiplier within degree. The trial pins themselves transform exactly. The same proof works when using only the genuine old clauses and the remaining measurements after deleting the private contradiction.

In particular every proposal has a feasible table. In this existence argument start at the true word, where the point evaluation is feasible, and apply one such operation. Neither the word nor a table built from it is supplied to the score.

On all polynomials in range the operators satisfy
```math
 Q_i S_i=S_i Q_i=S_i,\qquad S_i^2=Q_i,\qquad Q_j S_i=S_i Q_j .         \qquad (5)
```
For the first two identities use that the image of $`Q_i`$ uses only outside names. For $`j\ne i`$ the sign change either leaves component $j$ alone or multiplies **both** boundary signs and every prefix sign in each changed row by minus one. The latter leaves the change $y$ in that component fixed, giving commutation with $`Q_j`$. No commutation of the different $`S_i`$ is required.

## Matching nullities

Let $`V_j`$ be the degree at most $j$ space on the physical cube. In it let $`K_z`$ be the intersection of all the Gram kernels at the proposal. There is a table with exactly this kernel. Choose finitely many giving the intersection, by finite dimension, and average them. Positivity identifies its kernel with the intersection, and all constraints in this test are convex. Thus
```math
                 r_{D,j}(z)=\dim V_j-\dim K_z .
```
By (4) and its changed version, $`Q_i K_z\subseteq K_z`$ and $`S_i K_z\subseteq K_{z'}`$. Indeed for any feasible target table the tested square of the image is at most the original square evaluated at a feasible source table. Both inclusions also hold interchanging the two proposals.

Every basis monomial of $`V_j`$ misses the interior of at least one component since $`j\lt B`$. Hence $`\prod_i (1-Q_i)=0`$. In a fixed order put
```math
                    U=\sum_i S_i\prod_{h\lt i}(1-Q_h).
```
Equation (5) gives zero cross products in the square. The sum of diagonal products telescopes to
```math
                  U^2=1-\prod_i(1-Q_i)=1 .
```
This involution maps $`K_z`$ to $`K_{z'}`$ and back. The maximum ranks agree.

For the statistic on identities, work instead with polynomials in formal table entries, with the given weight bound. Each operator on monomials acts by substitution, replacing $`P(m)`$ by the linear expression obtained after applying the operator to $m$, putting the mass entry equal to one. Degree preservation gives weight preservation in the sense of an upper bound. The operator laws (5) still hold. The vanishing spaces of identities have the required inclusions simply by transport of feasible tables. Every product of entries in range misses an interior in the union of its factors, by $`w\lt B`$. The identical involution argument gives the dimension comparison.

[SwitchingAComponentInsideTheMomentTest.lean](../lean/SwitchingAComponentInsideTheMomentTest.lean) at `17b9cd75c` verifies the involution and the equality of dimensions from the operator identities, spanning and inclusions. Both Lean checks used 4.19 with trust zero and standard axioms. The probabilistic construction, the interpretation on the actual raw and late names, and the passage to the two statistics are arguments here.

## Scope on the signed score

Use the same print and coins in the two experiments. Any bounded score in $`[-1,1]`$ using the proposal only through these rank and dimension answers has
```math
                         |\Delta|\le 2\exp(-\Omega(N)).
```
This allows choosing among the covered orders adaptively by earlier responses. The exceptional event is on the raw measurements alone, simultaneous in every proposal. The bound remains exponentially small after conditioning on the genuine promise of probability bounded below.

The proof does not transport a true old word to a true word at a wrong address. Its operations map feasible linear functionals. Nor does an involution between kernels imply a common kernel, a common determinant optimum on products, or equality of the value of a chosen linear objective. Reading entries chosen from the print, or searching for witnesses, remains outside this bound. No unrestricted conclusion follows.
