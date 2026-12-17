# What the positive and integer address tables can imply together

December 17, 2026. BIAS, family 947, r1876. Working proof.

At a proposed address, require both a positive real moment table and a signed integer table. They must have **exactly the same matrix kernel**, even though one table can have negative masses. Respect every congruence at its own modulus. Whenever a polynomial identity holds on all such pairs, read that identity as an equation on Boolean words, add it to the proof and repeat.

**Even these inferences leave the same answer test on the [genuine signed inputs with a unique old word](which-affine-questions-on-the-old-letters-can-change-with-the-address.md).** Use the smaller degree $`d=\lfloor N^{7/20}\rfloor`$. This still permits a growing number $`a=\lfloor N^{1/10}\rfloor`$ of simultaneous affine questions chosen *after* seeing the signed print, up to $`2^a`$ names including arbitrary affine intermediate computations and any of the original signed orders. Both the trial with the actual common guard zero and the version deleting the guarded contradiction are covered.

The distinction between an equation on the tables and an equation on bits is essential. A true word could supply two identical tables of point evaluations. Hence an identity valid on every feasible pair can be used on words. We charge products by their total degree **before** setting entries equal to word monomials. The test does not impose the factorization of all moments into their one-bit marginals on the tables themselves. Even just requiring every singleton in the real table to have zero variance forces each bit to its Boolean value.

For the distinction between local probability and affine integer relaxations compare [*Toward a Uniform Algorithm and Uniform Reduction for Constraint Problems*, Sections 1.1 and 1.5](https://arxiv.org/pdf/2604.06335v1#page=2). We use the [integer reference sign technique](how-many-parity-tables-are-needed-to-find-the-real-pair.md#check-of-the-odd-denominator-step) on one family at a time. The new issue here is to supply enough different integer tables **at the same positive kernel** to test nonlinear implications, including over a composite modulus. Over the integers the independent coordinates of an affine lattice can require division. We show that all their divided binomial products in budget still have integral moments.

## The rule

Use the field and modular inference rules in [the arbitrary precision calculation](why-higher-powers-of-two-still-lose-the-measured-address.md#exact-scope). At any step one may ask for two linear assignments $P,Z$ of mass one to all squarefree monomials through degree $d$, including the constant. The entries of $P$ are real and those of $Z$ are integers. Denote by $`G(P)`$ the real symmetric matrix on all monomials through $`\lfloor d/2\rfloor`$ with entries $`P(x^{A\cup B})`$, and similarly for $Z$.

* Require $`G(P)\succeq0`$ and $`\ker G(P)=\ker G(Z)`$ over the reals. Also require that every event on at most $`\lfloor d/2\rfloor`$ positions has nonzero signed mass exactly when it has positive mass. The zero implication from the positive table follows from the kernel test applied to the indicator. The reverse implication is extra, since an indefinite matrix can have isotropic vectors.
* Both assignments annihilate all exact real equations obtained so far. The signed assignment also annihilates the field equations in the corresponding fields and the congruences modulo their respective moduli, by mapping its integer entries there. Require these tests for multiples by monomials with room under the degree limit as well. All evaluated line coefficients are interpreted in their own rings.
* Give each variable standing for an entry the degree of that entry as weight. First substitute one for both mass entries. For a polynomial $F$ in the table entries let $`F^\flat`$ substitute the corresponding monomial in the Boolean **names** for each entry in either table, and reduce Boolean powers. Use only polynomials of weighted degree at most $d$ before this substitution.

A real polynomial $F$ vanishing on all such pairs gives the line $`F^\flat=0`$. A polynomial in $Z$ alone with integral coefficients that is zero modulo $m$ on all feasible pairs gives $`F^\flat=0\bmod m`$. Field versions on $Z$ are allowed. Failure of feasibility gives a contradiction. There is no claimed efficient decision algorithm for the oracle itself. In subsequent uses the added **word equation** is imposed as a linear condition on entries, with its multiples as above.

Every earlier positive table can have many unknown coordinates. An exact identity on the pair might therefore appear stronger than taking polynomial consequences of the previously derived lines. We prove the result by constructing a whole family of feasible pairs and testing identities on it.


## Simultaneously testing all linear conditions

Suppose the small test (1) [on the held letters](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#a-small-test-before-the-private-changes) succeeds. In the [precision argument](why-higher-powers-of-two-still-lose-the-measured-address.md#the-integer-coordinates-used-for-a-line) use
```math
   T=\lfloor N^{11/20}\rfloor,\qquad
   r=(a+1)d+1,\qquad q=4r+4.
```
The held alphabet still costs $`O(N^{3/10})=o(d)`$ bits. The union bound for the private bits still works because $`(a+1)d=o(T/\mathrm{polylog}(N))`$. We have $`dT=o(D)`$ where $`D=\lfloor h/256\rfloor`$ is the component budget. The coloring proof is unchanged. Use shortest representatives $`r_j`$ for residual classes. Thus a polynomial of degree $w$ only uses classes with representative lengths at most $w$.

Use rational coefficients first. Denote the integer-kernel component map by $`\mathcal R`$, extended linearly. Write
```math
          U_j(f)=2^{-d} C_j(f),\qquad
          V_S(f)=2^{-d} W_S(f)=\sum_j[H_j(S)]U_j(f).
```
Here $S$ ranges over the affine sections of the remaining private bits. With coefficients $`b_p`$ in the ordinary sign expansion of $f$ **without scaling**, we have
```math
         U_j(f)=\mathcal R\left(\sum_{J(p)=j} b_p s_{p+r_j}\right).
```
Brackets denote multiplication acting on components, as in that argument.

For every integral linear functional $`\phi`$ on the component coordinates with $`\phi\mathcal R(1)=1`$, include the following mass-one tables:
```math
      Z(f)=\phi V_S(f),\qquad
      Z'(f)=\phi V_S(f)+2^q\phi U_j(f)
                             \quad (j\ne0).                         \qquad (1)
```
The second term has zero mass. Both evaluations are integral on word monomials. For $`V_S`$ use congruence to the actual sign sum after clearing $`2^d`$, as in the precision proof. For the added term use $`q\ge d`$. Take the full affine lattice $`\mathcal L`$ generated by (1), allowing signed integer combinations with coefficients of sum one.

The following tests by **all** members of $`\mathcal L`$ are exact.

1. For real $f$, vanishing on this family is equivalent to every $`U_j(f)=0`$. Indeed $`\mathcal R(1)`$ is the single unit coordinate at the empty component, so the empty coordinate alone and its sum with any other coordinate suffice as $`\phi`$. Subtract the two evaluations in (1) for each nonzero class. The remaining zero class has $`H_0=1`$. The same argument works modulo odd prime powers on integral lines because both two and the denominators in the sign expansion are units.
2. Vanishing of an integral line modulo $`2^\ell`$ on the family implies $`2^\ell\mid V_S(f)`$ for every $S$ by the first evaluation. This is the precise invariant of that calculation. Conversely this invariant implies $`2^\ell\mid2^r U_j(f)`$ by isolation. Hence the second evaluation obeys it too. This includes the binary prime field.
3. For a line over another field, expand its finitely many coefficients in a basis of their linear span over the prime field. The vector tests in that field are the corresponding prime-field tests on the components. In characteristic zero this uses the integer kernels by change of maps. In characteristic two, substitution at each affine section and reduction use just binary coefficients for Boolean functions.

Thus every current line, including its in-budget multiples, is annihilated by the lattice in the indicated sense. Conversely it suffices to test the diagonalized conclusion on this lattice. We will keep doing this at every inference, using the very same lattice.

## Matching the positive kernel

Use the rational positive moment table $P$ obtained from the zero class with the positive kernels, taking its empty component. A vector in $`\ker G(P)`$ gives a real polynomial with zero expected square. In the positive maps this forces **all** its class vectors to be zero. Change kernels. Multiplication by every monomial through half degree preserves that conclusion, so (1) gives
```math
                     \ker G(P)\subseteq\ker G(Z)
                          \quad(Z\in\mathcal L).
```
The positive table also annihilates all current real equations.

Fix any $`Z\in\mathcal L`$. For an integer $B$ divisible by sufficiently many fixed factors, use
```math
                Z_n=Z+nB(P-Z).
```
Choose $B$ first to clear the denominators of $P$. For odd congruences, the positive empty component is a fixed rational linear combination of coordinates of $`U_0`$ by change of maps. Clear those denominators as well. For the even parts include the further factor $`2^r`$ by the isolation test on $`U_0`$. Thus $BP$ has the required divisibility **simultaneously at every modulus** on all lines with the invariant. The finite-field equations follow by the prime-field test, using arbitrary multiples of this $B$ if desired. Exact equations in characteristic zero hold by change of kernels. Consequently every $`Z_n`$ obeys all the required linear tests.

For all but finitely many $n$ this integer table has exactly the required kernel and support. A minor of full positive rank is nonzero at parameter $`nB=1`$, as are each of the finitely many required nonzero event entries. Use their product. All forced zeros persist by the kernel inclusion, and the common kernel gives the upper rank bound. [SignedTablesOnTheRealMomentFace.lean](../lean/SignedTablesOnTheRealMomentFace.lean) at `a374e9628` checks this nonvanishing step for a chosen minor on any integral progression. One may put the additional nonzero scalars in diagonal blocks.

Also replace $P$ by $`P+t(Z-P)`$ for sufficiently small real $t$. The kernel and positive semidefiniteness persist by positive definiteness on the complement of the common kernel of $G(P)$ and $G(Z)$. The zeros and nonzeros of the small events persist. All real equations remain valid. This gives feasible pairs with independent parameters $t,n$.


An exact polynomial identity $F$ on all feasible pairs therefore gives $`F(Z,Z)=0`$ for every $`Z\in\mathcal L`$. First specialize the polynomial in $t$ to one using the interval of validity. Then specialize the polynomial in $n$ to zero using the infinite progression. For modular identities on the signed table, include the desired modulus and any necessary denominator in the choice of $B$. Thus the identity also holds on $`\mathcal L`$ modulo that modulus. This proves feasibility and the asserted tests on the numerical entries of the lattice. It does not yet imply them on products of word monomials.

## Divided products are integral on the lattice

We need a property of (1) for rational polynomials $`f_i`$ in the Boolean names. Suppose for each $i$ the value $`Z(f_i)`$ is an integer for **every** $`Z\in\mathcal L`$. Charge a positive weight $`w_i`$ at least the degree of $`f_i`$. If $`\sum_i k_i w_i\le d`$, then
```math
                Z\left(\prod_i\binom{f_i}{k_i}\right)\in\mathbb Z
                               \quad (Z\in\mathcal L).               \qquad (2)
```
Here the binomial is the usual falling factorial divided by $`k_i!`$, taken on Boolean names, with value one at order zero. Products are reduced on the Boolean cube.

We give details because merely multiplying integral expectations would not establish (2). Work in $`\mathbb Z_{(p)}`$, the rationals with denominator prime to $p$. Whenever a function of small supports per term has component entries in this ring it can be replaced, **for vector calculations**, by a sum of functions with values in this ring. Lift each indexed entry as a function on its own closed tag, extending arbitrarily by zero on illegal words. Sum the lifts. This returns the original vector by the zero projections on proper subtags. If the original terms used at most $t$ groups, the lifts use at most $`7t`$ each. Indeed each closure has at most $`4t`$ rows and at most $`6t`$ further groups by its defining score. Changing a function in this way inside a product preserves the vector as long as each expanded product of terms fits. This is integer-kernel multiplication applied over the rationals.

All product computations below fit. The number of factors is at most $d$. Their individual terms before lifting use at most $`T+q`$ groups, and a lift may be used twice. Even $`100d(T+q)=o(D)`$. Also, when combining labels of factors, the sum of their shortest representatives and the output representative has length at most $`2d`$. A sign with this total mask and zero residual label costs at most $T$ groups. This remains true for repeated factors and constant terms.

### Odd primes

By taking differences in (1), $`U_j(f_i)`$ has entries in $`\mathbb Z_{(p)}`$ for every $j$ and odd $p$. For a nonzero class divide by $`2^q`$. For the zero class subtract the other contributions from $`V_S(f_i)`$. Write $`A_{ij}`$ for the local lifts of these class vectors. For vector calculations replace each $`f_i`$ by
```math
                     \sum_j A_{ij}(X) s_{r_j}(X)(-1)^{j\cdot u}.
```
Indeed, in the normalized coefficient of a product each collection of labels contributes the product of the corresponding factors times the sign of the sum of the representatives and the representative of the output. The latter sign has zero label and small support as just checked. Thus the lifts do preserve the vector.

The replacement has values in $`\mathbb Z_{(p)}`$ at every $X,u$. Binomial polynomials preserve this ring. For example approximate the input by an integer modulo a power of $p$ exceeding the valuation of the factorial, then compare the two falling factorials before division. Take products and extract the normalized sign coefficients. Averaging over the full binary $u$ costs only a power of two, a unit. The coefficients have local expansions by the preceding support calculation and are pointwise in $`\mathbb Z_{(p)}`$, so their vectors are in that ring by product-basis expansion. This suffices for both evaluations in (1).

### The prime two

By assumption every $`V_S(f_i)`$ is integral. The [isolation lemma](why-higher-powers-of-two-still-lose-the-measured-address.md#one-record-for-every-power-of-two) implies that
```math
              2^{r_i} U_j(f_i)\text{ is integral},\qquad
              r_i=(a+1)w_i+1 .
```
Apply it after multiplying by a common denominator, testing divisibility at the power of two in that denominator, and then cancel. For odd primes we already proved absence of denominators. Only classes with representatives of length at most $`w_i`$ participate in this application of isolation. Thus the price adds to at most $`(a+2)d\le2r`$ in any product we use.


Fix a section $S$. Choose integral local lifts $`B_i`$ of $`V_S(f_i)`$. For any subproduct $g$ with repeats from the budgeted list, let $`g(B)`$ denote the product of the corresponding lifts. We claim
```math
             V_S(g)\equiv \mathcal R(g(B))\pmod{2^{q-2r}} .           \qquad (3)
```
For each class of each factor lift $`U_j(f_i)`$ with denominator dividing $`2^{r_i}`$. Expand the product on the left using these lifts, as in odd characteristic. The weight multiplying a product of class functions is the truncation for the output class times the exact sign of the difference between the representative sum and that output representative. On the right, before replacing the weighted sums by $`B_i`$, the weight is the product of the separate truncated signs. Both weights agree with the same full sign pointwise modulo $`2^q`$. Their difference thus contributes a multiple of $`2^{q-2r}`$ after clearing the denominators of the lifts. All terms used here fit. Replacing the separate weighted sums by $`B_i`$ preserves vectors, proving (3).

In the numerator of the binomial product use (3) term by term. The order of two in $`\prod_i k_i!`$ is at most $`\sum_i k_i\le d`$, by summing the floors after successive divisions by two. Since $`q-2r\ge d`$ the error remains integral at two after division. On the right the corresponding binomial product of the $`B_i`$ has integer values on every unrestricted assignment, giving an integral vector. Thus the first evaluation in (1) is integral at two. For the extra term in (1), normalized class vectors of numerator terms have denominators at two of order at most $`2r`$ by the same class lifts, even before adding $`2^q`$ as a factor. This pays for the factorials there too. Combining the primes proves (2).

## Returning from tables to words

List the nonconstant word monomials in order of nondecreasing degree. Let $y$ be the corresponding table coordinates. Suppose a polynomial $F(y)$ with integer coefficients and weighted degree at most $d$ is zero modulo $m$ on $`\mathcal L`$. Enlarge the lattice by adding all multiples of $m$ in every coordinate. This preserves the congruence. The resulting lattice has full rank, and we can write its points as
```math
                  y=b+A v,\qquad v\in\mathbb Z^l ,
```
with $A$ integral lower triangular with positive diagonal. To construct the columns, at coordinate $i$ restrict to differences zero in all earlier positions. Take a vector giving the least positive integer in position $i$. Successive subtraction of multiples clears any difference. This is the reason to keep the specified coordinate order.

The rational affine form $`v_i(y)`$ now uses only entries of weight at most that of $`y_i`$. Replace entries by their word monomials to obtain $`f_i`$. For every $`Z\in\mathcal L`$ we have $`Z(f_i)=v_i(Z)\in\mathbb Z`$. These are exactly the hypotheses of (2).

Expand $`F(b+A v)`$ in products of the binomial polynomials in $`v_i`$. Weighted degree does not increase by triangularity or basis change. Every coefficient is a multiple of $m$. Evaluate at the nonnegative multi-indices in order of increasing total order. At each such index the corresponding binomial product is one. Every other contributing index is smaller in at least one coordinate and no greater anywhere. This inductively proves the divisibility. Substitute the $`f_i`$ in this polynomial identity. By (2), evaluating the resulting Boolean polynomial at **any** $`Z\in\mathcal L`$ still gives a multiple of $m$. The polynomial after substitution is precisely $`F^\flat`$. This proves the required modular invariant using the linear tests.

For a rational exact identity on the lattice clear denominators and use every modulus. For a real polynomial identity on the pair, first specialize to the diagonal as proved above, then expand the coefficients over a rational basis. The lattice points are integral, so each rational component vanishes there. This gives the exact real conclusion. Prime field identities use integral lifts, and extension fields use a basis over the prime field in the same way.

[BinomialCoordinatesOnTheSignedTables.lean](../lean/BinomialCoordinatesOnTheSignedTables.lean) at `2c6a85977` checks the multivariate triangular coefficient and evaluation transfer (`lower`, `coefficients`, `transfer`). Both Lean files cited here were checked with Lean 4.19 at trust level zero using standard axioms. In particular the Lean transfer takes the binomial expansion and the integral tests of its terms as inputs. The proof of (2), the representation of the lattice and the rest of the induction are mathematical arguments in this record.


## Signed consequence

At a successful small test we have feasible matched tables and an invariant for every asserted conclusion, at every use of the rule. At a failed small test the existing binary and local proof fits under the smaller cap. Thus on the same actual signed measurements the entire support is still the translate described in [the signed comparison](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#the-difference-on-the-two-displays). In particular the absolute signed gap for bounded translation-invariant statistics of that support is at most $`2^{-\Omega(N)}`$. The bound also holds for label-specific responses on the stated menus independent of the measurement coefficients.

The positive and integral tables themselves need not be equal. The argument allows ranks and tests of a shared kernel in the feasibility rule, but does not say that the whole global matrix or every statistic of the clauses agrees at different proposals. It leaves unrestricted readers and the class comparison open.
