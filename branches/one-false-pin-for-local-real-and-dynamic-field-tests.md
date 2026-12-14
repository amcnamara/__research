# One false pin for local real and dynamic field tests

There are uniquely satisfiable [fixed prime-thirteen prints](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md) with one specified impossible switch setting that survives all of the following together.

* Real local assignment tests, repeated deletion of unsupported tuples, and consistent signed integer tables on the remaining support.
* Polynomial calculus in arbitrarily many fields, with arbitrary linear combinations within each field and **repeated multiplication of derived lines**.
* Adaptive exchange of local Boolean implications across these systems, including after additional supported pins.

The degree, interface width, pin budget and local table width can all be a fixed positive multiple of the cube root of the printed length in clauses. One may also require positive semidefinite moments with the product budget charged below. The separation concerns ruling out this false branch. Setting the switch the other way and checking the lifted word is easy with known names. On the signed print the quotient plus two guesses per variable also suffices here.

The [earlier pigeonhole comparison](how-many-native-field-totals-detect-the-missing-pigeon.md) gives field lower bounds but [a single real LP](one-real-relaxation-on-the-fixed-prime-clauses.md) resolves that pin. Here both tests see the same obstruction. This is a family 947 result independent of the quantum premise.

## The proof rules and the common budget

A Boolean clause is the equation setting its falsifying indicator to zero. Use multilinear polynomial calculus (PC) with the Boolean reductions, in each selected field. Let $d$ bound the degree of all lines, even imported lines used for inference. They may involve all variables. A local communication step takes previously proved equations and support restrictions on a **union** of at most $w$ Boolean names. It may publish any Boolean consequence on that set, encoding it as a support restriction or as an equation in any field. One may also discard any tuples forced to have mass zero by feasibility of the local tests. Keep all old messages. PC can run again after any such deletion. As in the [field communication model](mixed-field-local-communication-on-functional-pigeonholes.md), this does not let a solver change the field of a dense equation merely because its degree is small.

Use normalized consistent probabilities through $k$ names, forcing the clauses, pins and retained support. Grant also signed integer tables of mass one with the same consistency and zero entries wherever the probabilities vanish. The two kinds of weights can be selected afresh for any surviving pin. Require $`k\ge\max(w,3)`$ for convenience. Optional positive semidefinite moments use arbitrary real functions each on at most $r$ names, $`2r\le k`$, with products evaluated by the same tables. One may test any supported assignment on extra sites by pinning it and rerunning the combined test. In nested tests count the union of the pins along one branch, excluding the initial false switch. A tuple outside the budget of an additional pin may still be tested by the original local rules.

Use the [fixed order 29 expansion family](pinning-linear-sized-records-before-the-first-public-pair.md) with $n$ letter groups, $2n$ ternaries and horizon $`h=\lfloor n/2^{40}\rfloor`$. For every nonempty set $J$ of at most $h$ ternaries, its groups satisfy $`4|V(J)|\gt7|J|`$. Every test above fails to refute the selected wrong branch when the number $a$ of extra pinned names satisfies

```math
        a+\max\{k,d+1,w,3\}\ \le\ D=\lfloor h/8\rfloor .
        \qquad (1)
```

This is an existence lower bound along the family. The proof does not require finding the sparse NO instances in polynomial time.

Grant the [pinned support argument](conditioning-a-common-prime-closure-at-the-original-site-budget.md) and [Chan, Ng and Peng on neutral predicates](https://eccc.weizmann.ac.il/report/2024/066/revision/2/download/) for the earlier hierarchy comparison. A signed functional vanishing on a line need not vanish after multiplying the line by a bit. For a related approach through local ideal reductions see [Conneryd and coauthors, Sections 3–4 and Lemma 7.20](https://arxiv.org/pdf/2511.17272#page=25). Their latter reducibility lemma requires laxness. No pair in a grouped relation here leaves the third letter free, since it admits five letters out of 29. We use linear maps between function spaces on closed sets. They keep the whole legal local domain visible even at points of zero signed mass.

## Closed sets and two-way elimination

For a set $A$ of at most $D$ groups let $`F_A`$ be the inclusion-maximal minimizer of

```math
          2|V(F)\setminus A|-3|F|,\qquad |F|\le h .
```

Write $`W_A=A\cup V(F_A)`$. The [one-set proof](conditioning-a-common-prime-closure-at-the-original-site-budget.md#consistency-before-conditioning) gives uniqueness, nesting and $`|F_A|\le4|A|`$. All rows contained in $`W_A`$ belong to $`F_A`$. Write $E(U)$ for the rows entirely in $U$. Call a set closed if it is the intersection of a nonempty collection of these generating closures. The intersection itself may be empty. In particular each closed set lies in a generating closure, so $`|E(U)|\le4D`$.

For any closed $U$ and nonempty $J$ of at most $`4D`$ rows outside $E(U)$,

```math
                 2|V(J)\setminus U|\gt3|J| .
                 \qquad (2)
```

For a generator add $J$ to its minimizer. There is room by $`8D\le h`$, and the score must strictly increase. For an intersection enumerate the generators in it and split $J$ by the **first** generator not containing a row. For each nonempty part count the vertices of its rows outside that generator. Those counted vertices lie outside $U$ and touch no later part, since every later row is inside this generator. Thus the counts are disjoint and add to prove (2).

For two closed sets $X,Y$ inside a closed $U$, any nonempty subcollection $J$ of

```math
             E(U)\setminus(E(X)\cup E(Y))
```

has a group outside **both** sets occurring exactly once in $J$. Indeed the sum of the two fresh vertex counts in (2) exceeds $`3|J|`$. A group counted just once uses at least one incidence. If each group counted twice used at least two, this would exceed the total number of incidences. [TwoPrimeClosureSupports.private_both](../lean/TwoPrimeClosureSupports.lean) proves this count. Applying the one-set lemma simply to the intersection of the two fresh sets would require a stronger inequality.

## Extension kernels

Each group $i$ has a singleton weight $`w_i`$ of total one. Each row $e$ has a weight $`Q_e`$ supported on its legal triples, with every pair marginal equal to the product of the corresponding singleton weights. Use either of these systems from the [cube adjustment](pinning-linear-sized-records-before-the-first-public-pair.md#giving-any-one-triple-integer-weight-one).

* For the real system, take uniform singletons and uniform legal triples.
* For the algebraic system, take the alternating singleton values $`\pm1`$ and any **one fixed** choice of supported integer row tables with these pair marginals. Map integers to the desired field. Every singleton weight is a unit. A legal triple weight may be zero.

For closed $`X\subseteq U`$ extend any legal assignment on $X$ to legal assignments $u$ on $U$, using weights

```math
 K_{X,U}(u)=
 \prod_{i\in U\setminus X} w_i(u_i)
 \prod_{e\in E(U)\setminus E(X)}
       \frac{Q_e(u_e)}{\prod_{i\in e}w_i(u_i)} .
        \qquad (3)
```

In particular **no edge weight is inverted**. Zero on an old legal record does not prevent using it as a pin. Extension has total one for every given assignment. Indeed (2) gives a fresh group of degree one in any nonempty remainder of new edges. Sum it out by the pair identity and repeat. Isolated fresh singletons sum to one at the end. The real extension is positive on every legal extension.

Fix any legal assignment on one closed base $B$ and use only closed sets containing $B$ and legal assignments extending that base. For each $U$ let $`V_U`$ be all functions on these assignments with coefficients in the chosen field. Write $`I_{X,U}`$ for the pullback of a function from $X$ to $U$ and $`P_{X,U}`$ for expectation back to $X$ using (3). These maps compose along inclusions, since successive weights multiply exactly. Expectation after pullback is the identity.

For closed $`X,Y\subseteq U`$ containing the base write $`Z=X\cap Y`$. Then

```math
             P_{X,U} I_{Y,U}=I_{Z,X} P_{Z,Y}.
             \qquad (4)
```

Sum out the edges outside both inner systems by the two-way elimination above. At every step the fresh group occurs in just one remaining factor besides its singleton, and the function on $Y$ does not use it. Drop isolated groups outside the union. What remains in (3) is exactly the extension from $Z$ to $Y$, as $`E(X)\cap E(Y)=E(Z)`$. This proof works even after fixing an entire zero-weight edge.

## A shared target for all degrees

For $`f\in V_U`$ create a vector tagged by closed subsets $`Z\subseteq U`$ containing $B$. Its entry in $`V_Z`$ is defined in increasing order of size by

```math
        f[Z]=P_{Z,U}f -
        \sum_{B\subseteq T\subsetneq Z} I_{T,Z} f[T].
        \qquad (5)
```

All sums here range over closed sets. Give other tags zero. Denote this map to the common direct sum by $`R_U`$. Three facts follow.

1. The lifts of all entries sum to $f$ on $U$ by the equation at $`Z=U`$. In particular $`R_U`$ is injective.
2. Lifting a function to a larger closed set leaves its vector **unchanged**. For a function from $X$, equation (4) projects it to $Z$ through $`X\cap Z`$. By induction in (5) the only earlier entries are those from $X$ at subsets of $`X\cap Z`$. If $Z$ is outside $X$ these account for the whole projection, giving zero. Inside $X$ the recursion agrees literally.
3. Each entry projects to zero on every proper closed subset of its tag. Induct on the tag. Upon projection to a proper subset $Y$, an earlier entry whose tag is not contained in $Y$ vanishes by (4) and induction on the intersection. The others sum to the full projection by (5).

For the second item, “outside” means not contained. The argument permits intersecting incomparable supports. No dimension or nonsingularity of a matrix of **signed** inner products is assumed.

## Multiplication without repeated loss of width

For now suppose every printed Boolean variable is a constant or a function of one group, and every initial equation holds on all legal assignments on the closure of the groups it uses. Fix values at a set $S$ of at most $a$ groups by fixing a legal extension on $`B=W_S`$. For any set $T$ of raw names let $`A(T)`$ denote their groups. On the remaining budget use

```math
                    U(T)=W_{S\cup A(T)} .
```

Represent a monomial with name set $T$ by applying $`R_{U(T)}`$ to its actual local function. Extend linearly to polynomials, calling the vector $R(p)$. This makes sense whenever **each monomial** uses at most $`D-a`$ names, regardless of the number of distinct names in the full polynomial. If the whole polynomial is on a small $T$, all its terms can be lifted to $U(T)$ by item 2. Consequently

```math
  R(p)=0\quad\Longleftrightarrow\quad
  p\text{ vanishes on every legal assignment on }U(T)
  \text{ over the fixed base}.
  \qquad (6)
```

In particular the clause inputs have zero vector while $`R(1)\ne0`$.

Take a line of degree at most $d$ and a variable $x$. Suppose the line has zero vector. For each monomial $m$ on $T$, write its function as the sum of its lifted entries in (5). On $`U(T\cup\{x\})`$ multiply each of these local functions by $x$ and then apply the vector map there. This yields $R(xm)$ by linearity and item 2, including when Boolean simplification drops a repeated factor.

The contribution of an entry at $Z$ depends only on that entry, $Z$ and $x$. Indeed two possible enlarged domains have a closed intersection that contains $Z$ and the group for $x$ if any. Compute the product on this intersection and lift to either domain. Item 2 gives identical vectors. Thus the new contributions at each original tag add to zero by linearity, since the old entries sum to zero there. This proves

```math
                         R(p)=0\ \Longrightarrow\ R(xp)=0.
```

The extra one in (1) pays for that single enlargement. After cancellation the next line is represented afresh at its own degree. There is no loss proportional to proof length. Only the vector construction and the extension kernels are used here. Summing the line to one signed scalar instead can fail even on a single edge.

## Combining the tests

For any set $T$ of at most $k$ names retain all assignments obtained from legal assignments on $U(T)$ extending the base. These project onto one another by real extension. Taking the real and integer extensions from the fixed base and pushing them onto the actual names gives consistent tables of mass one. The real tables have precisely the retained support. Negative entries of integer tables can cancel, but cannot create an assignment outside it. No division by the mass of a projected pin is needed.

For real arithmetic, moment positivity also follows. Take functions of up to $r$ names and decompose each by (5) with real kernels. Compute a pair product within the closure of their union, which is available by (1). Entries at distinct tags are orthogonal. In one direction at least, projecting to the other tag goes through a strict intersection by (4), and item 3 gives zero. At a common tag the product integrates against its ordinary positive law. Hence for a sum of functions the expected square is the sum over tags of the expected squares of the summed entries there. This proves the asserted matrix positivity, including arbitrary private bit functions.

Every field line on the interface vanishes on this same support by (6). Any local consequence holds there, so it preserves the tables and has zero vector in its receiving field. Conversely no feasibility test on the stated real and integer tables can force the removal of a retained assignment, since it has positive real mass. One may require an extra pin on that assignment within (1). Choose one legal preimage in the enlarged closure and hold it fixed for **all** subsequent requests. The new supports are contained in the old ones. Inherited local messages still hold and inherited PC derivations can be replayed from them. This also justifies repeated support pruning and adaptive local tests. The assertion for nested tests uses their cumulative pin budget. It does not apply to arbitrarily deep branching followed by learning new unrestricted clauses.

A further allowed interaction is a dense **integer** equation certified by zero expected square in all feasible real tables. Let the polynomial have degree at most $`\min(d,r)`$. By positivity at each tag it has zero vector with the real maps. This implies zero vector using the integral maps, so it may be reduced modulo any characteristic. To see independence of the kernels, decompose each monomial by the first maps, then apply the second vector map to the resulting sum inside that monomial's own domain. Each lifted entry maps exactly as at its own tag by item 2 for the second maps. Thus the cancellations at each tag persist for the second maps. Use both systems over the reals first. The second vector now has integer entries and its exact zero reduces to zero over every field by (3) and (5). If testing descendants, apply the parent tag cancellations after enlarging each term's domain to include the new pins, restricting the function to the new base. Two enlarged domains containing a tag have an intersection containing the tag and new base, exactly as in the multiplication argument. Thus a certified dense identity remains valid for the reductions downstream. This one-way transfer does not allow turning a modular zero into an integer zero, nor does zero first moment alone certify the equation.

## A false pin on the literal print

Take the [order-29 NO input](pinning-linear-sized-records-before-the-first-public-pair.md) with $`55n+3`$ Boolean names and $`40801n+7`$ signed clauses. Expansion and the simultaneous NO choice are granted there. Each indicator and private chain wire is a function of one group. The padding names are constant. Any original clause is true on the legal closure of its named groups. For a window this follows since all rows internal to a closure are included.

Introduce one switch $s$ and a fresh triple fixed to zero by seven clauses, with $z$ the first pad. Every old bit $u$ gets $`(\neg u\lor s\lor z)`$. Replace each old clause $`(a\lor b\lor c)`$ on signed literals by four clauses with a private $y$.

```math
 (\neg s\lor a\lor y),\quad
 (\neg y\lor s\lor z),\quad
 (\neg y\lor\neg a\lor z),\quad
 (\neg y\lor b\lor c).
```

Here $`y=s(1-a)`$ in truth bits. With $`s=0`$ the unique solution sets every bit to zero. With $`s=1`$ the formula asks for the impossible old solution. Under this wrong pin lift a legal local assignment by $`y=1-a`$. Even this split bit uses just one original group. The only possibly nontrivial fourth clause is precisely the old clause under the substitution.

The guarded formula has $`m=40856n+14`$ names. Send it through the outer [fixed matrix compiler](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md). At each outer group choose the fixed reference letter or the Boolean letter of its source, adding the public origin. The outer indicators and splitting wires are again functions of at most one group of the original order-29 instance. All reference, restriction, cycle, inactive and private clauses hold identically on these assignments. For an active triple the old falsifying product is the only one that can survive. Its zero follows on the closure as above. Force the signed one-letter indicator at any switch copy. In our lift this literal is constant true. Thus there is no cost in (1) for this first false pin. There are

```math
        N=1081\binom m3+3,\qquad M=197519\binom m3+7
```

actual names and clauses, respectively. Since $h$ is linear in $n$, choose $`a,k,d,w`$ proportional to $`N^{1/3}`$ with small enough constants and $`r=\lfloor k/2\rfloor`$. All costs are on these same signed names. For the separate [native plane formulation](how-many-native-field-totals-detect-the-missing-pigeon.md#what-elimination-sees), a letter uses one old group and a displayed row error at most three. When including these extra symbols, replace each name budget by three times that budget, counting the multiplication step as well. The window and definition inputs hold on their local closures. A native monomial of degree $d$ uses at most $d$ distinct names, and pointwise field reduction respects evaluation. The same argument applies.

This lower bound does not impede trying the good switch. On the recovered quotient simply try each single-bit assignment followed by the forced pad triple and unit propagation. The deactivating choice forces all old bits and all new split bits. [Restore and verify the word](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md#recovering-the-source-without-the-naming-tape) and use the established public emitter for either sign. These instances do not establish hardness of finding one passing pair, or a lower bound against arbitrary mixed reasoning.

## Exact checks and their limits

[The overlap test](../experiments/check_field_multiplication_on_intersecting_prime_closures.py) uses the earlier two order-seven rows on five sites. It verifies (4) column by column on nine closed sets. There are 187,378 cells for each signed kernel, also checked with the positive law. In the second run 12,539 cells condition on zero signed mass. Pinning the first edge to $`(0,3,6)`$ leaves 35 legal completions, six with weight zero. The checker decomposes their point records, sums to the constant and tests multiplication by one bit in five characteristics. For the first law the sum of point indicators at $`(0,0,1)`$ and $`(0,0,0)`$ on one edge has signed expectation zero. Multiplication by the last letter's one-indicator changes it to one. That expression was never a valid pointwise equation.

[The switch replay](../experiments/check_a_guarded_prime_program_under_both_switch_pins.py) uses seven or eight active corners as the inner input. The two guarded examples have 14 and 15 variables. It streams all 71,896,923 and 89,871,152 signed outer clauses. The zero word lifts on both, the opposite switch reduces to seven and eight corner exclusions respectively. Each of the 728 printed switch pins on the latter is false in the unique solution, including 392 with reversed signed gauge. Separately the order-47 inner circuit gives 4,128,220 guarded rows on either orientation. Changing the center loses one guarded row on the old central word and leaves no legal group word by the [known circuit calculation](conditioning-a-common-prime-closure-at-the-original-site-budget.md#the-finite-circuit-fails-expansion). These finite controls test the lifts and reduction operations. They lack the growing expansion guarantee.

The incidence calculation checks under Lean 4.19, mathlib `c44e0c8e`, with `lean --trust=0 -DwarningAsError=true TwoPrimeClosureSupports.lean` and imports on the pinned library path. The axiom report for `private_both` is `propext`, `Classical.choice` and `Quot.sound`. The conditional maps, degree argument, host existence and entire printed transfer are mathematical proofs outside that declaration.
