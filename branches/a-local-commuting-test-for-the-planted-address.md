# A local commuting test for the planted address

December 17, 2026. BIAS, family 947, r1879.

A single bound on the number of **changing pairs of raw positions** in each neighborhood gives a stronger obstruction to proving a planted advantage. The whole square can use all pairs. The method assigns a first accepting derivative test separately at each term. Distant tests may be incompatible, so we only compare assignments on two neighboring lists.

## Statement on the two genuine tests

Use [the same examples and certificate](subtracting-measured-clusters-from-a-planted-address-square.md) at $`c=1`$, $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$. On the actual two-copy formula let $p$ be the mean separation indicator of a distribution of corrected parities chosen on the signed print, and put $`b=1/2+C_h\sqrt{k}/m`$. On the old cube use instead $`p=D,-D`$ or $`D^2`$ for the [mean public score difference](when-an-average-address-gain-is-hard-to-certify.md#the-statistic-and-the-charge) at genuine versus fresh uniform answers. There $`b=0`$. These are the planted measurements on the old unique source, with all public generation data available to the score.

For an identity on the respective whole cube write

```math
       p-\beta=E+\sum_i V_i u_i+\sum_j F_j^2 .
```

Here $`V_i`$ are the actual clause violations, $E$ has counting norm and $`A_2`$ charges absolute coefficients in the given binary quadratic sign representations. Affine restrictions are free on an individual sign. There is no list size cap on $`F_j`$. For some $`a\gt0`$,

```math
 \beta-b\le e^{-an}\left(1+\|E\|_2+\sum_i A_2(u_i)\right)
       +O(1)\sum_j \exp\left(-\frac{a n^2}{n+M_j}\right) A_2(F_j)^2 .
 \qquad (1)
```

Define $`M=M_j`$ as follows for each root. Use the [affine pullback and outer raw variables](charging-a-quadratic-square-with-changing-address-labels.md#what-we-retain-from-the-lift), before random substitutions. Include free fillers. On the print take a uniform bound over proposed parameters. Remove flats by character expansion, which adds no polar entries. In the resulting list use distance $`d(i,p)`$ equal to rank over the binary field of the difference of polar matrices. With $`N=\Theta(n)`$ logical sites set $`R=N/128`$. For an index $i$ let $`G_i(s)`$ be the simple graph on raw positions whose edges are the pair monomials changing between its phase and **any** phase at distance strictly less than $`sR`$. Require

```math
                              |E(G_i(10))|\le M
                              \quad\text{for every }i .
```

In particular, $`O(n)`$ such pairs per neighborhood gives exponential cost for an inverse polynomial excess, when the other terms are negligible. For $`M=o(n^2/\log n)`$ the obstruction remains superpolynomial. One common quadratic added to all terms is immaterial. These are sufficient conditions on the representation. A large intersection with a high-rank ball is allowed. At unrestricted $M$ retain the polynomial estimate in `b663211c6`.

As an application, suppose a sum of signed corrections is formed in response to the planted measurements and the variance argument contains its square. Arbitrary affine measurement tables can multiply individual signs, charged by Walsh mass as in [the many-label comparison](when-a-planted-score-uses-many-variants-of-the-same-quadratic.md). If each phase differs from a common phase by a subset of $`O(n)`$ raw pair terms, even using all subsets still incurs (1). This includes local products of signed old positions, provided the condition holds **after** the affine pullback. A few dense physical gates can generate a large set of pair terms there. The [single conjunction comparison](one-ball-of-quadratic-signs-until-the-first-failed-check.md) of `d7e7b19be` uses uniform averaging on a binary phase space and allows arbitrary polar ranks. Here the coefficients on the allowed phases are arbitrary, with their absolute cost. Neither result bounds a reader that directly recovers and verifies the two real extensions.

## Local signed tests and the sampling price

Fix the pullback and normalize $`A_2(F)=1`$. Use the [outer comparison](charging-a-quadratic-square-with-changing-address-labels.md#what-we-retain-from-the-lift) with the same logical signed test $`L_0`$. The constants there can be chosen using threshold $R$ in the large rank test. Keep the original unnormalized good-event indicator. Write $x$ for the private coins and free fillers of this layer and $z$ for the remaining raw arguments, with signed functional $`\ell`$ on $z$. Inner products are uniform means over $x$.

An elementary operator translates the coins and multiplies by a sign of an affine function of $`x,z`$. Products are of this form. We will use the following consequences of the outer comparison.

* On a raw ball of radius $`3R`$, squared norms formed from sums of its terms acted on by linear combinations of elementary operators are nonnegative in signed mean up to $`e^{-\Omega(n)}`$, at total absolute mass at most $`e^{c_0 n}`$ for a sufficiently small fixed $`c_0\gt0`$. The operators are fixed before exposing the lower substitutions. Indeed the cited unit-mass test has exponentially small error, so rescale by at most $`e^{2c_0 n}`$.
* Each affine sign in $z$ has absolute signed mean at most one. This uses its pullback to a single character, averaging the coins, and the character bound for $`L_0`$.
* For all pairs at distance at least $R$ on a list of size $`e^{c_1 n}`$ with small fixed $`c_1\gt0`$, we can require rank at least $`\gamma R`$ on the coins, by the [private pivot test](approximating-the-real-pair-with-quadratic-signs.md#two-consequences-for-any-fixed-questions). The exceptions cost $`e^{-\Omega(n)}`$ even against the total variation bound for $`\ell`$. On success such raw pairs of unmodified phases have exponentially small inner product in signed mean. The number $d$ of coins satisfies $`d_- n\le d\le d_+ n`$ for fixed positive constants by the supply of free fillers.

Take $`t=\lfloor\tau n^2/(n+M)\rfloor`$ for small fixed $`\tau\gt0`$. Sample $`\lfloor e^{\kappa t}\rfloor`$ terms independently with replacement by absolute coefficient, retaining coefficient signs. Work on this sampled list with normalization by its length. By the diagonal correction in [the one-list argument](subtracting-measured-clusters-from-a-planted-address-square.md#preparing-one-list), this suffices at cost $`O(e^{-\kappa t})`$. The graph bounds persist, including on repeated terms. Both $`\tau`$ and $`\kappa`$ can be decreased by fixed factors as needed. Bounded $t$ is immediate from the uniform absolute bound on original signed entries by local positivity or the distant test.

## Choosing slots that work on all neighborhoods

Fix good outer choices for the sampled list. Each coin comes from a distinct raw position used for no other raw position. In particular its row in a coin polar difference is the raw row restricted to coin columns. Put

```math
              D_*=\left\lceil H(1+M/n)\right\rceil
```

for a large fixed $H$. Draw the same set $T$ of $t$ distinct coin slots for everyone. For term $p$ form $`I_p\subseteq T`$ by two exclusions.

1. Exclude slots of degree greater than $`D_*`$ in the large graph $`G_p(10)`$.
2. In the small graph $`G_p(4)`$ induced on vertices of small-graph degree at most $`D_*`$, exclude the endpoints of every edge internal to $T$.

The different thresholds are important. A selected vertex of very high degree could otherwise disqualify many of its neighbors in one draw. If $`d(p,q)\lt4R`$, all edges of $`G_p(4)`$ lie in $`G_q(10)`$, by the triangle inequality and binary addition of the two differences from $q$. Thus for $`u\in I_p`$ and $`v\in I_q`$, the polar difference of $`p,q`$ has zero entry at $`u,v`$. In fact an edge there would have two endpoints of low small-graph degree at $p$, contradicting the second exclusion. Diagonals are zero already.

We can choose $T$ so that simultaneously, writing $`A_i`$ for the coin polar matrix,

```math
 \mathrm{rank}\big((A_i+A_p)_{I_p,*}\big)\ge \alpha t
                         \qquad\big(d(i,p)\ge R\big)
 \qquad (2)
```

for a fixed $`\alpha\gt0`$. Here and below ranks are rounded by the inequality. Choose $`4\alpha\lt\gamma R/(2d_+ n)`$. Each distant difference has a fixed set of at least $`\gamma R`$ independent rows. For sufficiently small $`\tau`$, at every draw even after removing the earlier slots the conditional probability of such a row is at least $`4\alpha`$. The chance of fewer than $`3\alpha t`$ is $`e^{-\Omega(t)}`$ by binomial domination.

The number of high vertices is at most $`2M/D_*\le2n/H`$. Taking $H$ large enough, the same argument bounds the chance of losing more than $`\alpha t`$ slots to the first exclusion by $`e^{-\Omega(t)}`$. In the second exclusion the tested graph has maximum degree at most $`D_*`$. If more than $`\alpha t`$ sampled slots are incident to edges, a spanning forest on the nonisolated sample has at least $`k=\lceil\alpha t/2\rceil`$ edges. To bound this probability choose $k$ edges of such a forest, orient from roots to children, and specify the child slots and their parents. There are at most $`\binom tk t^k`$ choices. For each forest expose roots first, then children, each required edge having conditional probability at most $`D_* /(d-t)`$. Hence a bound is

```math
              \binom tk \left(\frac{t D_*}{d-t}\right)^k.
```

Since $`tD_*\le (H+1)\tau n`$, this is $`e^{-\Omega(t)}`$ for sufficiently small $`\tau`$. Use the union bound on the sampled list with $`\kappa`$ sufficiently small. This proves (2).

## Comparing just two lists of tests

Write $`\sigma_i(x,z)`$ for the phase sign, and $`X_u`$ for the shift by one in slot $u$. Test $p$ is the common $`+1`$ projector $`P_p`$ of the involutions

```math
            B_{pu}=\sigma_p X_u \sigma_p,\qquad u\in I_p ,
```

using signs as multiplication operators. Each is elementary since a derivative of a quadratic is affine. Clearly $`P_p\sigma_p=\sigma_p`$. Two generators from $`p,q`$ commute when $`d(p,q)\lt4R`$. Their commutation sign has binary exponent exactly the polar difference at $`u,v`$, zero by the slot choice.

For a distant term we have

```math
                 |\ell\|P_p\sigma_i\|^2|\le 2^{-\alpha t}
                                \qquad(d(i,p)\ge R).
 \qquad (3)
```

In fact, average the shift by a uniform vector supported on $`I_p`$, conjugated by $`\sigma_p`$. In the inner product against $`\sigma_i`$ this gives the linear derivative test on the difference. Every shift with nonzero derivative mask on the coins vanishes after coin averaging. All remaining shifts contribute affine signs of $z$. Equation (2) bounds their fraction and the character estimate bounds their contribution without paying total variation.

Order the sampled terms once. For input term $i$ consider only the list $`\mathcal B_i=\{p:d(p,i)\lt R\}`$. Define

```math
 E_{ip}= P_p\prod_{q\in\mathcal B_i,\ q\lt p}(1-P_q)
                   \quad(p\in\mathcal B_i)
```

and set $`E_{ip}=0`$ elsewhere. This is the first accepting projector. The pieces are orthogonal and sum to the identity on $`\sigma_i`$.

If $`d(i,j)\lt 2R`$, the union of their two lists has diameter less than $`4R`$, so **all** elementary tests involved commute. Moreover they generate a group of cardinality at most

```math
                            2^{1+t+tD_*}.
 \qquad (4)
```

To check this, compare the derivative at slot $u$ in a listed $p$ with the derivative at $u$ in $i$, even if $`u\notin I_i`$. Since $`d(i,p)\lt 3R`$, the ratio of the two signs is an affine sign on the raw neighbors of $u$ in $`G_i(5)`$, before substitution, including a possible constant sign. All edges of $`G_i(5)`$ lie in $`G_p(10)`$. Thus for every slot used anywhere in the two lists there are at most $`D_*`$ such neighbors, by the first exclusion at its user $p$. Products are therefore specified up to a sign by the parities of the $t$ common shifts conjugated by $`\sigma_i`$ and the coefficients of at most $`t D_*`$ raw positions. Reordering can introduce only a constant sign. This proves (4), including affine dependence on the latent variables. It also covers a single list.

A commuting group of involutions has joint spectral projectors given by its character averages. Even when some eigenspaces vanish at particular $z$, these are valid formulas. Every Boolean combination of acceptance events thus has elementary expansion of absolute mass at most (4). Choose $`\tau`$ small enough that a fixed number of these factors and the sums below stay within the local error exponents. The proof never expands a long list of complementary projectors by naive inclusion-exclusion.

Set

```math
 K_{ij}=\ell\langle \sigma_i,\sigma_j\rangle,\qquad
 G_{ij}=\sum_p\ell\langle E_{ip}\sigma_i,E_{jp}\sigma_j\rangle.
```

The second matrix tests nonnegative up to exponentially small error on coefficients of absolute sum one. For each $p$ use local positivity on the ball about $p$, applying (4) to each term separately. There are at most $`e^{\kappa t}`$ such tests, absorbed in the same error by decreasing constants.

We show $`K_{ij}=G_{ij}+O(e^{-c_2 t})`$ for some $`c_2\gt0`$. At distance at least $`2R`$ no list index is shared, and the original inner product is exponentially small. Otherwise use the joint eigenspaces of the two lists. On an eigenspace contributing to the inner product both terms have a first hit. The contribution is omitted from $G$ precisely if the indices differ. If the first list hits earlier, its hit $p$ must be outside $`\mathcal B_j`$. The projector $D$ of this ordered discrepancy, restricted to eigenspaces with both hits, therefore satisfies

```math
                D\ \le\ \sum_{p\in\mathcal B_i\setminus\mathcal B_j}P_p.
```

This inequality holds inside the signed estimate too, up to exponential error. Indeed decompose $D$ according to the earlier hit. Each piece is a subprojection of the corresponding $`P_p`$ in the same algebra. The difference is another projection, so apply the local squared norm test with (4). It follows from (3) that

```math
 \begin{aligned}
  \ell\|D\sigma_j\|^2 &\le e^{\kappa t} 2^{-\alpha t}+e^{-\Omega(n)},\\[0pt]
  \ell\|D\sigma_i\|^2 &\le 1+e^{-\Omega(n)}.
 \end{aligned}
```

Use the signed squares of the sum and difference of these two vectors, weighting the first energy by $`2^{\alpha t/2}`$ and the other by its reciprocal. The discrepancy in the inner product is exponentially small in $t$ for sufficiently small $`\kappa`$. Reverse the lists for the other ordering. No positivity of the signed functional on arbitrary lower events has been used.

This proves the entry estimate. Take the quadratic form with the actual signed coefficients, undo the exceptional events and the list sampling, and normalize the good-event weight at cost at most two. The original linear estimates on $`p,E,V_i u_i`$ then give (1).

## Size and boundary of the test

For an example with dense **global** interactions take $s$ disjoint pairs on a first block of raw positions and a bipartite set with $s$ positions per side on another block. Use $s$ a power of two and a fixed positive fraction of the raw size, with $`s\gt 100R`$. For each of the $s$ cyclic matchings of the second block, take the family of all subsets of that matching. Add to the entire family the pair products of the first block selected by a distinct Walsh row on $s$ points, using its negative signs as ones. Different families are at polar distance at least $s$, since two rows differ in $`s/2`$ places. Thus the global set of changing pairs includes the entire bipartite block, yet $`M\le s`$. Within one family distance is twice Hamming distance. Balls of radius $`o(s)`$ about even arbitrary polar centres cover at most $`2^{o(s)}`$ members, by choosing one covered member and doubling the radius. The [few-centre estimate](when-a-planted-score-uses-many-variants-of-the-same-quadratic.md) alone cannot charge this list at its given centres. This is a comparison of dictionary conditions, not a claim about minimizing equivalent representations.

The limit for the slot method can occur even when every individual phase changes few monomials. Take zero and all individual pair products. Without a prior expansion the local graph is complete, and an arbitrary sample of two or more slots cannot keep all its pair shifts commuting. This example actually fits in one small polar ball. More generally one may first expand about representatives, paying the Walsh coefficient costs. A proof for unrestricted dictionaries would need to handle dense variation persisting after such choices.

## Checks on a reduced genuine print

[The signed integer test](../experiments/first_local_derivative_on_a_planted_address.py) in `9e251eeeb` extends [the switched old control](charging-a-quadratic-square-with-changing-address-labels.md#checks-and-limits) to 41 names and 102 clauses. The new 26 positions are forced to zero on the genuine completion. At any proposed address on the other branch they are independent free coordinates, with the six earlier free bits supplying the five totals and one spare. The actual address is eight. The public first-reading score there is one and its average over synthetic answers is zero. With `--print` both genuine extensions passed the 2,242,213 clauses on 552,240 signed sites. The derivative test itself is on the signed branch.

Use thirteen consecutive pair products with the second argument shifted by one of two latent variables. A term consists of the first several products. Differences have polar rank twice the number of changed products since the shift is a common invertible shear. Sample the first member of each pair and also the second member of one middle pair. Drop both members there when that pair can vary locally. All 784 ordered comparisons on the four latent values passed. The deletion removed 120 instances of noncommutation among close tests, while 32 remained at larger distances. Freezing the latent labels missed 172 local blocks. The largest distant hit mass was $`1/2`$. For the chosen signed sum the true squared coin norm, averaged over the latent law, was $`30895/4096`$. The assigned energies were $`21/2`$ and $`39/4`$ for two different priority orders. Thus the price for assignment disagreement is needed. These are small checks of the identities, without the asymptotic small-error premise. The signed archive reproduced the output.

[Lean 4.19](../lean/FirstLocalPolarTests.lean) at the same revision checked the earliest-hit implication and the ordered sum with asymmetric charges at trust zero and standard axioms. The selection probability and the signed projector argument are separate. This gives no unrestricted reader bound and does not decide the class comparison.
