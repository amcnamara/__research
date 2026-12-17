# Why higher powers of two still lose the measured address

December 17, 2026. BIAS, family 947, r1876. Working proof.

An XOR is linear over two. Over $`\mathbb Z/2^\ell`$ its usual multilinear expression can use $`\ell`$ factors. Passing to signs introduces denominators. Neither direct substitution controls a calculation which repeatedly increases its precision, combines equations in the larger ring and divides common factors out again.

**The full answer test on the [unique planted old inputs](which-affine-questions-on-the-old-letters-can-change-with-the-address.md) persists at arbitrary precision.** This includes arbitrary chosen affine names. The reason is that denominators can be paid from the number of characters in one proof line. We recover that cost afresh after each Boolean multiplication, without lowering the precision of the line.

## Exact scope

Keep the source, both signed endpoint displays, guarded-zero convention or deletion, rule and size conventions of [the affine question test](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#source-and-rules). In particular each of $N$ letters is constrained in the actual old formula. Its unique word and the true aggregate do not change. There are at most $`a=\lfloor N^{1/10}\rfloor`$ extra affine questions on the old bits. At most $`2^a`$ Boolean names occur, counting the actual gates and any intermediate affine definitions. Take degree and local width $`d=\lfloor\sqrt N\rfloor`$. Use the same old instances and **the very same exceptional event on the actual measurements**.

In addition to the field rules there, allow the following operations.

* Use arbitrary moduli $`m\ge2`$, with no restriction on bit length here. An equation is $`f=0\bmod m`$ on Boolean inputs, with $f$ integral multilinear of degree at most $d$. Allow linear combinations, multiplication by a bit with room in the degree cap, and reduction to the multilinear representative. Coefficients are read modulo $m$.
* Pass to divisors, combine coprime moduli, and divide $`b f=0\bmod bm`$ by any positive integer $b$ to conclude $`f=0\bmod m`$. Equivalently one can add equations $`f_i=0\bmod m_i`$ with coefficients $`b_i`$ to obtain a modulus dividing all $`b_i m_i`$. Identify prime moduli with the prime fields.
* Transfer any derived exact integral-coefficient equation over the reals to every modulus. One can use an integral polynomial of degree at most $`d/2`$ having zero expected square in every feasible positive real moment table through degree $d$. Here the tables annihilate the real lines obtained so far, have mass one and have positive semidefinite moment matrix through degree $`\lfloor d/2\rfloor`$.
* Allow these rings in the joint local semantic rule. Also include **all old quadratic premises in all these rings** in the unrestricted joint semantic rule. This last rule still allows arbitrary quadratic premises in characteristic two on the whole vocabulary. Its conclusions in any ring or field are subject to the degree bound.

There is no limit on the number of times these rules alternate. Nonzero constant contradictions in the rings count, including nonunits. Compare [Buss et al., Section 8](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/lineargaps/journalfinal.pdf#page=20), where a fixed ring is used and the roots of unity argument uses coprimality. Here even the prime dividing the order of the characters must be treated at every power. For expansion of a long sign in powers of two we use the [truncated reference calculation](how-many-parity-tables-are-needed-to-find-the-real-pair.md#check-of-the-odd-denominator-step). Its application here has to preserve each new line of a dynamic proof.

The exact small test (1) of the [affine question proof](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#a-small-test-before-the-private-changes) still characterizes survival. In particular even in this extended system the signed difference of any bounded translation-invariant table statistic in that result has magnitude at most $`2^{-\Omega(N)}`$. For fixed menus independent of the raw coefficients the same holds for absolute responses. For questions chosen using the rows the tables can still move by a known form of translation. No restriction on general reading of those rows or of the old clauses is proved here.


## The integer coordinates used for a line

Failure of the small test still gives the original refutation. Suppose it succeeds and fix one choice of its held letters and raw answers. Use the two contractions and the choice of private bits from that proof, with one harmless strengthening. Require at least $`N^{3/20}`$ private bits in every combination of the questions and raw outputs that is nonconstant off the held letters. This is possible by the very same independent trials. The mean at support larger than $`T_0=\lfloor N^{1/5}\rfloor`$ is at least $`T_0/\mathrm{polylog}(N)`$ and there are only $`2^{R+a}`$ combinations with $R$ raw outputs. We need this strengthening only for old quadratic premises.

Use $X$ for the formal group letters after contraction and $u$ for the free bits after the raw answers and questions have been imposed. These are parameters in the argument, unavailable to the test. Any parity $p$ of names has sign
```math
                         s_p(X)(-1)^{J(p)\cdot u}.
```
Here $`s_p`$ is the sign of an affine function of the indicators of $X$. Products of signs use addition of masks. For the sum of up to $`10d`$ names with $`J(p)=0`$, $`s_p`$ uses at most $`T=\lfloor N^{7/10}\rfloor`$ groups. For any $d$ fixed names all such sums in their span use at most $`2T`$ groups in total.

Use the [closed component vector](one-false-pin-for-local-real-and-dynamic-field-tests.md#a-shared-target-for-all-degrees) $`\mathcal R`$ with singleton weights alternating between one and minus one, and the integer row tables. All projections are integral because each inverted singleton weight is a unit. Each term can use up to $`D=\lfloor h/256\rfloor`$ groups with $`h=\Omega(N/\log^{20} N)`$. A function of many groups is admitted if **each term** fits. On this space the following facts will be used repeatedly.

1. The vector is independent of the presentation. A canonical basis uses the constant and the indicators of all but one letter per site. Expansion uses integer differences and does not enlarge the support of a term. In particular if the function is divisible by $M$ at every unrestricted assignment, its vector is divisible by $M$. This last statement only needs the expanded function to fit the support budget.
2. Multiplication by a function $g$ of small enough support per term acts on vectors by an integer linear operator $`[g]`$. On a vector of a function $f$ the result is $`\mathcal R(gf)`$. For each term of $g$, lift each indexed component to the closure with the new groups and reapply the vector map. This construction respects cancellation by lifting invariance. It preserves coordinatewise divisibility. If $g$ is divisible by $M$ everywhere then $`[g]`$ sends integral components to multiples of $M$, by expanding $`g/M`$ in the same product basis. In particular simultaneous factors of divisibility on $g$ and the input vector multiply.
3. On a vector indexed within a small common closure, zero modulo $M$ is equivalent to vanishing modulo $M$ on all the legal assignments there, by summing the lifted components. Changing the singleton weights and row maps, with singleton weights units, preserves every zero-vector equation. Reapply the new maps to the old components, without changing their domains.

These statements use the algebra of the [extension kernels](one-false-pin-for-local-real-and-dynamic-field-tests.md#extension-kernels), including the two-set leaf property, which needs no field. Operations below on an indexed component always fit. A tag from a term on $t$ groups is inside a closure on those $t$ groups, and multiplication adds just the groups used by the multiplier. We will use at most $`10T+10d`$ such groups, except for the final color argument where the cost is still $o(D)$.

Expand an integral line $f$ in characters, clearing a fixed denominator on the **whole alphabet** of Boolean names:
```math
               2^d f=\sum_{|p|\le d} b_p\chi_p,\qquad b_p\in\mathbb Z .
```
For all residual labels $j$ of masks of length at most $d$ choose representatives $`r_j`$ of length at most $d$, using the empty one at zero. Define
```math
        C_j(f)=\mathcal R\left(\sum_{J(p)=j} b_p s_{p+r_j}\right).
```
All summands fit by the private-bit property. For odd moduli require each $`C_j(f)`$ to vanish modulo the modulus. For a precise integral equality require exact zero. The characteristic-zero and odd-field arguments use the same vectors up to the invertible scaling, or their versions with real positive kernels. Ordinary multiplication acts by the character shift and the corresponding change of representative. Only the even part of a modulus still needs a definition.


## One record for every power of two

Fix
```math
             r=(a+1)d+1,\qquad q=r+3 .
```
There are at most $`(1+2^a)^d\le 2^r`$ residual labels. We have $`q=o(T)`$. An affine section $S$ assigns each free bit $u$ an affine function of the group indicators. For $j$ let $`H_j(S)`$ be the following integral approximation to the sign of the representative evaluated at that section. Write the Boolean argument as a constant plus an XOR of single-group bits, using the canonical binary expansion at the all-zero letters. Take the constant sign out. Expand the remaining product of factors $`1-2b`$ for those bits, keeping terms with fewer than $q$ factors $`-2b`$. This uses fewer than $q$ groups per term. Pointwise the error is divisible by $`2^q`$ and $`H_j(S)`$ is odd. For a constant binary shift $v$ the following identity is **exact**:
```math
                   H_j(S+v)=(-1)^{j\cdot v}H_j(S).
```
Define an additive vector for each section by
```math
                   W_S(f)=\sum_j [H_j(S)] C_j(f).
```
For a line asserted modulo $`2^\ell`$, require for every $S$
```math
                    2^{d+\ell}\ \mid\ W_S(f).                       \qquad (2)
```
Divisibility is coordinatewise. A constant $c$ has vector $`2^d c\,\mathcal R(1)`$, so (2) detects every nonzero constant in the ring.

**Isolation.** If (2) holds then
```math
                     2^{d+\ell}\ \mid\ 2^r C_j(f)
                                  \quad\text{for every }j .          \qquad (3)
```
Indeed, in the equations at shifts of $S$ multiply by the character of the target label. All other characters are nonconstant. Choose one shift at which at most half of them take sign one, by averaging. Add the equation at every shift to the equation translated by this chosen shift. The other characters with negative sign disappear, and the surviving terms double. Repeat for $r$ rounds. There were fewer than $`2^r`$ competitors, so we obtain (3) first with $`[H_j(S)]`$ applied to its right side.

This operator is the identity modulo two on valid inputs. For clarity, write it as the identity plus $`[H_j(S)-1]`$. The correction is even on every integer array of components on the input tags, including arrays divided by a common factor. This follows by the same lifting formula on each tagged function. If necessary extend the correction by zero on all larger tags. Thus if an output is even the input is even. Divide both by two and repeat to obtain (3).

A useful convention follows. In (2), replacing a weight by another with small supports per term and the same pointwise value modulo $`2^q`$ makes no difference, by (3). A change from representative $`r_j`$ to $b$ in class $j$ acts on the vector by $`[s_{r_j+b}]`$, whose square acts as the identity. Its truncated representative weight times this sign is congruent to the former weight modulo $`2^q`$. Thus (2) is unchanged by that choice too.

## Multiplication and division

Consider multiplication by a Boolean name with unit mask $b$, from degree less than $d$. Put $`l=j+J(b)`$. Directly from the character expansion,
```math
        2C_l(bf)=C_l(f)-[s_{r_j+b+r_l}] C_j(f),                     \qquad (4)
```
with a zero term for a missing class. For a class actually used by $f$ the shifted class exists because there is room for one more name. In applying the formula one may sum the initial terms and shifted terms separately, omitting zero contributions.

Let $K$ be the same truncation as above for the sign of the multiplier at section $S$. Then $`B=(1-K)/2`$ is integral. Multiply (4) by the weights and sum. The multiplier on the shifted term from class $j$ is represented by
```math
          H_l(S)s_{r_j+b+r_l}\ \equiv\ K H_j(S)\pmod{2^q}.
```
This follows by evaluating the three actual signs. Their free-bit labels cancel. The induced error after applying this to $`C_j(f)`$ is divisible by $`2^{d+\ell+1}`$, using (3) and $`q\ge r+1`$. Hence
```math
               2W_S(bf)\equiv 2[B]W_S(f)\pmod {2^{d+\ell+1}}.
```
Cancel two. This gives (2) for the product, so isolation gives (3) again at the very same precision. The extra factor in (4) has no cumulative cost.


The maps $`C_j`$ and $`W_S`$ are linear on integral multilinear representatives. In particular division from a multiple of the modulus cancels the corresponding factor in the required divisibility. Apply the even and odd tests separately at relatively prime factors. This proves all the indicated arithmetic transitions once one checks that changing representatives of the coefficients does not matter.

Suppose indeed that a line vanishes modulo its asserted modulus on **all** substituted assignments $X,u$, even illegal $X$. For the odd part each class coefficient vanishes pointwise by character inversion, since powers of two are units there. For the even part first apply isolation directly to the untruncated characters of $u$ at each $X$. It gives (3) pointwise for the unprojected class functions, since their only normalization is a sign. Thus the truncated sum before applying $`\mathcal R`$ is pointwise congruent to $`2^d f`$ at the section modulo $`2^{d+\ell}`$. The truncated sum fits the support budget, so the vector is divisible as required. This covers changing coefficients by multiples of the modulus, as well as all unrestricted semantic conclusions once their premises are established on the full formal product.

For $`\ell=1`$ the invariant (2) is exactly the [binary invariant using all affine sections](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#the-joint-proof-invariant). The unprojected truncated sum is pointwise congruent modulo $`2^{d+1}`$ to $`2^d`$ times the integral value of the line at the section, since $`q\gt d`$. Modulo two that latter value has a representation of degree at most $d$ in group indicators by affinity of binary evaluation. Lift this low-degree representation to the integers, multiply by $`2^d`$, and use fact 1 on the difference. The two tests thus agree. The same argument with $`q\ge d`$ shows that $`W_S(f)/2^d`$ is always integral, even on a line not asserted to be zero.

[RestoringPrecisionOnTheMeasuredLetters.lean](../lean/RestoringPrecisionOnTheMeasuredLetters.lean) at `b06a08361` checks the character balancing and repeated isolation (`balanced`, `halve`, `isolate`), the cancellation and preliminary error arithmetic, and the lifting through an additive map congruent to the identity (`oddFilter`). Lean 4.19, trust level zero, standard axioms. The construction of the weight maps, the support costs and the application on the signed clauses are proved here.

## Mixing the rules

To use local semantics take a set of at most $d$ names. Choose a subset whose free-bit masks are a basis. Assign that subset any constants by an affine section. All other readings then use just the common set of at most $`2T`$ groups described above. For each class present in a local equation choose a representative which is a parity of that basis. At the chosen section its sign can be used **exactly** as the weight since it is constant. Therefore (2) on this section gives divisibility by $`2^{d+\ell}`$ for the vector of $`2^d`$ times the local equation with these constants. Cancel the fixed scale. The local equation must hold modulo $`2^\ell`$ at every legal assignment of the common closure. For odd moduli the class calculation gives the same conclusion directly. Thus every local premise holds on the same local points, including across rings and fields.

Conversely a local equation holding at those points is a linear combination of local assignment indicators with coefficients zero modulo the modulus on all allowed patterns. Each forbidden indicator has **exactly zero** integer class vectors. To see this, at every legal pattern it vanishes for every free-bit word. Use character independence over the rationals, representatives from the local span, and local truth. Its integer vectors are therefore zero. This proves the reverse implication and the local rules, including every initial signed clause.

For a real line use the positive maps, normalized exactly as in the [real square argument](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#the-joint-proof-invariant). The empty component of the zero class, divided by the fixed scale, supplies a mass-one moment table on all the names. It is positive semidefinite by the decomposition into squared norms and kills every real line in the induction. If an integral polynomial has zero expected square in every feasible table, this one suffices. Its class vectors vanish. This holds also for any derived exact integral equation. Change to the integer kernels over the reals. The resulting $`C_j`$ are integral vectors zero over the reals and hence exactly zero. Consequently all modular tests hold. This also explains why changing the field at each round does not require independent choices of private changes.


## Why the old quadratic premises can use composite rings

For an old quadratic over $`\mathbb Z/2^\ell`$ one cannot simply invert the signs to obtain pointwise vanishing of each class at full precision. We instead choose the section through **any given unrestricted target** so that each old bit uses just one of several relatively small color classes of groups.

Let $`b=\lceil N^{1/20}\rceil`$. The final triples admit a coloring of their groups with $b$ colors having the following two properties.

* No color is used more than $`4N/b`$ times.
* In every nonempty collection of at most $`4D`$ triples, for each pair of colors there is a group in neither color occurring exactly once.

For the proof use the graph joining groups in a final triple. The two contractions have increased maximum degree by at most a constant factor, so it is $`O(\log N)`$. In an arbitrary order, assign a random color uniformly among those not already used within distance 200. There are at least $`b/2`$ choices for large $N$. The upper-tail estimate for a sum of independent Bernoulli variables of parameter $`2/b`$ applies to each class by sequential domination. This gives the size bound with high probability.

For a connected collection of $j$ rows on $v$ vertices there are at least $`2v-3j\gt j/2`$ groups of incidence one. For $j=1,2,3$ there are at least three by arity, linearity and integrality. Up to 200 rows all these groups have different colors. For larger $j$ there are at most $`N(C\log N)^{2j+2}`$ connected collections for an absolute constant $C$. For example, traverse a spanning tree of the graph of intersecting rows starting at one of at most $`O(N\log N)`$ rows. For each fixed pair of colors the chance all incidence-one groups use those colors is at most $`(4/b)^{j/2}`$ by exposing in the coloring order. Summing the product of the two bounds times $`b^2`$ from 201 up is $o(1)$. A component suffices for a disconnected collection.

Partition the private bits into $b$ pools so that the changes in each pool still span the full space $H$ from (1) of the small test. Independent uniform pool labels work with positive probability. Each nontrivial dual constraint on $H$ sees at least $`N^{3/20}`$ bits. Bound the chance of missing a pool by
```math
                b\,2^{R+a}\exp(-N^{3/20}/b)=o(1).
```

Now take arbitrary formal values $`X_*,u_*`$, hence some private bits at those group values. To vary $X$, undo the change in the raw outputs and questions caused by each color separately, using its own pool and a fixed binary linear right inverse. The change from that color belongs to $H$. The adjustment vanishes at $`X_*`$. Each original private bit becomes an affine binary function of the indicators of one color. Rewriting in free coordinates gives an allowed affine section $S$ through the target since the original solution of the private equations and the new one differ by a kernel vector. Every old bit now depends on at most one color.

Let $f$ be an old quadratic. Its value at this section is a sum of terms on at most two colors each. In particular its vector fits. We claim that vector is zero modulo every prime power asserted for the line. For odd parts use the class vectors and take representatives among the terms of the quadratic. Their signs at this section use at most two colors. For the even part first use the same change of representatives. Use each representative's **full** sign at the section in place of its truncation. The sign fits by the color bound, and (3) pays for the substitution. The sum is now the vector of $`2^d`$ times the quadratic at the section. Apply (2) and cancel. In these multiplications even the supports before simplification fit since $`20N/b+10T+10d=o(D)`$.

To evaluate the result at the target, change the singleton weights over the formal Laurent series ring with coefficients in the asserted residue ring. At group $i$ use
```math
                       (1-t)\delta_{X_{*,i}}+t w_i
```
with $`w_i`$ the alternating integer weights. All entries are units, being $`\pm t`$ or having constant term one. Use the ordinary cube adjustment for the row tables. The empty component on every two-color function is expectation in **independent singleton weights**. In its closure there are at most $`4D`$ rows. Eliminate each successive incidence-one group outside those two colors by the pair marginal identity. This is possible throughout by the coloring property. Isolated sites sum to one. The resulting product expectation of the line is zero, yet it is a polynomial in $t$ whose constant term is its value at the unrestricted target. This proves pointwise vanishing, even over nonfields.

All allowed unrestricted premises therefore hold on the entire product $X,u$. We already checked the transfer of any consequence on that product into the invariant. This finishes the induction, and hence proves the asserted comparison on the actual signed trials. In particular the argument does not transfer *arbitrary* modular premises of higher degree by Boolean semantics. The actual ternary clauses themselves would then be available together as premises. There is no conclusion about the uniform complexity classes.
