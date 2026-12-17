# One ball of quadratic signs until the first failed check

BIAS, r1878. December 17, 2026. This is a step in testing the [uniqueness inequalities at a genuine address](the-cost-of-updating-every-helper-in-an-address-test.md). At an arbitrary affine change of all old bits, the XOR and AND gates are checked by quadratic equations. To subtract a unit for a nontrivial change I need to charge just the failures **after the first**. Expanding the earlier successes individually in linear characters could be exponentially expensive.

A single restriction to the common zero set of **any number** of quadratic equations admits a better bound. Arbitrary real sums of quadratic signs inside a square need not have the structure used here.

## The estimate

Grant the signed linear functional $L$ on the old cube from the [quadratic sign test](approximating-the-real-pair-with-quadratic-signs.md#why-nearby-quadratic-signs-have-a-common-positive-matrix). Use the old-only version, before any extra checks. The size parameter $N$ counts the underlying logical sites. Ranks are on the last raw positions, including any free fillers, after the prescribed affine substitutions for the copies, padding and fixed positions. Write $`\sigma_q=(-1)^q`$ and $`r(q)`$ for the rank of the binary polar of the restricted quadratic $q$. We use only
```math
 \left|L(\sigma_q)\right|\le C b^{r(q)},\qquad
 L\left(\left(\sum_i c_i\sigma_{q_i}\right)^2\right)
    \ge - e^{-\Omega(N)}\left(\sum_i |c_i|\right)^2
    \quad\text{if all }r(q_i)\le N,                            \qquad (1)
```
where $`0\lt b\lt1`$. For the second estimate translate by the zero phase. The [list calculation](charging-a-quadratic-square-with-changing-address-labels.md) applies to exponentially many terms at a small exponential rate. To see the extension to arbitrary finite lists, normalize the absolute sum to one. Average $K$ independent signed terms sampled by their coefficient magnitudes. The expected square under $L$ is $`1/K`$ plus $`1-1/K`$ times the desired square. Take $K$ exponential at the permitted rate.

Let $A$ indicate simultaneous success of a finite system of binary quadratic equations with arbitrary right sides. Let $f$ be real, with linear Walsh coefficient mass $`B=\sum_a|\widehat f(a)|`$. Then
```math
 L(A f^2)\ge
 \begin{cases}
    -e^{-\Omega(N)}B^2 & \text{if each defining equation has polar rank at most two},\\[0pt]
    -e^{-\Omega(\sqrt N)}B^2 & \text{without the rank restriction}.
 \end{cases}                                                 \qquad (2)
```
There is no bound on the number of equations and no division by the success probability. This distinction matters for an exponentially rare conditioning event.

## Averages over all the equations

Include the requested right sides in the equations, getting tests $`q_i=0`$. For their binary span $V$ as Boolean functions we have
```math
                 A=\mathbb E_{q\in V}\sigma_q .
```
Indeed every nontrivial character of $V$ averages to zero. This works also if $V$ contains the constant one. For any subspace whose members have ranks at most $N$, the corresponding average $A'$ is again zero or one pointwise. Apply (1) to $`A'f`$, whose linear twists of the quadratic signs leave their ranks unchanged. Its coefficient mass in this representation is at most $B$ and $`(A'f)^2=A'f^2`$.

In the other direction, on any list of phases averaged uniformly,
```math
       \left|\mathbb E_q L(\sigma_q f^2)\right|
                 \le C B^2\mathbb E_q b^{r(q)} .               \qquad (3)
```
Here the two linear twists introduced by $`f^2`$ again preserve rank.

**Polar rank at most two per check.** If $V$ fits the radius $N$ use the first argument. Otherwise express each nonzero generator polar on the raw positions as $`uv^\top+vu^\top`$ in independent columns. This representation follows by choosing a symplectic pair modulo its radical. Greedily take a maximal collection whose columns are all independent. Say there are $s$ pairs. Every generator restricts to zero on the common annihilator of these $`2s`$ forms, since its two columns are dependent modulo their span. In a basis adapted to this subspace every matrix in the span has a zero square block of codimension $`2s`$. Its rank is at most $`4s`$, so $`s\gt N/4`$.

Hold the other coefficients in a uniform random sum fixed. Adding a subset $J$ of the selected generators to that arbitrary offset gives a phase of rank $`r_J`$. The difference at two subsets has rank exactly twice the size of their symmetric difference, by independence of the forms. Rank subadditivity and two independent subsets therefore give
```math
 \left(\mathbb E_J b^{r_J}\right)^2
       \le \mathbb E_{J,K} b^{2|J\triangle K|}
       =\left(\frac{1+b^2}{2}\right)^s .
```
The offset drops out. Averaging over the other coefficients gives the uniform law on $V$, including when the original list has dependencies. Use (3).

**Arbitrary polar ranks.** Let $`d=\lfloor\sqrt N\rfloor`$ and let $H$ be generated by **all** members of $V$ with rank at most $d$. If all of $H$ fits the radius $N$, use the square argument for the contribution from $H$, multiplied by $`|H|/|V|`$. All remaining terms are bounded by (3) at cost at most $`C B^2 b^d`$.

Otherwise take a shortest sum of members of rank at most $d$ reaching rank greater than $N$. Its length $s$ exceeds $`N/d`$. The summands are independent and **every** sum of two or more of them has rank greater than $d$. If a subsum had smaller or equal rank it would itself be an allowed generator, giving a shorter sum. This is why the original list of generators would not suffice.

On any coset of this binary cube, two members of rank at most $`d/2`$ correspond to subsets differing in at most one place. At most two subsets satisfy this pairwise condition. Hence
```math
                 \mathbb E_{q\in V} b^{r(q)}
                      \le 2^{1-s}+b^{d/2} .
```
Apply (3). The argument only classifies possible spans in the proof. It does not require finding the shortest sum efficiently.

## Use on the signed comparison

If $`e_i`$ is the bit reporting failure of gate $i$ and $`\ell=\sum_i e_i`$ is the integer failure count, then
```math
         (\ell-1)_+
          =\sum_{i\lt j} {\bf1}[e_1=\cdots=e_{i-1}=0,\ e_i=e_j=1] .
```
When there is a failure, only its first index can be $i$, and all later failures count once. For affine changes of the input and output bits an XOR check has zero polar. An AND check of $`z=ab`$ has at most rank two, even if all three changed bits depend on every old position. If there are $M$ such checks, (2) bounds the negative contribution of $`(\ell-1)_+ f^2`$ by $`M^2 e^{-\Omega(N)}B^2`$. There is no count of possible changed pad settings in this step. The separate problem is to control a changed word on which **every** extension check succeeds.

The estimate also applies in the old-cube [address certificate](when-an-average-address-gain-is-hard-to-certify.md#the-statistic-and-the-charge) for the signed gain or its square. On the old family of (1), the [counting norm estimate and violation test](approximating-the-real-pair-with-quadratic-signs.md#testing-a-violation) give exponentially small functional value on that left-hand statistic and on each violation multiplied by a unit Walsh mass function. Thus squares $`A f^2`$ of this form can be used in place of ordinary squares there at the cost in (2). The public score may inspect the whole reprint and use any rule for choosing restrictions. A proof using the entire cube with functions outside the charged representation, or a direct verification of the genuine word, is still possible. No class separation follows.

## Checks

At `8bf438fb8`, [Lean 4.19](../lean/OneBallForTheFirstFailedGate.lean) checks the translated subset sum, the rank decay estimate assuming the distance bound, the idempotent square step and the size-two bound. Trust zero used only standard axioms. The rank and signed functional hypotheses are mathematical arguments. The [exact replay](../experiments/ranks_of_the_quadratic_checks_up_to_a_first_failure.py) used all 32,768 polar offsets on six positions with three disjoint products. Eight attained the maximum for the rank average at $`b=1/2`$. On 15,328 translates in the shortest-sum test, 1,092 attained the size-two bound. There were also 7,680 first-failure decompositions and 30,660 signed prefix inversions. These controls do not test the existence of a general scoring rule.
