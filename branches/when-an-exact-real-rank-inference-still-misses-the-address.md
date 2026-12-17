# When an exact real rank inference still misses the address

December 17, 2026. BIAS, family 947, r1876. Working proof.

**Can a unit of rank excess or an exact inverse identity distinguish a false address?** The [symbolic rank comparison](what-a-symbolic-rank-excess-costs-on-the-old-address-clauses.md) leaves both open at large dimension. Here is a different bound over the reals for explicit low-degree factorizations. It rules out even **one** rank unit and allows the exact inverse identity to be added back as new equations, repeatedly. A condition on the skew part of the putative projection is necessary for this argument. It holds in particular for bounded sums of bounded-coefficient monomials of bounded degree and bounded numbers of nonzero entries per row and column, with the precise coefficient condition below. The matrix side can be any polynomial. There is no bit-size condition on isolated spectral exceptions.

The obstruction concerns the [actual old measurement experiment](../metrics/2026-12-17-rp-gap.md#the-exact-comparison) with the guard zero. Neither this result nor the earlier one decides what a general reader can infer. The proof does not transport a real rank identity to characteristic two.

## The test

Use ordinary real polynomial calculus with Boolean reduction at degree $d$. A line is an equation to zero. In addition to linear combinations and multiplication of a parent of degree at most $`d-1`$ by a letter, allow dropping squares. If a sum of squares is a line, set each polynomial inside a square to zero. Charge twice the degree of each polynomial in this rule, before reducing the squares. At that cost one can also reject using a sum of squares equal to a negative constant.

Now grant this extra inference. Take two real polynomial matrices $F,Z$ of shapes $`w\times r`$ and $`r\times w`$ such that every entry of

```math
                    F Z-I_w
```

is a line. Reject if $`w\gt r`$. If $`w=r`$, add all entries of

```math
                        P=I_r-Z F
```

as lines. Require room for the resulting entries and charge the degrees of the given factors. These rules are sound on real solutions. In particular a constant right side with a nonsingular minor can be reduced to this test by selecting rows and taking linear combinations of columns. The costs below apply to the resulting factors.

Our old family works with $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$ old sites and an integer $`L=\Omega(n/\log^2 n)`$. On the simultaneous event specified below, substitute literals and constants into all physical names for each proposed reading. Allow extra names of substitution degree at most $`e\ge 1`$, including all pairs at $`e=2`$. Their defining violations must be identities after substitution, or kill the starting vector constructed below within the charged degree. Require $`ed\le L`$. Suppose the two factors have degree at most $f$ each in the substituted variables and $`f\ge1`$. For a product of two affine matrices one can take $`f=e`$.

We will give a sufficient condition for the survival of **every** proposed reading through all these rules. One convenient version for bounded $f$ and polynomial $r$ is that the skew operator of $P$ has norm at most $`L^{1-\eta}`$ for some fixed $`0\lt\eta\lt1`$. The operator and a simpler sufficient coefficient test are defined below. Up to $`o(L)`$ distinct larger squared singular values may also be admitted. The condition is imposed on each use of the rank rule. There is no bound on the number of uses.


## One starting vector

Here is the complete local construction needed for the real calculation. The use of phases follows [Xiao, equations (4.3)–(4.6)](https://arxiv.org/pdf/2612.22450v1#page=8). We only need **one** starting vector and give the expansion argument directly. In particular this part does not assume the stable potential theorem there.

On two sets of $N$ vertices take the union of three perfect matchings. Allow parallel edges as distinct positions. For every sufficiently large $N$ we can take the graph connected and ensure that every set of size between $`N/2`$ and $N$ has more than $`N/1000`$ boundary edges.

To see this, take independent random matchings. A disconnected component or its complement of size at most $N$ has equal side sizes $a$, and summing over the choices costs at most $`\sum_{1\le a\le N/2}\binom Na^{-1}=o(1)`$. For a bad cut in the stated range with sides $A,B$, each matching takes $A$ to within symmetric difference $`N/1000`$ of $B$. Thus $`0.24N\le |A|\le0.51N`$. The probability for one matching is at most

```math
 \frac{\sum_{j\le N/1000}\binom Nj}{\binom N{|A|}}
 \le (N+1)^2\,2^{(0.02-0.79)N}.
```

The binomial estimates follow from the largest term of the binomial distribution with success parameter equal to the specified fraction. Binary entropy at $`0.001`$ is below $`0.02`$ and on the indicated interval it exceeds $`0.79`$. Cube the bound and sum over at most $`2^{2N}`$ cuts.

Orient the edges. Use incidence matrix $B$ positive at the tail and charge $\beta$ of total one over $`\mathbb F_3`$. For each edge require one of its three value indicators, and forbid each pair. At each vertex forbid every incident triple failing its prescribed charge in $`Bx=\beta`$. The system is inconsistent by summing. Its clauses have width at most three.

Put $`L=\lfloor N/3000\rfloor`$. Any gradient $`B^\top h`$ of edge support at most $`3L`$ has a unique potential representative supported on fewer than $`N/2`$ vertices. Indeed any level set of size between $`N/2`$ and $`3N/2`$ contradicts the cut bound. Some level set has size above $`3N/2`$, since there are only three levels. Subtract its constant and use connectivity for uniqueness. Denote this representative by $\nu$. For two such gradients whose sum is also in range, the three representatives vanish simultaneously at some vertex. Hence the representatives add.

Quotient the edge labelings by the gradients, obtaining an additive group $\Gamma$. Choose for each class $c$ a minimum support lift $`s(c)`$, with $`s(-c)=-s(c)`$. Use the standard orthonormal basis $`v_c`$ of $`\mathbb C^\Gamma`$. A labeling $g$ supported on at most $L$ edges acts by the unitary shift

```math
 X_g v_c =
 \omega^{\beta\cdot\nu(s(c)+g-s(c+[g]))}\,v_{c+[g]},
 \qquad \omega=\exp(2\pi i/3),
```

when both lifts have support at most $L$, and with phase one otherwise. In particular $`X_{-g}=X_g^*`$. Starting at $`v_0`$, a product with total support cost at most $L$ equals the shift of the sum on that vector. Partial sums always have small lifts, and the exponents telescope by additivity of $\nu$. Indeed after a partial sum $g'$ the accumulated gradient is $`g'-s([g'])`$, of support at most $`2L`$.

For an edge with unit vector $j$, substitute the Hermitian operator

```math
                 T_{j,t}=\frac13\sum_{l=0}^2\omega^{-lt}X_{lj}
```

for its value indicator at $t$. On the starting vector through total degree $L$ these satisfy the Boolean and exactly-one identities by cyclic Fourier inversion. Multiplying a forbidden vertex indicator by the corresponding incidence shift gives two distinct phases. One is the charge phase by the small gradient rule, the other is the phase of the forbidden signed sum by the indicator formula. Hence every such violation kills $`v_0`$.

All evaluations below use this vector. Ordered products of total degree at most $L$ may be reordered or Boolean reduced there. Polynomial calculus therefore preserves vanishing on the vector by putting a multiplier on the left. If a line is a sum of squares, its inner product with $`v_0`$ after application to $`v_0`$ is the sum of the squared norms of the factors applied to $`v_0`$, by the adjoint rule in the same degree. This proves the square assertions.


## The genuine print

Use the [signed source](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$. With $R$ the number of individual first raw rows, put $`W=R+k^2`$ and $`N=\lfloor n/(400(W+1))\rfloor`$. This gives the claimed order of $L$ as $`R=O(k\log k)`$. Make one old block using the activation and [clause splits](what-a-concealed-product-can-add-to-an-address-trial.md#a-restriction-on-the-whole-signed-trial) on the flow contradiction. Append activation directly to a width-two clause. This takes at most $`9N+36N+1`$ ordinary sites, counting all indicators and split names. Force all these names except the activation to zero on activation one. Use full sign padding on other sites for short clauses. Include a disjoint arbitrary proper unique payload on up to $`n/4`$ sites, placed first.

Give each ordinary site, including activation, its own following run of $W$ spare sites. Append a final run and put all unused positions there. Clamp spares to zero on activation one. The budget fits. Thus the old word is unique and there is an actual pair at its measured address, with all the late conditions of the construction. The first raw rows have independent uniform bit coefficients. Outside probability at most $`m2^{-k^2}`$ every run has full row rank by the [simultaneous span estimate](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance).

Set activation zero, retain the flow indicators as formal, and send each split name to the complement of the first literal. Take the payload true in the argument only. After that constant prefix, at each ordinary site every raw prefix can depend on just one indicator. Cancel that contribution in its run by a binary right inverse. Each spare in that run and each intervening prefix is a constant or literal. The final run gives arbitrary prescribed raw values. Any measured reading can therefore be imposed using only literal substitutions, also valid over the reals. Private variables and markers are zero. Use the constant gate evaluation on that proposed reading through the outer measurements and either late endpoint. Zero coefficients on the old parts of those outer chains are important here. Every pulled-back printed violation vanishes identically or is a flow violation times a padding factor. Permutations and sign reversals preserve the argument.

## What an idempotent would have to weigh

Write $\tau$ for the scalar matrix trace followed by expectation at $`v_0`$, namely the inner product against that unit vector after application to it. This trace cycles in the **commutative polynomial ring before evaluation**, within the degree bound. The full shift matrices need not commute.

Use one proposed rank inference with $`w\ge r\ge1`$, and put

```math
 Q=P^\top,\qquad D=P-Q,\qquad A=-D^2,\qquad H=P+Q-I.
```

By the premises, $`P^2-P=Z(FZ-I_w)F`$ kills $`v_0`$ entrywise. The transpose does too. Here and below we charge the products explicitly. Write $S$ for the number of classes with a representative of support at most $`2f`$. We have

```math
       1\le S\le\sum_{j\le 2f}2^j\binom{3N}{j}.
```

Expand each entry of $P$ by the indicator formula, collecting equal classes. Two small representatives give shifts differing by the phase of their gradient difference. In detail, replace a shift $`X_g`$ by $`X_{s([g])}`$ times $`\omega^{\beta\cdot\nu(g-s([g]))}`$. This is valid inside any product of total charged degree at most $L$ on $`v_0`$ by the same telescoping. The resulting representative of the entire operator is

```math
               \mathcal P = \sum_{\gamma} C_\gamma\otimes X_{s(\gamma)} .
```

Its adjoint represents $Q$ because the scalar entries were real polynomials and conjugation exchanges opposite classes. We use zero coefficients outside the stated support. The shifts of $`v_0`$ by the chosen lifts are distinct basis vectors. The mass

```math
               T=\tau(QP)=\sum_\gamma \|C_\gamma\|_F^2
```

therefore satisfies $`\|\mathcal P\|^2\le S T`$ by the triangle and Cauchy inequalities. Norms without subscript are operator norms.

There is a gap. Either $`T=0`$ or $`T\ge1/S`$. Indeed the sum of squared norms on the $r$ input copies of $`v_0`$ is $T$ for $`\mathcal P`$ and also for $`\mathcal P^2`$ by the derived idempotence identity. Thus $`T\le S T^2`$. Equivalently, in the absolute coefficients the entry at shift $\gamma$ is bounded by the convolution over pairs of shifts adding to $\gamma$. Cauchy in each such sum gives the same bound. This second proof is formalized below.


## Excluding a nonzero mass

The choice of approximation is motivated by [Kunisky and Yu, Theorem 2.6 and its proof](https://arxiv.org/pdf/2611.05250v1#page=23). They give sum-of-squares refutations with a Frobenius constraint on the two factors. Here we need a conclusion **also at equality**. We approximate the reciprocal on the squared skew spectrum of a single matrix and use the independent mass gap above.

The skew operator is $`\mathcal D=\mathcal P-\mathcal P^*`$. Let $`\mathcal A=\mathcal D^*\mathcal D`$ and put $`B=\|\mathcal A\|\le4ST`$. Suppose that above $`K^2`$, $`K\ge1`$, the spectrum of $`\mathcal A`$ has just $h$ distinct values, forming a set $J$. A sufficient condition with $`h=0`$ is $`2\sum_\gamma\|C_\gamma\|\le K`$. One can also use row and column sums of coefficient magnitudes, bounding $`\|\mathcal P\|`$ by the norm of the nonnegative scalar matrix with entries $`\sum_\gamma |(C_\gamma)_{ij}|`$. In particular, boundedly many nonzero entries per row and column of the factors, each a bounded sum of bounded-coefficient monomials of bounded degree in physical names, give bounded $K$. Literal substitution and the three-term Fourier expansion cost bounded absolute coefficient mass on each such entry. There is no need to compute the spectrum in this example.

Here is the precise bound. Take a positive integer $l$ with

```math
  8 f(l+h)\le L,\qquad
  \epsilon=\frac1{T_l(1+2/K^2)^2},\qquad
  5rS\epsilon\lt2(1-\epsilon),
```

where $`T_l`$ is the Chebyshev polynomial of the first kind. With bounded $f$, polynomial $r$, $`h=o(L)`$ and $`K\le L^{1-\eta}`$, one can take $`l=\lfloor L/(16f)\rfloor`$ for all sufficiently large orders. Indeed $`\log S=O(\log n)`$ in this range and $`T_l(1+2/K^2)=\cosh(2l\,\mathrm{arsinh}(1/K))`$.

Use the polynomials

```math
 p(x)=\frac{T_l(1-2x/K^2)}{T_l(1+2/K^2)}
         \prod_{j\in J}\frac{j-x}{j+1},
 \qquad \phi(x)=\frac{1-p(x)^2}{1+x}.
```

Since $`p(-1)=1`$, the second expression is polynomial of degree at most $`2(l+h)-1`$. On the spectrum, $`p(x)^2\le\epsilon`$ by the exact zeros and the bound on the interval. This holds at zero as well. Hence

```math
  \frac{1-\epsilon}{1+B}T \ \le\ \tau(Q\phi(A)P).
```

Indeed the right side is the sum of the quadratic forms of $`\phi(\mathcal A)`$ on the images of the $r$ starting vectors under $`\mathcal P`$. This is the ordinary spectral theorem on a finite space. All products have total degree at most $`8 f(l+h)`$ in the flow indicators.

For the reverse bound, put $`E=P^2-P`$ and $`E'=Q^2-Q`$. Direct expansion gives

```math
 \begin{aligned}
 HD+DH &= 2(E-E'),\\[0pt]
 4PQ &= 2(I+A+H+E+E')+DH-HD .
 \end{aligned}
```

When multiplied by a polynomial in $A$, the commutator in the second identity has trace zero. With $`G=(\phi(A)-\phi(0)I)/A`$ denoting polynomial division, the first identity gives $`\tau(HAG)=-\tau((E-E')DG)=0`$. To see this multiply by $`DG`$ on the right, use $`D^2=-A`$, and cycle the trace. Every error term has room to move the certified zero to the right within the cap. Consequently

```math
 \begin{aligned}
 2\tau(Q\phi(A)P)
 &= \tau((I+A)\phi(A))+\phi(0)\tau(H)\\[0pt]
 &\le r+(1-\epsilon)(r-2w)\le r\epsilon .
 \end{aligned}
```


The first term uses $`(1+x)\phi(x)=1-p(x)^2`$. The second uses $`\tau(H)=r-2w`$ by $`\tau(P)=r-w`$ and the premise $`FZ=I_w`$. If $`T\ne0`$, then $`1+B\le5ST`$. Combining the two bounds gives $`2(1-\epsilon)\le 5rS\epsilon`$, a contradiction.

Thus $`T=0`$ and every entry of $P$ kills the starting vector. In particular $`r-w=0`$. Strict rank excess cannot occur. At equality all equations added by the inverse rule preserve the same starting vector, so the argument continues through any number of steps. This is why a small numerical upper bound on the error alone would have been inadequate.

[TraceOfTheOldRankDefect](../lean/TraceOfTheOldRankDefect.lean) at `56fb4f5cd` checks `moment` with **both** error terms in the commutative coefficient ring, `convolution` from the absolute convolution inequality, and `noMassWithOutliers` from the two numerical bounds, the gap and $`B\le4ST`$. Checked with Lean 4.19 at trust zero. The graph, substitution, local operator construction and spectral estimates are mathematical arguments here.

## Consequence and limits

Every address survives this real trial, including after all the indicated inverse inferences. For a score in $`[-1,1]`$ depending on the proposed measurement solely through such refutation outcomes, the absolute [real versus substituted difference](../metrics/2026-12-17-rp-gap.md#the-exact-comparison) is at most $`2m2^{-k^2}`$ on this family. The event costs the same for both inputs to the comparison. No averaging of individual trial failures was used.

This does not rule out computing with the original signs directly. The exposed impossible block, for example, has a short global charge check. Large skew on a broad spectrum, symbolic rank without a thin factorization, tests in other characteristics and information beyond the refutation bits remain outside this theorem. The unrestricted genuine-pair comparison is open.
