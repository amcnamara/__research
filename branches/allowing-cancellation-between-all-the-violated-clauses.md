# Allowing cancellation between all the violated clauses

December 17, 2026. BIAS, family 947, r1880. In the [menu for recovering the true words](approximating-the-real-pair-with-quadratic-signs.md#from-the-walsh-equations-to-an-address-score) one could solve a linear system with large coefficients. The [supremum argument](how-many-quadratic-terms-must-cover-the-wrong-words.md) still allowed large opposite values on *different* violated clauses. The following test drops that proviso.

There are genuine signed inputs on which the polynomial-energy test needs at least

```math
                         \Omega(n^{3/2}/\log n)
```

terms **regardless of the coefficients**, even allowing one term to specify a whole affine flat of arbitrary codimension. Here $`n=\lfloor m/k^3\rfloor`$, $`m=2^k`$, $c=1$. Write $`v=\sum_i V_i h_i`$ on the full Boolean cube, where $`V_i`$ indicates violation of clause $i$. Count the total number of terms $`a\,{\bf1}_E(-1)^q`$ in the separate multipliers, $E$ a binary affine flat and $q$ a binary quadratic. Allow even complex $a$. The condition on energy is $`\sum_y |1-v(y)|^2\le{\rm poly}(m)`$. The result applies on the old variables, the full signed formula and the two copies with complete inequality gates. It applies also to two proposed proofs of separation below. When affine flats are not charged as single terms, [Sinha and Lovitz, Theorem 1.2](https://arxiv.org/pdf/2610.06819#page=3) already gives the stronger nearly quadratic count on full-domain signs via the diagonal operator. The distinction matters because an affine flat can cost exponentially many full signs, yet evaluation by the elimination argument costs polynomial time.

A polynomial list of larger size remains possible. This bound leaves the signed advantage itself open. The unrestricted reader can find the pair on the simple examples with no other payload.

## Keeping a high Fourier rank despite arbitrary cancellation

We need a form of stabilizer elimination that pays separately for the terms close to the proposed rank cutoff. Use the [real code argument](how-many-quadratic-terms-must-cover-the-wrong-words.md#a-supremum-bound-independent-of-affine-codimension) based on [Sinha and Lovitz, Lemmas 3.2–3.4](https://arxiv.org/pdf/2610.06819#page=11). Coefficients of a combination may be complex. All generators can be real. A **support dimension** here means the logarithm to base two of the number of nonzero entries in the coordinate basis of a single compact term. It is the dimension of its affine support.

Assume $`s\ge1`$. Suppose $z$ is a combination of at most $s$ such terms. Put $`u=\log_2(2s)`$. Let the original support dimensions be $`R+w_i`$, with $`w_i\ge W\ge 1000u`$, and assume

```math
                    \sum_i \frac{256u}{w_i}\le W/32 .
```

Then, with counting Euclidean norm,

```math
                  \|z\|_\infty\le 2^{-R/2-W/8}\|z\|_2. \qquad (1)
```

The original indices and their $`w_i`$ are retained through projection. A single successful Pauli measurement changes support dimension by at most one. In fact a translation either takes a flat to a disjoint flat, or preserves it. In the second case the sign ratio on the flat is affine in the exponent, so a nonzero projected term retains the flat or half of it.

At each recursion node merge clusters as long as two code projectors have overlap greater than $`1/(2s)`$. A cluster of $j$ terms has log code dimension at most $`2u(j-1)`$ by code merging. **Stop immediately** on reaching $`j\ge w_{\min}/(64u)`$, where the minimum is over the original surpluses in this cluster. Singletons do not reach the threshold.

Here are the costs of a stopped cluster. Suppose the recursion depth is $`p\le W/32`$. If $`w_*`$ is the largest original surplus in the cluster, then $`j\le 2 w_* /(64u)`$ by the two previous tests. Thus its log code dimension is at most $`w_*/16`$. All support dimensions in a code differ by at most its log dimension. Indeed, the basis described in the real code argument has disjoint orbits of the same size and a vector uses a union of these orbits. This gives

```math
                   w_{\min}\ge w_* - 2p - w_*/16\ge w_*/2.
```

So the stopped cluster contains original indices of total weight $`\sum 256u/w_i\ge1`$. Remove it by the block step

```math
                  z=Pz+2\,\mathbb E_g[(I-g)z/2]
```

for the code projector $P$ and its uniform signed group. In every child the projected summands left are still compact terms. Each child has lost weight at least one, so the depth bound holds inductively on every branch. The weight also pays if further terms disappear.

Every unit vector in this stopped code has largest entry at most $`2^{-R/2-W/3}`$. Indeed the orbit log size is at least $`R+w_*-p-w_*/16`$. The same estimate holds for each remaining code when merging ends without a stop, using $`2u(j-1)\le w_{\min}/32`$. For these final codes, the sum of squared norms of the separate code contributions is at most twice the squared norm of their sum by the overlap bound. Cauchy–Schwarz pays at most a factor $`\sqrt{2s}`$ on the largest entry.

The projections in the block step are Euclidean contractions. Thus a depth bound $`W/32`$ costs at most $`2^{W/32+2}\sqrt{2s}`$ times $`2^{-R/2-W/3}`$ in total, including all projected code parts. This implies (1). The point of using the original surpluses is that a cluster far above the cutoff can pay for one more projection with many inexpensive indices.

## Clearing an interval with few clauses

At most $s$ nonnegative integer dimensions $`d_i`$ are given, each at most $`C N`$ for fixed $C$. Choose an integer $`R`$ uniformly on $`[\epsilon N,2\epsilon N]`$ for a fixed small $`\epsilon\gt0`$. Let

```math
 W=\left\lceil A\left(\log_2(2s)+
                  \frac{s\log_2(2s)\log_2(2N)}{N}\right)\right\rceil .
```

The expected sum of $`256u/(d_i-R)`$ over $`d_i\ge R+W`$ is at most $`O_{\epsilon,C}(s u\log(2N)/N)`$ by the harmonic series. With $A$ sufficiently large, the sum is at most $`W/32`$ except with probability at most one quarter. The expected number in $`R\lt d_i\lt R+W`$ is $`O_\epsilon(s W/N)`$. Therefore one cutoff has the asserted weight bound and at most $`O_\epsilon(s W/N)`$ indices in the middle. For

```math
                 s\le c_0 N^{3/2}/\log(2N)
```

one can make the latter count less than any prescribed small linear fraction of $N$ by choosing $`c_0\gt0`$ small. We also have $`W=o(N)`$ and $`W\ge1000u`$. Increasing the constant $A$ only changes how small $`c_0`$ has to be.

## Using the private coins

Take the [nine-way lift](approximating-the-real-pair-with-quadratic-signs.md#the-lifted-old-formula), with $`N=\Theta(n)`$ underlying ternary sites and a linear number of free fillers. Use the [strengthened simultaneous estimate](how-many-quadratic-terms-must-cover-the-wrong-words.md#leaving-a-linear-number-of-contributions-uncharged) for all constant shifts at the visible early positions. It is essential that the correction uses at most fixed $h$. We recall exactly which properties enter.

First multiply each term by its own violation, just intersecting its flat with the forbidden corner. Choose a proposed parameter and pull the whole print back to the top raw bits, with free fillers included. The map is affine and its linear part is independent of the parameter. The same holds for the old-only case without a parameter. After the random layer choices the remaining inputs are the formal logical bits $x$ and the independent private coins $y$, including free fillers. Each violation has become zero or the violation of a fixed logical clause, independent of the coins and the parameter. The layer choices below can be made after the menu is known.

For each term use the support dimension $`d_i`$ in the **Fourier coordinates of the coins**, with the logical bits held fixed. Indices here are individual terms and may repeat the same clause. This dimension can be defined before any logical bit or address is chosen. If the affine equations have restricted matrix of rank $b$ on the coins and the quadratic polar restricted to their kernel has rank $a$, put $`d_i=b+a`$. Whenever the term is nonzero, this is its Fourier support dimension. To see it, parameterize the flat by free variables. On those variables summing out quadratic pairs leaves an affine support of dimension $a$ with a quadratic sign and a common scalar. Lifting the dual coordinates adds $b$ dimensions. Inconsistent right sides simply remove terms. These statements hold also on the top raw coordinates before substitution.

There are simultaneous choices of the layers with the following properties for all supplied terms.

* If $`d_i\le2\epsilon N`$, the top raw Fourier support has dimension at most $`2N`$. Indeed if the top raw affine rank is greater than $N$, the independent pivot test gives coin rank at least a fixed positive multiple of $N$ already on the first layer. Keep the pivot labels on those coins permanently. If instead the top raw polar rank exceeds $N$, the alternating pivot test gives polar rank at least $`\gamma N`$ on first-layer coins. Restriction to the affine kernel costs at most $`2b`$ in rank. Thus $`d_i`$ is at least $`\gamma N/2`$ in this case. Choose $`\epsilon`$ below both thresholds with strict slack. Otherwise the raw support dimension is at most $`2N`$ by addition.
* For every such small term, after averaging coins its logical Fourier support involves at most $`\delta N/50`$ logical bits in total. Apply the [successive dimension contractions and final weight test](approximating-the-real-pair-with-quadratic-signs.md#choosing-the-constants-and-the-mixture) to its raw affine Fourier support. These are exact statements on successful substitutions. Arbitrary large coefficients cost nothing in this step.

Choose $`\epsilon`$ before $`\delta`$, and $`\delta`$ so small that the signed logical norm bound there satisfies $`U\le2^{\epsilon N/8}`$. The constants of the first-layer tests do not depend on the total number of layers. If necessary add a fixed number of layers for the smaller logical tolerance. All tests fail with exponentially small probability, uniformly per term and parameter. A union over the polynomial list and the $`2^{26k}`$ parameters preserves success. Include also the correction support tests. No failure is multiplied by the coefficient of a term. We **choose** a successful substitution.

Take the cutoff above for the common dimensions. For every term in the middle interval condition the logical law so that its clause holds identically, using the small-set allowance in [the conditioning argument](how-many-quadratic-terms-must-cover-the-wrong-words.md#leaving-a-linear-number-of-contributions-uncharged). This fixes only a small linear set of logical bits. It does not change any direction on the coins. Use the same patterns at all parameters. Let $`L_0`$ be the resulting logical functional. It has mass one, sup-norm bound $U$ and exact small means. Evaluate $L$ by averaging coins, applying $`L_0`$ and averaging the proposed parameters.

At fixed logical input consistent with the conditioned pattern, write the resulting function on the coins as $`v=v_{\rm lo}+v_{\rm hi}`$, according as $`d_i\le R`$ or $`d_i\ge R+W`$. The middle terms are identically zero. By small support and the clause factor, $`L(v_{\rm lo})=0`$ exactly. More explicitly, multiply the averaged term again by the logical violation, which is independent of the coins. All its inputs and those of the term fit under the logical support allowance. The local law gives that violation probability zero. This calculation uses only the individual terms and their finiteness.

Normalize the coin Walsh transform unitarily. The low part has at most $`s2^R`$ nonzero Fourier entries. Apply (1) to the high part in Fourier coordinates. The norm of its projection onto those low coordinates is at most $`\sqrt{s}\,2^{-W/8}`$ times its norm, less than one half. Consequently $`\|v_{\rm hi}\|_2\le 2\|v\|_2`$ on this particular coin cube, even with unlimited cancellation between different violations. In particular the coefficient at zero gives

```math
        |\mathbb E_y v_{\rm hi}(x,y)|
           \le 2^{1-R/2-W/8}
                 \left(\mathbb E_y |v(x,y)|^2\right)^{1/2}. \qquad (2)
```

For the energy claim the last root is at most $`1+o(1)`$ uniformly. Indeed fixing all other coins, different free filler choices yield distinct full words or full pairs. The counting energy of $`1-v`$ divided by the exponential number of filler choices bounds its mean squared error. This also proves $`L(v)=1-o(1)`$ by the signed norm estimate and the choice of constants. But (2) gives $`|L(v)|\le 2^{-\Omega(n)}`$ after paying $U$. This contradiction proves the count.

## Signed lower bounds with the same inputs

The same numerical contradiction applies to an identity $`p-\beta=v+R'`$ where $p$ is the mean separation of any proposed cut law on the two-copy input, $`0\le\beta\le1`$ and $`\|R'\|_2`$ is subexponential in $n$ in counting norm. Indeed the root on the right of (2) stays bounded and the error has exponentially small signed mean. Yet $`L(p)\le1/2+C_h\sqrt k/m`$ by the constant-shift estimate. Thus any such justification of an additional inverse-polynomial gain above this mark needs the stated count. For a public score on the old cube, use the [counting norm of its average gain or squared gain](approximating-the-real-pair-with-quadratic-signs.md#bounds-for-the-implementation-and-the-proof-of-a-gain) in place of the cut bound. This gives the same price for proving any inverse-polynomial lower bound in this form.

Here the error is controlled in counting norm. An arbitrary slack function positive only on satisfying pairs does not come with this control. In particular the argument does not exclude an arbitrary proof of a gain. The main question about all polynomial-time cuts remains open.
