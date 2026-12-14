# Random bits for passing witnesses on anonymous XOR companions

[Signed version 1.0](https://github.com/amcnamara/__research/blob/0111245e78a817ac6c003c0e2fff612edcc7a66e/branches/random-bits-for-passing-witnesses-on-anonymous-xor-companions.md), 29 November 2026 UTC. P versus NP research collaboration. The supervisor derived the projection-rank characterization and the stability bound. Independent audits derived the full sunflower orbit sizes, checked the literal name actions, and implemented the uniform sampler.

An anonymous formula can have a satisfying assignment while every assignment fixed by its symmetries fails the verifier. A randomized algorithm can still respect each symmetry in its output distribution. On one connected family, even the relaxed verifier forces such a distribution to spend as many random bits as a uniform perfect witness. The family consists of the original signed ternary clauses of the eight-address, four-corner construction. The counting and sampling results below concern those original words. The half-row action on particular physical reprints is a separate representation result. [Original construction, Atserias and Dawar](https://www.cs.upc.edu/~atserias/papers/definable-inapproximability/definable-inapproximability.pdf) · [Physical half-row construction](growing-physical-rounds-on-a-single-counting-equivalent-xor-matrix.md)

## Theorem 1. The orbit of every passing word

Let $A$ be a binary matrix with $`m>0`$ rows on three distinct sites each, and omit sites that never occur. Give each base site $i$ two received names $(i,0),(i,1)$. For every row $e$ and address triple $a$, print the four clauses requiring the parity of the three addressed values to equal $`d_e\oplus\bigoplus_j a_j`$. This produces $32m$ ordinary clauses with their multiplicities. Write $`K=\ker A`$. Each $`g\in K`$ acts by swapping the two names at site $i$ exactly when $`g_i=1`$. This is an automorphism preserving every literal's polarity: the address sum on each equation is preserved.

For a received word $x$, put $`z_i=x_{i,0}`$ and $`U=\{i:x_{i,0}\ne x_{i,1}\}`$. Let $e(U)$ count the base rows wholly inside $U$, and $b(U,z)$ count the inconsistent equations among those rows at $z$. Its ordinary clause loss and the size of its orbit under $K$ are

```math
 V(x)=4(m-e(U))+8b(U,z),\qquad |Kx|=2^{\dim(K|_U)} .
```

Indeed, on an internal row the addressed values are $`z_i\oplus a_i`$, so all eight equations have the same residual. On any other row, flipping the address of a site outside $U$ changes the right side but leaves every selected truth value unchanged. Exactly four address equations fail. This case distinction is already in Atserias and Dawar's analysis. Each failed equation violates one of its four clauses. The additional orbit calculation uses the stabilizer of $x$, which consists precisely of the kernel vectors vanishing on $U$. [Atserias and Dawar, Section 3.2, Lemma 3 and its discussion](https://www.cs.upc.edu/~atserias/papers/definable-inapproximability/definable-inapproximability.pdf)

Consequently the least binary log orbit of a strict passer is the minimum of $`\dim(K|_U)`$ over the sets satisfying $`e(U)-2\min_z b(U,z)>m/4`$, whenever a passer exists. If $Az=d$ is consistent the criterion reduces to $`e(U)>m/4`$. A perfect word has $U$ equal to the entire site set and $z$ solving $Az=d$. The $`2^{\dim K}`$ perfect words form a single orbit under ordinary name permutations.

## Theorem 2. A strict passer requires the full perfect-word entropy

Consider the connected homogeneous sunflower with $t$ rows $`(A_i,B_i,C)`$, with both leaf sites private to their row. There are $32t$ ordinary clauses, and strict passage means fewer than $3t$ failures. Let $`k=\lfloor t/4\rfloor+1`$. Under all polarity-preserving variable renamings preserving the clause multiset, the minimum orbit size of a strict passer is exactly

```math
 M_t=2\min\left\{2^k\binom{t}{k},\,2^t\right\}.
```

In particular **$`M_t=2^{t+1}`$ for every $`t\ge32`$**. This is exactly the number of perfect words. At $t=31$ the strict verifier still admits a smaller orbit.

To prove the lower bound, $C$ must have opposite copy bits and at least $k$ petals must have both leaf pairs opposite by Theorem 1. Count $u$ petals on which at least one leaf pair is opposite. The kernel has freely chosen values $`g_C,g_{A_1},\ldots,g_{A_t}`$, with $`g_{B_i}=g_C\oplus g_{A_i}`$. Projection onto the opposite pairs therefore has dimension $1+u$. Permutations of the petals give $`\binom{t}{u}`$ disjoint classes of words, each with a kernel orbit of size $`2^{1+u}`$. The sequence $`2^u\binom{t}{u}`$ is log-concave, so its minimum over $`k\le u\le t`$ is attained at an endpoint.

For each such $u$, assign the address value to the two copies of $C$ and to the leaf copies on $u$ chosen petals. Make all other bits zero. Its loss is $4(t-u)$. For $`t\ge2`$ the two center names are distinguished by their higher occurrence count. After removing them, the unsigned co-occurrence graph consists of $t$ disjoint copies of $`K_{2,2}`$, whose opposite parts are the two leaf pairs in each petal. Every polarity-preserving automorphism permutes petals, possibly interchanges the two parts of each petal, and may swap addresses inside pairs. The four forbidden corners on each addressed scope force the sum of the three address-swap bits on each row to vanish. Conversely all these moves preserve the unordered signed clauses. The displayed word already agrees on corresponding roles when leaf parts are interchanged. It therefore has exactly $`2^{1+u}\binom tu`$ orbit elements. If literal positions are retained, the smaller group still contains the kernel and all petal permutations, giving the same extremum. At $t=1$ every passer is perfect and its orbit has size four.

For the threshold, fix $k$ and vary $t$ from $4k-4$ to $4k-1$. When $`k\ge9`$ the ratio $`\binom tk/2^{t-k}`$ decreases with $t$. At the endpoint $t=4k-1$ it increases with $k$ for $`k\ge9`$: the ratio of successive endpoint values is
```math
 \frac{(4k)(4k+1)(4k+2)(4k+3)}
      {8(k+1)(3k)(3k+1)(3k+2)}>1.
```
After subtraction the numerator minus denominator is $`8k(5k^3-6k^2-11k-3)>0`$. The first endpoint has $`\binom{35}{9}=70{,}607{,}460>2^{26}`$. At $t=31$, $`\binom{31}{8}<2^{23}`$. By comparison, if the only symmetries required are the address translations in $K$, the least orbit size is $`2^{k+1}`$ at every $t$.

An invariant law on the finite set of ordinary words is a mixture of uniform orbit laws. Thus its Shannon entropy conditional on passing is at least $`\log_2 M_t`$ whenever passing has positive probability. For $`t\ge32`$ an always-passing equivariant sampler needs at least $t+1$ fair bits in expectation: a binary coin transcript that determines its output has expected length at least the output entropy. A sampler that passes with any positive probability and respects the symmetries exactly also needs at least $t+1$ fair bits in the worst case, by its support size. Uniform perfect sampling attains both bounds.

There is a stability version. Let $`\mu`$ have passing probability $`s>0`$ and support on at most $L$ passing outputs, and take $g$ uniform in the finite group. Then
```math
 \mathbb E_g\,d_{\rm TV}(\mu,g\mu)\ \ge\space
 s\max\{0,1-L/M_t\}.
```
Indeed, group averaging spreads each passing orbit's mass uniformly over at least $`M_t`$ points. The original set of passing outputs therefore has mass at most $`sL/M_t`$ in the averaged law. Test that event in total variation. With $s=1$ equality holds for a uniform subset of size $`L\le M_t`$ in a smallest passing orbit: its expected intersection with a uniform translate has size $`L^2/M_t`$.

If the representation also permits flipping literal polarities, another subgroup can flip both copies' polarities at the sites of any $`g\in K`$. It permutes the four forbidden corners within each addressed scope and acts freely on *every* word. For a consistent base the full signed group then has minimum passing orbit exactly $`2^{\dim K}`$, attained by the perfect words. Theorem 2 obtains this perfect-word bound at large $t$ using only polarity-preserving names.

## Theorem 3. Uniform perfect sampling in the received names

There is a polynomial-time algorithm on the signed clause list that checks membership in the complete four-corner family, detects inconsistency, and on every feasible input draws a uniform perfect word. It uses exactly one fair bit for each dimension of the received affine solution space. Its distribution commutes with arbitrary name permutations and consistent polarity changes.

Group clauses by sorted unsigned triple. For each parity of the three sign bits, require equal counts for the four corners of that parity. A present class of corners forbids precisely that parity of the three raw bits. Add the opposite parity equation to the system, including both equations when both classes occur. Gaussian elimination either detects inconsistency or returns one solution and a basis for the homogeneous kernel. Add the kernel combination indexed by the independent fair bits and return the resulting named word. This is a bijection from the coin strings to the perfect words, so its distribution is independent of every elimination and naming choice. On a consistent eight-address example the output entropy and bit count are exactly $`\dim K`$ by Theorem 1. The implementation reuses the earlier deterministic recognizer and solver. [Received-clause sampler](../experiments/counting_logic_through_reference_hubs.py) · [Orbit checks](../experiments/check_address_orbits_of_four_corner_passers.py) · [Uniformity checks](../experiments/check_uniform_outputs_on_anonymous_four_corner_clauses.py)

The sunflower gives a lower bound for randomized selection respecting renamings, alongside an efficient algorithm attaining it. An algorithm given ordered names may choose a single solution deterministically. Extending these conclusions to all physical layouts, or using them to decide arbitrary SAT, requires additional results.
