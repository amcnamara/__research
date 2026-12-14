# What two-position sign counts reveal about a ternary XOR formula

Consider a clause-dependent sampler given the unsigned scopes of a proper 3-CNF and the complete histograms of the signs in each one- or two-position projection, separately on every scope. Even with unlimited computation on these data, a sampler can have exponentially small probability of producing a word below the SAT verifier's loss threshold. The exact price of supplementing the histograms by classical linear measurements is calculable on a connected degree-12 family. On some signing, the physical relative second moment grows exponentially even when the sampler reads up to $511/512$ of the independent signs per draw.

## A connected set of charges

Let $D$ be the binary incidence matrix of $g$ distinct three-variable scopes. Assume it has row rank $g$. Choose the charge vector $`b\in\mathbb F_2^g`$. On scope $i$, print one clause forbidding each of the four local corners whose parity differs from $`b_i`$. Each proper clause is false on just its own forbidden corner. Every one-position sign histogram is $(2,2)$ and every ordered two-position histogram is $(1,1,1,1)$, for both choices of charge. The loss on the $m=4g$ literal clauses is exactly
```math
                         V_b(x)=|Dx+b|.
```
Every signing is satisfiable. For a concrete family take $`g\ge4`$ with $`3\nmid g`$ on a cycle and use $`(x_i,x_{i+1},x_{i+2})`$ at each site (indices modulo $g$). The homogeneous recurrence gives $`x_{i+3}=x_i`$. Coprimality therefore forces a constant kernel word, and a constant satisfying the homogeneous triple has value zero. The matrix is invertible. The clause incidence graph is connected, every old variable occurs twelve times, and there are no repeated signed clauses.

The theorem also covers connected square grids of growing width. Use a vertex bit at each grid site, one private bit per grid edge, and a triple consisting of the edge's two endpoints and its private bit. The private columns give an identity submatrix. Any charge word has $`2^{n-g}`$ preimages for $n$ old bits on either construction. Pairwise uniform signs hiding a ternary parity are familiar from planted SAT. The quantitative result below concerns the literal verifier and the physical distribution on a fixed explicit set of scopes. [Feldman, Perkins and Vempala](https://arxiv.org/abs/1311.4821)

## Exact passing probability with classical parity reads

Before choosing the old word $x$, the sampler can choose up to $q$ binary readings $`a\cdot b`$ with arbitrary masks $`a\in\mathbb F_2^g`$, adaptively using earlier answers and private randomness. It can also use all the histograms, the scopes, and arbitrary computation. Individual signed clause rows or other charge-dependent metadata before this choice must be accounted for by the measurements in this model. After $x$ is fixed, an encoder or microscopic completion may use the entire signing while retaining $x$. A verifier may score the output on all printed clauses. The same averaging argument and a union bound apply to a polynomial list when its generation uses the same bounded transcript.

Let $`0\le q\le g`$, let $d$ be a nonnegative integer, and set $`B(u,d)=2^{-u}\sum_{j=0}^{\min(u,d)}\binom uj`$. Then
```math
  \sup_{\text{samplers}}\ \min_b \Pr[V_b(x)\le d]=B(g-q,d).
```

To prove the upper bound, give $b$ the uniform law and fix all private randomness. Each nonempty transcript leaf is an affine space of dimension $`u\ge g-q`$ with uniform posterior. Some $u$ coordinates of $b$ project this space bijectively onto the $u$-cube, by selecting independent rows of a matrix whose columns span its translation space. The output $Dx$ is fixed at the leaf. Its errors on these coordinates are exactly $u$ independent fair bits, and every such error counts in the full loss. Thus the leaf passes with probability at most $`B(u,d)\le B(g-q,d)`$. Average over leaves and randomness, then choose a signing with at most the average success. Conversely read any $q$ individual charges, guess the remaining ones independently and fairly, and solve $Dx$ equal to the resulting word. This achieves the stated probability for **every** $b$.

For the native strict test $`V_b(x)\lt m/16`$, use $`d=\lceil g/4\rceil-1`$. A budget at most $`(1/2-\epsilon)g`$ gives an exponentially small worst-case passing probability for any fixed $`\epsilon>0`$. At $`q=\lfloor g/2\rfloor`$ the optimal probability tends to $1/2$. Reading all charges and solving over $`\mathbb F_2`$ produces a perfect old word in polynomial time. These are hard bounds per sampled word. A randomized algorithm can read all $g$ charges with probability $1/g$ and obtain inverse-polynomial passing probability at expected cost one. A coherent oracle for arbitrary masks also changes the result. Phase-querying the uniform superposition of $a$ gives the Fourier character $`(-1)^{a\cdot b}`$, and Hadamards recover $b$ exactly with one query.

## Coherent access to individual signs

For the oracle returning $`b_i`$ at a quantum index $i$, the exact worst-signing probability is the squared norm of the Walsh transform between the query and error Hamming balls. The strict native verifier has critical query fraction $`1/2-\sqrt3/4`$. At 128 charges, sixteen indexed queries pass with probability about $0.969801$. The full physical event below $g/2048$ gives a stronger query requirement for polynomial moment. [Exact coherent query calculation](coherent-indexed-reads-of-signed-xor-clauses.md)

## Concentration in the physical distribution

Use the unguarded affine observations for these clauses on the connected unsigned 24-copy XOR path. There are $K=7m=28g$ physical edge parities. Write $`\pi_b`$ for the full physical law conditioned on the consistent observations and $`Q_b`$ for any full proposal retaining the sampled old word. In each of the two homogeneous reference charts a feasible old word has weight proportional to $`r^{12g+4V_b(x)}`$, where the odd-edge odds satisfy $`r\le2^{-89}`$. Every charge prediction has the same number of preimages. Hence in a chart conditioned on the evidence, the $g$ errors are independent with probability $`p=r^4/(1+r^4)\le2^{-356}`$. One can sample that reference exactly by drawing these errors and a uniform solution to $`Dx=b+\mathrm{errors}`$. Combining the two chart masses gives a mixture of their conditional error laws. For all original fixed strengths and private orders, the upper unnormalized physical comparison costs at most $`F<2^{28g/200}`$ and the denominator is at least the reference denominator. [Syndrome weights, loss identity and all-order comparison](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

Take the event $`S_b=\{V_b(x)\lt g/2048\}`$. In either reference chart, Markov's inequality applied to $`2^{340 V_b}`$ bounds the complementary probability by $`2^{-340g/2048}(1+2^{-16})^g`$. Since $`(1+2^{-16})^{1000}<2`$ and $`340/2048-28/200-1/1000>1/40`$, the full law satisfies
```math
                          \pi_b(S_b)>1-2^{-g/40}.
```
If $`u=g-q\ge g/512`$, every passing loss in $`S_b`$ is below $u/4$. The exact passing theorem and the binomial tilt $1/3$ give a signing with $`Q_b(S_b)\le(2/3^{3/4})^u`$. Cauchy–Schwarz on that event gives
```math
 C(\pi_b,Q_b)=\sum_\omega \frac{\pi_b(\omega)^2}{Q_b(\omega)}
 \ \ge\ (1-2^{-g/40})^2(3^{3/4}/2)^{g-q}.
```
If the proposal can output incompatible physical words, take the event to require compatibility as well as the displayed loss. This can only reduce its proposal probability. The bound applies to any random mixture satisfying the hard read budget on every draw, even with exact thermal completion after the old word is chosen. It establishes a limitation on this preselection of the old word. A reading of each printed charge and binary elimination already suffice to pass every input in the family.

## Finite verification

Run `python3 -B experiments/signed_pair_summaries_on_affine_sat.py`. On the four- and five-site cycles it checks all 1,280 signing/assignment pairs using the repository's literal clause evaluator and seven-syndrome encoder and decoder. A separate dynamic program optimizes every adaptive linear decision tree and every leaf output through five hidden bits. All 90 read-budget and radius optima agree with the formula. Sixty exact reference loss probabilities and the rational inequalities in the physical exponent are checked separately. At $g=128$, the best worst-case probability of passing the literal verifier goes from $`2.0780\times10^{-9}`$ at zero reads to $0.450327$ at 64 reads. [Executable checks](../experiments/signed_pair_summaries_on_affine_sat.py)
