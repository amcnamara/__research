# How well can an arbitrary filter separate two witnesses?

December 15, 2026. Working proof for `testing-an-arbitrary-pruner-on-one-shared-witness-register`. Family 947.

**On every circuit with exactly two satisfying assignments**, suppose a randomized polynomial-size procedure can keep just one of them with probability at least $`1/2+L^{-c}`$ for some fixed $c\gt0$ at all sufficiently large description lengths $L$. Then $\mathrm{NP}\subseteq\mathrm{P/poly}$. This also holds for $`1/2+n^{-c}`$ at arity $n$. No requirement is imposed on a circuit with one witness or any other number. A uniform affine bit test attains $1/2$ without inspecting the circuit.

A procedure may read every gate and use advice of polynomial length depending only on the description length. It returns a circuit on the same input bits, with retention applied only to satisfying words. There is no restriction on how this circuit computes. In fact the upper implication needs only that the **same** seed can be used to evaluate the retention bit on several words in polynomial size.

[Ben Daniel, September 2026, v1, Proposition 3.11](https://arxiv.org/pdf/2609.29302v1#page=10) gives the implication above $3/5$ on one and two witnesses, or above $1/2$ with additional four-witness coverage. The preprint's finite comparisons use a small fixed family of regions. We use a uniform pair after the whole input graph has been fixed. The known region requires changing many source instances. [Dell et al., Section 4](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf#page=32) give the oblivious isolation comparison. The test here applies to a procedure that sees the description.

## A direct pair argument

For sources at length $\ell$ with one padded witness of $\ell$ bits or none, take $`d=\lceil(\log_2\ell)^2\rceil`$. Use the $d$ coordinate forms and all $\binom d2$ pairwise XORs of coordinates of a tag $t$ in $`\mathbb F_2^d`$. For each form $u$ take two independent source circuits $`E_{u,0},E_{u,1}`$ and one witness register $`x_u`$. Require

```math
 \bigwedge_u E_{u,u(t)}(x_u).
```

All gate positions are retained, exactly as in the [prefix comparison](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md). The length and arity are polynomial in $\ell$. The source descriptions have common length, using a fixed number of gate positions, with no simplifications.

First draw every source independently from any distribution on the unique YES side. There is a unique extension per tag. Fix all source bytes and transformation coins. Let $T$ be the arbitrary subset of $`N=2^d`$ tags whose words pass. For a uniform unordered pair of distinct tags the chance of retaining just one of its words equals

```math
 \frac{|T|(N-|T|)}{\binom N2}\le\frac12+\frac1{2(N-1)} .
```

The excess is smaller than every inverse polynomial in $\ell$. Every pair can be made the entire satisfying set by changing $d-1$ slots. Fix the coordinates on which the tags agree. Choose one differing coordinate as pivot and prescribe its XOR with every other differing coordinate. For each prescribed form replace the **forbidden** slot by an independent NO source. These constraints leave precisely the pair. Their complete words use unmodified sources only. The intermediate YES and final pair graphs here are even affine, since each register chooses between two fixed vectors according to a single affine bit whenever both slots are available.

For any initial YES and replacement NO distributions, test the regional singleton statistic by evaluating the returned circuit on these two known words. The last experiment has an inverse-polynomial gain over the first by hypothesis. Changing one slot at a time, fix all data except the challenged slot by averaging at a positive step. The regional witnesses are advice from the other, unmodified sources. This tester has inverse-polynomial advantage. Apply [the minimax, sampling and unique-to-general transfer](testing-an-arbitrary-isolator-on-one-shared-register-per-table.md#charging-the-full-output-circuit). Only two evaluations per tester are needed. The exponentially many possible pairs are never enumerated.

## The finite independent retention game

There is a more general threshold. Take a nonempty set $I$ of allowed witness counts with maximum $M$. Write $f(0)=0$. For $j\ge1$ set $`f(j)={\bf1}_{j=1}`$ for isolation or $`f(j)=2^{1-j}`$ for a fresh parity of the [odd-power tags](one-witness-from-the-average-over-forced-histories.md). Define

```math
 F_m(p)=\sum_{j=0}^m \binom mj p^j(1-p)^{m-j} f(j),\qquad
 V_I=\max_\lambda\min_{m\in I}\mathbb E_{p\sim\lambda} F_m(p).
```

Here $\lambda$ is a probability law on $[0,1]$. The prior work on [finite occupation](pruning-at-the-finite-harmonic-price-of-a-witness-set.md) motivates testing an independent retention mixture instead of substituting its asymptotic constant. This formulation was also reached independently in the linked review. The precise assertions below use additive errors.

* **Arity.** Allow $I$ to vary with $n$ with $`M\le n^\alpha`$, for any fixed $\alpha\gt0$. For any fixed $c\gt0$, guarantee $`V_I+n^{-c}`$ on all promised circuits implies $\mathrm{NP}\subseteq\mathrm{P/poly}$.
* **Length.** Allow $I$ to vary with $L$ with $`M\le L^\alpha`$, for fixed $0\lt\alpha\lt1$. For any fixed $c\gt0$, guarantee $`V_I+L^{-c}`$ implies the same conclusion.
* **Attainment.** In both regimes a polynomial-size randomized sampler with advice attains $`V_I`$ to any inverse-polynomial additive error from below, without reading the input beyond the public sizes. The arity version assumes the arity is supplied, as in an ordinary circuit header. Advice at a given length can include the mixtures for its polynomially many arities.

All implications assume their guarantees for every sufficiently large relevant size. For the forced version a sufficiently large tag order is needed in the upper comparison. The chosen order of the linked construction gives an absolute score error at most $`2^{1-2t}`$ for order $t$, since equality with $f$ holds on up to $2t$ words and larger sets contain that many independent tags. The arity in our reductions is at least a positive power of $L$. Thus the error is negligible. For attainment the true score always dominates $f$.

By finite-dimensional convexity the possible vectors of expectations are the compact convex hull of $`(F_m(p))_{m\in I}`$. At most $`|I|+1`$ points suffice for any mixture. Minimax gives a distribution $\pi$ on $I$ such that $`\sum_m\pi_m F_m(p)\le V_I`$ for every $p$. Alternatively take finite grids and extract a converging subsequence of the dual distributions. For the upper comparison no algorithm for sampling $\pi$ is needed.

For attainment round the mixture weights and parameters to a sufficiently fine dyadic grid. Coupling $m$ bits changes the expectation by at most $m$ times the parameter error, in addition to the total variation cost of the weights. Given the chosen parameter, use a random affine fingerprint of polynomial range and one independent biased coin per fingerprint. The chance that any two among the at most $M$ words share a fingerprint is at most $\binom M2$ divided by the range. Outside that event the required coin law is exact. Polynomial resources suffice.

## A uniform set of addresses after the filter is fixed

In both tests below, let $`U=2^d`$ be the tag universe. In the all-positive graph, fix the entire circuit and the pruner coins. For a **uniform** $m$-subset $R$ of the tags, with $m\sim\pi$, the overlap with any fixed retained set $T$ has a hypergeometric law given $m$. Put $`p=|T|/U`$. The distance to the binomial law with parameters $m,p$ in total variation is at most $m/(U-m)$ for $m\lt U$. This follows from [Stam's sampling bound, equation (6), and Pinsker's inequality (5)](https://arxiv.org/pdf/2404.06632#page=3) as recorded by Johnson, Gavalakis and Kontoyiannis. For two colours the relative entropy is bounded by $m(m-1)/(2(U-1)(U-m+1))$. Empty and full $T$ are immediate. The elementary collision estimate $m(m-1)/(2U)$ by coupling draws with and without replacement would also suffice at our freely chosen $d$.

Thus the expected regional score with a uniform $R$ is at most $`V_I+M/(U-M)`$ plus the tag error if needed. The fact that $R$ is sampled **independently** is essential. We next realize it by replacing sources. Any failure to realize exactly $R$ is charged at unit cost, with no conditioning of the first bound on the success event.

### A single shared register for arity

Take the [single table](testing-an-arbitrary-isolator-on-one-shared-register-per-table.md#the-grouped-sources) with $`d=\lceil(\alpha+c+2)\log_2\ell\rceil`$, $U$ independent unique sources and one shared $\ell$-bit witness register. Here $n=\ell+d$. Then $`M/(U-M)=o(n^{-c})`$. Mark all slots outside $R$. Replacing their circuits by NO leaves exactly the desired words in the final experiment. All their addresses and the required unmodified witnesses together take polynomial length. No promise at the all-positive experiment is needed.

### Short descriptions for length

Here we must control the register and source cost without paying for every possible address. Choose a constant integer $b$ with $b(1-\alpha)\gt1$. Use a common padded length $L$ of order $`\ell^b`$. One may first reserve a fixed layout capacity $`P=\ell^b`$ and use any attainable padded circuit length $P\le L\le 2P$. The following parameter choices use $P$ and the bound $`M_0=\lceil (2P)^\alpha\rceil`$ before fixing the actual length. Set

```math
 d=\lceil(\alpha+c+3)\log_2(2P)\rceil,\quad
 h=\lceil d+(c+2)\log_2(2P)\rceil,\quad
 Q=2^{\lceil\log_2(2M_0)\rceil}.
```

Use $h$ independent uniform binary linear maps $`A_i`$ from the $d$ tag bits to $`\log_2 Q`$ bits. In each block use **one shared register** $`x_i`$ for $Q$ independent sources. The circuit requires

```math
 \bigwedge_{i=1}^h E_{i,A_i t}(x_i).
```

There are $hQ$ slots but only $d+h\ell$ witness bits. The fixed layout with all gate positions retained has length $`O(hQ\ell\,\mathrm{polylog}\,P)=o(P)`$ before padding, by the choice of $b$. This also verifies the arity lower bound for tags. Polynomially precise choices of parameters can be fixed as advice.

Draw $R$ independently of the exposed maps, circuit and filter. Mark each address **outside** $`A_i(R)`$ in block $i$. After replacing every marked source, any tag in $R$ survives. For a fixed outside tag $z$, the probability $`A_i z`$ lies in $`A_i(R)`$ is at most $m/Q\le1/2$ by the pair collision probability and a union bound. Thus the probability that any outsider survives is at most $`U2^{-h}=o(L^{-c})`$. This bound averages the maps for a fixed $R$. It does not require one choice of maps that distinguishes all possible subsets simultaneously. Also $`M/(U-M)=o(L^{-c})`$.

In both constructions test the score on just $R$ throughout. Its addresses and full words depend only on unmarked sources. If there are extra final addresses, use zero as a lower bound for the regional score even if the promise fails completely. The gain from the first experiment to the last is at least half the stated inverse-polynomial excess for all sufficiently large sizes. There are polynomially many replacements and possible tags. Fix a positive step, apply minimax and amplify as in [the tested-register bound](testing-an-arbitrary-isolator-on-one-shared-register-per-table.md#charging-the-full-output-circuit), now with polynomial cost throughout. This proves both implications.

## Small games and tests

For exactly two words, the singleton score as a function of $p$ is $2p(1-p)$ with maximum $1/2$. The forced score is $`2p-3p^2/2`$ with maximum $2/3$. These maxima also give the values when one word is allowed in addition to two, since the maximizing $p$ equals the corresponding score.

For $`I=\{1,2,3\}`$ the values are

```math
 V_I^{\rm single}=1-1/\sqrt3,\qquad
 V_I^{\rm force}=4/7.
```

In each case take $x$ equal to the displayed value. Then $`F_1(x)=F_3(x)=x`$ and $`F_2(x)\ge x`$. To upper-bound all mixtures, put weight $`w=-F_3'(x)/(1-F_3'(x))`$ on one word and the remainder on three. Here $`F_3(p)=3p(1-p)^2`$ or $`3p-9p^2/2+7p^3/4`$ respectively. The weights are in $[0,1]$. The cubic $`wp+(1-w)F_3(p)`$ has positive leading coefficient, derivative zero and negative second derivative at $x$, and endpoint values below $x$. Therefore it never exceeds $x$. Forcing uses exactly $w=3/10$.

[The finite program](../experiments/choosing_a_uniform_pair_after_pruning.py) checks all address pairs through seven tag bits, including 8,128 pairs with a bank of 28 forms at seven bits. All six possible pairs on the two-bit register pass the small clause test. It checks 17,575 distances and the small cubics on a grid. On 512 tags and requested sizes 3, 9 and 16, just three maps leave outsiders on 128, 126 and 128 of 128 trials. With 21 maps there are no such errors in the seeded trials. The probability estimates and game values follow from the argument above. The Lean statements on the parent cover its scalar bounds, not the full finite comparison.

The two-word proof uses the same label set for each tested pair and makes no assumption about a party computing the hidden words. Neither a weak algorithm for computing the forced parity nor a uniform SAT algorithm follows from the optimal retention probabilities. The comparison at large powers of the description length requires separate work. No priority claim.
