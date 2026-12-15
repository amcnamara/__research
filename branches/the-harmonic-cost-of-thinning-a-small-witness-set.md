# The harmonic cost of thinning a small witness set

December 15, 2026. Family 947. Working proof for `matching-the-harmonic-price-of-isolation-on-small-witness-sets`.

## Two leading constants

Take a Boolean circuit of description length $L$ with a nonempty set of at most $`L^\alpha`$ satisfying words for a fixed positive rational $\alpha$. There is **no affine promise** on the satisfying set. Prune by a randomized transformation that reads the circuit and returns a Boolean filter on its input bits. Only satisfying words passing that filter survive. Use either of these scores.

* **Isolation** scores one for a singleton, zero otherwise.
* **Forcing** scores one when the surviving set is nonempty and a fresh uniform parity of the [odd-power tags](one-witness-from-the-average-over-forced-histories.md#one-activated-input) is constant there. Draw the mask after fixing the filter. Take tag order tending to infinity with the arity, of polynomial cost, as in that construction. The probability includes the fresh mask.

Let $C=1$ for isolation and $C=2\ln 2$ for forcing. Write $\ln$ for the natural logarithm.

1. A single uniform polynomial-time sampler, given the arity and length alone, achieves expected score **at least** $(C-o(1))/(\alpha\ln L)$ on every such circuit, for both scores.
2. Suppose a randomized nonuniform transformation of polynomial size achieves at least $(C+\delta)/(\alpha\ln L)$ for one of the scores, for any fixed $\delta\gt0$, on every such input of every sufficiently large length. Then $\mathrm{NP}\subseteq\mathrm{P/poly}$. In base two, the two numerators at denominator $`\alpha\log_2 L`$ are $1/\ln 2$ and $2$.
3. Conversely if $\mathrm{NP}\subseteq\mathrm{P/poly}$ then polynomial-size circuits can keep just the lexicographically first word by testing satisfiable prefixes. Both scores then equal one. The upper threshold in part 2 concerns a guarantee across lengths. A good score on some isolated lengths does not meet it.

Compare [Ben Daniel, September 2026, v1, Theorem 1.2](https://arxiv.org/pdf/2609.29302v1#page=2), an external preprint. That result uses $`10/\log_2 L`$ with at most $`L^{1/3}`$ solutions, **even on affine sets**. [The prefix argument](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md) gives the corresponding affine comparison at any numerator greater than $2/\alpha$ for isolation. Here we seek the best leading constants under the cardinality promise alone. The new graphs need not be affine. [Dell, Kabanets, van Melkebeek and Watanabe, Theorem 4.4](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf#page=33) establish an inverse-arity upper bound for oblivious isolation using a mixture of sizes. We grant that comparison. Our implication permits a filter to use every gate.

### Why a harmonic sum

For a score $f$ on positive occupancies, extended by $f(0)=0$, write

```math
 V_f(m)=\sum_{i=1}^m \frac{f(i)}i .
```

For a finite reference, start with $N$ labels, draw $k$ from $1$ through $N$ with weights $1/k$ and choose a uniform $k$-subset. For **any** fixed set of size $m$, the unnormalized probability of overlap $i$ is exactly $1/i$ for $1\le i\le m$. Indeed, suppressing out-of-range terms,

```math
 \sum_{k=i}^N\frac{\binom mi\binom{N-m}{k-i}}{k\binom Nk}
 =\frac{1}{i\binom Nm}\sum_{k=i}^N
 \binom{k-1}{i-1}\binom{N-k}{m-i}=\frac1i .
```

The last sum counts by the position of element number $i$. In particular the oblivious singleton game on a universe of $N$ labels has exact value $`1/\sum_{i=1}^N(1/i)`$ by using the same distribution on both sides. Sampling a general subset that way does not by itself give a short filter for a huge universe.

For isolation, $`f(i)={\bf1}_{i=1}`$ and $`V_f(m)=1`$ for $m\ge1$. For forcing put $`f(i)=2^{1-i}`$ on positive integers. For $i$ words the rank of the tag differences is at most $i-1$, hence the true forcing probability is at least $f(i)$. Equality holds when the tags are affinely independent. The power series for $-\ln(1-x)$ gives

```math
 V_f(\infty)=2\ln 2,\qquad
 0\le 2\ln 2-V_f(m)\le\frac{2^{1-m}}{m+1}\quad(m\ge1).
```

For the upper bound on forcing, write $K$ for twice the tag order. The [power-sum argument](one-witness-from-the-average-over-forced-histories.md) gives linear independence of any at most $K$ tags. A dependence would kill the constant and all odd powers up to $K-1$, hence by squaring all powers from zero to $K-1$, violating the Vandermonde determinant. For $i\gt K$ the rank of differences is at least $K-1$ and at least $`\log_2 i`$ by injectivity. Use the decreasing majorant on positive integers

```math
 g(i)=\begin{cases}
 f(i)&i\le K,\\[0pt]
 \min(2^{1-K},1/i)&i\gt K .
 \end{cases}
```

Set $g(0)=0$. The extra sum beyond $K$ is $`O(K2^{-K})`$, splitting at $`2^{K-1}`$. Thus $`V_g(\infty)\le C+o(1)`$ as $K$ grows. For isolation use $g=f$.

## A sampler reaching the constants

Put $D=\alpha\ln L$. Let $q$ be a power of two between $`D^4`$ and $`4D^4`$ for large $D$. Each round independently chooses a uniform binary linear map $A$ from the original input bits to $`\log_2 q`$ bits and a uniform value $b$ of that length. Delete the words with $Ax=b$. Each word is deleted with probability $1/q$. For two distinct words the deletion events are independent, including when one word is zero. This follows by first testing $A(x+y)=0$ and then testing $b=Ax$.

Set $`H_+=q(D+\sqrt D+O(1))`$ rounded to an integer. Give each depth $h$ from zero to $`H_+-1`$ one ticket and depth zero an extra $q$ tickets. Output the filter that survives the first $h$ rounds, using a uniform ticket. The sampler can compute $D$ to bounded additive precision and round all depth probabilities using $`O(\log H_+)`$ fair bits to total variation $o(1/D)$. Each round is a disjunction of binary affine tests. No knowledge of the actual population is used.

To prove the lower bound, start with $m$ words and let $`X_h`$ count survivors after $h$ of the full $`H_+`$ rounds. The probability that the final set is nonempty is at most $`m(1-1/q)^{H_+}=o(1)`$. Fix a positive integer $j\le m$. A step from above $j$ to below $j$ must delete at least two in a predetermined group of $j+1$ of the current words. By pairwise independence the probability of ever skipping $j$ this way is at most $`H_+\binom{j+1}2/q^2`$. Therefore for each fixed $j$ the process leaves state $j$ by the final round with probability at least $1-o(1)$ uniformly in $m\ge j$. The probability of departure on each visit is at most $j/q$. Summing over times,

```math
 \frac1q \sum_{h=0}^{H_+-1}\Pr(X_h=j)\ge \frac{1-o(1)}j .
```

For any fixed cutoff $J$, the score summed over tickets and divided by $q$ is at least $`V_f(\min(m,J))+f(m)-o(1)`$. For $m\le J$, the extra depth-zero weight covers the entire missing tail by the displayed tail inequality, or immediately for singletons. For larger $m$ the bound is at least $`V_f(J)-o(1)`$. Take $J$ arbitrarily large after taking the lower limit. Since $`(H_++q)/q=(1+o(1))D`$, part 1 follows. The depth-zero correction matters to this argument. A single starting word only supplies one unit of normalized occupation without it.

This proof also works for the full universe of $n$-bit words with $D=n\ln 2$, giving uniform leading guarantees $1/(n\ln 2)$ and $2/n$ there. We prove the implication in part 2 only under the polynomial cardinality bound.

## Excluding a bucket after the circuit has been seen

Use the [unique satisfiability source and minimax transfer](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md#one-graph-for-all-prefixes). At source length $\ell$, an instance from $Y$ has one word of $\ell$ padded bits, and one from $N$ has none. Fix arbitrary distributions $\mu$ on $Y$ and $\nu$ on $N$. We use polynomially many tags with logarithmic length. Choose a constant $a$ with

```math
 \frac{C\alpha}{C+\delta}\lt a\lt\alpha.
```

Let $`d=\lfloor a\log_2\ell\rfloor`$, $D=d\ln 2$, $q$ as in the sampler at this $D$ and $`H_-=\lfloor q(D-\sqrt D)\rfloor`$. For each round $i$ from one to $`H_-`$, prepare a random binary linear map $`A_i`$ from $d$ bits to $`\log_2 q`$ bits and a block of $q$ independent source circuits $`E_{i,b}`$ from $\mu$, one per possible value of the map. Use independent blocks.

The input to the pruning transformation is a single circuit with tag $t$ of $d$ bits and input registers $`x_{i,b}`$ of $\ell$ bits. In every block require

```math
 E_{i,A_it}(x_{i,A_it})=1,\qquad
 x_{i,b}=0\quad\text{for all } b\ne A_it .
```

Write all source instances, maps and padding at fixed positions without simplifying gates. The arity is $`d+\ell q H_-`$ and the description has length $L$ between $\ell$ and $`\ell\,\mathrm{polylog}\,\ell`$ by the fixed-layout construction. In particular $\ln L=(1+o(1))\ln\ell$ and $`2^d\le L^\alpha`$. Initially every tag has exactly one witness. The witness graph can be nonlinear in $t$.

Choose fresh independent uniform values $`b_i`$ and consider the nested regions

```math
 R_h=\{t:A_it\ne b_i\text{ for }1\le i\le h\}.
```

Choose $h$ uniformly from zero to $`H_--1`$. A region includes all padded coordinates of its tags when evaluated on the witness graph. The all-positive circuit includes all the maps, exposing them to the transformation. It includes **no information about the $`b_i`$ or the chosen depth**.

### First experiment

Fix the all-positive instance including the maps and fix the transformation coins. The retained tags form an arbitrary fixed set $T$. Let $m$ be its current size inside the region after some rounds and $k$ the size after one more. Given the earlier choices, the fresh $`b_i`$ deletes each current tag with probability exactly $1/q$, even for a zero map. The deletions need not be independent. For $m\gt0$,

```math
 V_g(m)-V_g(k)\ge (m-k)\frac{g(m)}m,\qquad
 \mathbb E[V_g(m)-V_g(k)\mid\text{past}]\ge \frac{g(m)}q.
```

The second inequality holds also at zero. Telescope over all rounds and average the score of $T$ inside the uniform region. Its expectation is at most

```math
 \frac q{H_-} V_g(2^d)\le\frac{C+o(1)}{a\ln\ell}.
```

### Last experiment

Replace $`E_{i,b_i}`$ by independent instances from $\nu$ for $1\le i\le h$. The surviving **input** tags now form exactly $`R_h`$. Every word in that region is unchanged and uses only unmodified sources. This holds at every intermediate replacement as well. Averaged over maps and right sides, the full region after $`H_-`$ rounds has mean size

```math
 2^d(1-1/q)^{H_-}=\exp(\sqrt D+o(1)).
```

Here the logarithmic correction is $O(D/q+1/q)$. Survival of distinct tags is pairwise independent because the maps and right sides are random. The variance is at most the mean. The full region is therefore nonempty with probability $1-o(1)$, hence so is the earlier region. This estimate is on **all tags**. It is never applied to a set chosen after seeing the maps.

The final expected score in that region is at least $(C+\delta-o(1))/(\alpha\ln\ell)$ by the hypothesis, since the region is the entire solution set. Our choice of $a$ gives a positive gap of order $1/\ln\ell$ between the two experiments.

### A tester independent of the challenged source

For each of $`H_-`$ possible steps replace the designated source if its round is at most $h$ and do nothing otherwise. Keep $`R_h`$ fixed along this comparison. Forcing can be evaluated by computing the rank of tag differences after filtering the region, or by sampling one fresh mask. Enumerating $`2^d`$ tags takes polynomial time in $\ell$. The unique witnesses for every unmodified, undesignated source may be supplied as advice. In the changed slot the tester never uses any witness for that source. Even if the filter consults the original circuit during evaluation, the tester has its description with the challenged source plugged in.

By telescoping, some step has expected gain at least the gap divided by $`H_-`$. Fix all other sources, maps, right sides, depth, coins and any fresh mask by averaging. For a positive gain it is a genuine replacement. The fixed data are independent of the source in that position. This gives a polynomial-size Boolean tester accepting on $\nu$ with inverse-polynomial advantage over $\mu$. The size and advantage bounds are uniform over the distributions.

Apply the [finite minimax and sampling argument](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md#from-a-gap-for-distributions-to-a-decider) to pairs of YES and NO instances. The payoff depends only on the two marginals. A mixture of testers separates every such pair. A polynomial sample and one threshold suffice simultaneously for all promised inputs of the given length. The [Valiant–Vazirani transfer](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) then gives part 2. There is no assertion that this advice can be found uniformly.

The same argument applies with $`n^\alpha`$ and $\ln n$ at arity $n$ in place of the two expressions in $L$. A deterministic gate-by-gate encoding into clauses with a unique extension per original input also preserves the argument when its total length is $`\ell\,\mathrm{polylog}\,\ell`$. Include all determined gate values when evaluating a filter or a parity on those extended words. Such values can be computed from the challenged circuit and the known regional input, even at gates whose output is unused. No appeal to a satisfying input of the challenged circuit is needed.

## Checks and scope

[Exact checks](../experiments/harmonic_witness_deletion.py) cover 8,436 harmonic identities, the full deletion law on eight labels and all 255 nonempty subsets for six bucket counts. At $q=4096$, the minimum normalized total singleton occupation before absorption is $0.9998779$. The full eight-word forced occupation is $1.3853322$, below its finite bound $148969/107520$. The one-word value is exactly one. The first numerical comparison incorrectly used the infinite limit as a finite target. The checked comparison uses the eight-word sum.

In a nonlinear two-bit graph on fourteen inputs the 85 regions include four empty ones. The 340 evaluations on a toy observer inspecting the slot descriptions give regional singleton scores $11/64,11/64,7/16,31/64$ along the replacements. This observer is a test of the coupling, without the universal guarantee. A separate [signed activation](one-witness-from-the-average-over-forced-histories.md) uses one body with 343 names and 1,195 active clauses. Its extra gates test two equations per bucket with the old single-equation gates disabled. For three successive cuts on the exact-one triple the surviving counts are $3,2,1,0$. The forced fractions are $1/4,1/2,1,0$. For each of the four depths, two signs and eight representative masks, both marker values agree with the expected acceptance on every original assignment. All 1,024 comparisons pass. This checks the small case directly. It does not measure the asymptotic constant.

[Lean 4.19](../lean/HarmonicWitnessDeletion.lean) checks the potential drop, its finite expectation bound, telescoping and the two deletions needed to skip a small state, at trust zero with standard axioms. The probability estimates, sampler and nonuniform transfer are mathematical arguments. Compared the preprints above, the black-box isolation bound, harmonic subset selection and radio contention searches. No priority claim. The construction gives no predictor of which bit is forced. Even a collapse to polynomial-size circuits would leave the uniform question, including the implication from an external $P=\mathrm{BQP}$, open.
