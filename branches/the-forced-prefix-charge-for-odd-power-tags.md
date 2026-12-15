# What the odd-power tags cost on a fixed order of prefixes

December 15, 2026. Family 947. Independent test of [the regional hybrid](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md) with the [public forced-mask encoding](one-witness-from-the-average-over-forced-histories.md). All logarithms are base two.

A transformation reads the full description of a Boolean circuit of length $L$ on $n$ ordered witness bits. Its satisfying set is promised nonempty and affine. Fix a retention predicate on the original words before drawing a fresh uniform parity mask. Success means that at least one word remains and that all the retained words have the same parity of their odd-power encodings. The common bit need never be predicted. A uniform independent offset exchanges the signs and leaves success unchanged.

**Consequence.** Suppose polynomial-size randomized transformations return polynomial-size predicates with expected success at least $`c/\log L`$, for a fixed $`c\gt0`$ on every sufficiently large such input with at most $`L^\alpha`$ satisfying words. Then $`\mathrm{NP}\subseteq\mathrm{P/poly}`$ already for

```math
\alpha\gt C/c,\qquad
C=2+\sum_{i\ge1}2^{1-2^i}=2.632843018\ldots .
```

The same holds replacing $L$ by $n$ in both bounds. For a union of explicitly displayed binary affine systems, polynomial total display length suffices for the same implication at success $`\Omega(n^{-\delta})`$ for $`0\le\delta\lt1`$ without a cardinality promise. This second implication is already in the regional argument. The first replaces its constant $3$ for general injective codes by $C$ for the specific public code. The new constant is sharp to leading order for the fixed-order prefix comparison below. It need not be sharp for other comparisons.

[Ben Daniel, October 2026 v1, Theorem 12.4](https://arxiv.org/pdf/2610.11432v1#page=20) charges each affine component in the union. [The September preprint, Theorem 1.2](https://arxiv.org/pdf/2609.29302v1#page=2) treats arbitrary pruning at a particular logarithmic singleton rate. Grant both singleton results and the regional hybrid. The point of the independent check is what can be evaluated with only the untouched slots known, and how to use actual mask probabilities instead of a reciprocal count. There is no improvement claimed for singletons.

## A fee one can compute without a witness in a changed slot

Write the original word $x$ as a field element in the public binary extension of degree at least $n$. Set

```math
t=\max(3,\lceil\log(n+1)\rceil^2-1),\qquad
E(x)=(1,x,x^3,\ldots,x^{2t-1}).
```

Expand field symbols in binary. The probability of forcing on $m$ distinct words is zero at $`m=0`$ and otherwise $`2^{1-r}`$, where $r$ is the binary rank of their tags. Indeed the leading constant allows both constant answers. Any set of at most $`2t`$ tags is independent. A binary dependence gives zero power sums at degree zero and the listed odd degrees. Squaring supplies all missing degrees through $`2t-1`$. The Vandermonde matrix on distinct words excludes the dependence, including when a word is zero. Thus the fee

```math
 f(m)=
 \begin{cases}
 2^{1-m}&1\le m\le 2t,\\[0pt]
 0&\text{otherwise}
 \end{cases}
```

underestimates the true probability by at most $`\epsilon=2^{1-2t}`$. On positive integers it is convex. At the cutoff the last negative difference repeats the preceding one, then becomes zero. No convexity across zero is needed.

On a known affine region, substitute its free parameters into each displayed component of the returned predicate. Enumerate solutions to the resulting linear system by elimination, stopping that component after $`2t+1`$ distinct points. Merge equal original words, including across components. A single saturated component already gives fee zero. Otherwise this calculates the exact truncated fee using polynomial work. For unrestricted predicates enumerate the region when it has polynomial size. Neither calculation uses the parity mask.

## The optimal distribution on ordered prefixes

Fix an order of $d$ binary coordinates. A test chooses a depth $j$ and a prescribed prefix of length $j$. An adversary has chosen a subset $T$ of the binary cube before the test. Pay $`f(m)`$ for the number $m$ of its words in the region. One can attach an injective witness graph to the cube throughout. Define

```math
 c_i=\begin{cases}
 2^i & i\lt0,\\[0pt]
 f(2^i) & i\ge0,
 \end{cases}
 \qquad K_{rj}=c_{r-j}\quad(0\le r,j\le d).
```

Choose unnormalized weights $w$ solving $`Kw=\mathbf1`$, and let $`Z=\sum_jw_j`$. Subtracting half the next equation cancels all later weights. With $`b_i=c_i-c_{i+1}/2`$ for $`i\ge0`$, the equations become

```math
\begin{aligned}
 b_0 w_i&=\frac12-\sum_{j\lt i} b_{i-j}w_j &&(i\lt d),\\[0pt]
 w_d&=1-\sum_{j\lt d}c_{d-j}w_j .
\end{aligned}
```

Here $`b_0=3/4`$ and $`0\le b_i\le c_i`$. The tail $`\sum_{i\ge1}c_i\lt0.64`$ by its first three terms and a geometric bound on the remainder. Induction gives $`0\lt w_i\le2/3`$ before the last weight and $`1/2\lt w_d\le1`$. The coefficients have common denominator dividing $`2^{2t+1}`$, so a product of at most $`d+1`$ copies of a fixed denominator of $`O(t)`$ bits, allowing the factor three, suffices. The depth law has polynomial description.

Draw depth $j$ with probability $`w_j/Z`$, then a uniform prefix. The expected fee is at most $`1/Z`$. To prove this, put $`M_j(0)=0`$, and for $`0\le r\le d-j`$ set

```math
 M_j(2^r)=\sum_{h=j}^d w_h c_{r+j-h}
 =1-\sum_{h\lt j}w_h c_{r+j-h}.
```

Interpolate linearly on the intervals between consecutive knots, including the first interval from zero to one. Each function is increasing in the weak sense and concave. Indeed $`M_j(1)\gt1/2`$ by the tail estimate and every value is at most one. This bounds the slope from one to two by the initial slope. For subsequent intervals each difference $`c_i-c_{i+1}`$ with $`i\ge1`$ is nonnegative and decreases, since $`c_{i+1}\le c_i/2`$. The interval lengths double.

The unnormalized expected fee remaining at a node of depth $j$ with $m$ accepted leaves below it is at most $`M_j(m)`$. This is exact at depth $d$. For child counts $`a,b`$ with $`a+b=m`$, use

```math
 w_j f(m)+\frac{M_{j+1}(a)+M_{j+1}(b)}2
 \le w_j f(m)+M_{j+1}(m/2)\le M_j(m).
```

The last inequality is equality at every knot by the formula, even for $`m=1`$ by the geometric negative indices. Between consecutive positive knots both interpolants are linear in $m$ and the integer fee lies below its chord. Empty subtrees cost zero. This proves the induction. At depth zero every positive integral argument gives one.

For sharpness use $`T_r`$ with the first $r$ coordinates free and the rest fixed to a uniform translation. Any fixed prescription at depth $j$ has expected fee $`K_{rj}`$. Choose $r$ with probability $`w_{d-r}/Z`$. Reversing both axes transposes $K$, hence every prescription now has expectation $`1/Z`$. This also proves the lower bound against a nonuniform choice of prefix values. For the actual power tags the minimax value lies between $`1/Z`$ and $`1/Z+\epsilon`$, with equality to the lower bound whenever $`2^d\le 2t`$. These assertions keep the coordinate order fixed in advance.

Finally sum the equations over $r$. Replacing each column sum by the bilateral sum $`C_t=\sum_{i\in\mathbb Z}c_i`$ changes the total by at most $`\sum_i |i|c_i=O(1)`$ since every weight is at most one. Thus $`d+1=C_t Z+O(1)`$. As $`d\le n`$ grows, the omitted positive tail in $`C-C_t`$ and the tag error are negligible in $d$. The value is $`C/d+O(d^{-2})`$.

## Checking the advice in the hybrid

Use the [same padded input layout](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md#one-graph-for-all-prefixes). Let $`Y,N`$ denote unique-witness and empty circuits of a common source length $`\ell`$ with padded witness slots of size $`q=\ell`$. Circuits in $Y$ have one accepting padded word, including all padding checks. Write

```math
 H(u,x_1,\ldots,x_d)=\bigwedge_{i=1}^d H_{i,u_i}(x_i),
 \qquad u\in\mathbb F_2^d,\quad n=d(q+1).
```

Keep every gate slot, in order, with the same layout at every prefix and replacement. For $d$ logarithmic the length satisfies $`n\le L=O(d\ell\,\mathrm{polylog}\,\ell)`$. The transformation sees all circuit bytes. The following sampling is a proof of existence for circuits with advice.

Fix **any** laws on $Y$ and $N$. Draw the $`2d`$ slots independently from the former. The graph $`x_i=w_{i,0}+u_i(w_{i,0}+w_{i,1})`$ of the unique words is affine. The transformation and its coins do not see the random prefix test. Conditional on this entire starting circuit and those coins, the retained set projects to a fixed subset of the binary cube. The regional fee averaged over the test is therefore at most $`1/Z`$.

For a test $`(j,a)`$, replace in order the $j$ slots $`(i,1-a_i)`$ for $`1\le i\le j`$ by independent draws from $N$. Use identity steps after step $j$ up to $d$. The chosen region uses just the $`2d-j`$ untouched witnesses, at **every** step. A partial replacement still gives a nonempty affine graph by fixing only the corresponding bits. At the end the region equals the entire satisfying graph. If the guaranteed success is at least $`1/Z+\epsilon+\gamma`$, the final expected fee is at least $`1/Z+\gamma`$.

The same transformation coins can be used along the comparison. Some single replacement increases the expected fee by at least $`\gamma/d`$. By averaging, fix the prefix, the other circuit bytes and the coins. Also fix the untouched witnesses as advice. This joint data has the same law on both sides and is independent of the varying slot in the coupling. In particular, **never condition on whether two sampled circuits have equal bytes**. The procedure can compare them if it wishes. A presumed unique witness of the challenge is never supplied. Turn the fee into a Boolean response by comparing a uniform dyadic coin with the fee, and fix that coin by averaging too.

The result is a tester of common polynomial size with mean on $N$ minus mean on $Y$ at least $`\gamma/d`$. Against any joint law on $`Y\times N`$, the expected difference depends only on the marginals, so the preceding independent sampling argument applies. Finite minimax gives a distribution of testers achieving that gap for every pair. Fix $`O((\ell+1)d^2/\gamma^2)`$ independent testers by a tail bound and union bound over all inputs, and advise a separating threshold for the two empirical frequencies. Empty promise sides require only constants. This proves the unique promise decision with advice. Grant [Valiant and Vazirani, Theorem 2.5](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) with the usual fixed list by amplification and a union bound as in the regional proof. Unsatisfiable inputs give only empty prunings. We obtain $`\mathrm{NP}\subseteq\mathrm{P/poly}`$.

For an explicit union take $`d=\ell^k`$ with $`k\gt\delta(k+1)`$. Then $`\gamma=1/d`$ suffices eventually and the regional test is polynomial. For arbitrary pruning choose $`C/c\lt b\lt\alpha`$ and $`d=\lfloor b\log\ell\rfloor`$. The full graph has at most $`2^d\le n^\alpha\le L^\alpha`$ words and can be enumerated on a known region. Both logarithms are asymptotic to $`\log\ell`$. The gap is at least a positive constant times $`1/\log\ell`$. These implications are nonuniform and conditional on the indicated transformations. The public circuit trials below do not realize those transformations. There is no conclusion on $P$ versus $`\mathrm{NP}`$ even assuming $`P=\mathrm{BQP}`$.

## Reproduction and limits

[The fee and regional evaluator](../experiments/a_weighted_prefix_for_forced_odd_power_masks.py) and [independent controls](../experiments/coded_affine_filters_on_whole_hybrid_graphs.py) run with

```sh
python3.14 experiments/coded_affine_filters_on_whole_hybrid_graphs.py
```

* Exact optimization over all splits and a separate reversed dual check pass through depth eight for several cutoffs. The untruncated values at depths one through four are $`3/4,18/31,864/1817,663552/1646455`$. At $`(d,t)=(1000,99)`$, the scaled value $`d/Z`$ is about $2.62619$ and the largest reduced weight denominator has $`22514`$ bits.
* At depth four the 65,536 subsets of one affine graph on eight bits have maximum expected fee $`663552/1646455`$ with actual power tags. Replacing them by the original word with a leading one gives $`1491429/3292910`$ at the same weights. The improved bound does use the encoding.
* Direct enumeration agrees with the regional evaluator in 4,329 cases, including 1,870 singletons and 25 above the cutoff. A transformation reading all the one-bit truth tables and returning repeated systems has expected regional fee at successive replacement counts given by numerators $`663552,497664,755712,1008384,1259383`$ over $`1646455`$. Its first step decreases. The telescoping comparison does not require monotonicity.
* Six original bits describe three tag choices and their unique one-bit witnesses. Proper ternary clauses impose the affine graph, and added clauses select subsets of sizes four, three, one and zero. At width zero the four signed bodies each have 2,087 names. Use a basis of the mask projections onto the live words to represent the uniform joint parity law exactly. Counts in order dead, forced zero, forced one, flexible are $`(0,2,2,28),(0,2,2,12),(0,2,2,0),(2,0,0,0)`$. All 360 completed marked words were checked against their expected verdicts on the sparse public prime rows. No expansion of a large uniform history space was run.

[Lean 4.19](../lean/WeightedOddMaskPrefixes.lean) checks the scalar weight, slope, split and truncation inequalities at trust zero with standard axioms. The tree induction, advice and minimax arguments are mathematical proofs. Priority is open.
