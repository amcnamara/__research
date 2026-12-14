# A deterministic list of words from the real span of the clause marginals

Let $`W\subseteq\mathbb R^N`$ be a rational linear space of dimension $`d>0`$. There is a deterministic polynomial-time construction of a list $`E\subseteq\{-1,1\}^N`$ satisfying
```math
             (W\cap[-1,1]^N)/(2\sqrt{8d})\ \subseteq\ \mathop{\mathrm{conv}}\nolimits E .
```
The list uses $O(N(Nd+d^2))$ words. Thus a single list works for **every satisfying word** whose sign vector lies in $W$. The hidden mixture gives simultaneous signed bias at every site. Some listed word has Hamming agreement with that witness of at least $`N/2+N/(4\sqrt{8d})`$. Constructing the list takes polynomial time in the input bit length even when $d$ grows.

To obtain $W$ from ordinary proper signed clauses, group clauses on each identical triple. Enumerate the permitted corners and take their local convex hull, imposing the resulting constant-size rational constraints on a global vector of singleton means. Intersect with the sign cube. An empty relaxation certifies unsatisfiability. Take the linear span of this polytope as $W$. One can find it by optimizing in both directions of each basis vector orthogonal to the span of the points found so far, inserting any point outside that span. Every actual solution is included. Other polynomially computable valid equations or local tables can be used with the same construction. The dimension is measured on the **original output sites**. A bound $`d=O(N^{1-2\epsilon})`$ gives margin $`\Omega(N^{-1/2+\epsilon})`$. A dimension below $`N/\log N`$ by a growing factor beats the [formula-independent guarantee](weak-literal-advice.md#how-much-bias-is-independent-of-the-input). These conclusions concern the promised class of instances.

## Balancing the coordinate vectors

Write a vector of $W$ as $`w_i=a_i^\top c`$, with rational $`a_i\in\mathbb Q^d`$ spanning $`\mathbb R^d`$. Construct probabilities $`p_i`$ such that $`M=\sum p_i a_i a_i^\top`$ is nonsingular and $`a_i^\top M^{-1}a_i\le2d`$ for every site. Start uniformly on any $d$ linearly independent rows. While a leverage exceeds $2d$, mix mass $`\theta=1/(4d)`$ toward that row. The matrix determinant lemma gives a determinant multiplier
```math
 (1-\theta)^d\bigl(1+\theta a_i^\top M^{-1}a_i/(1-\theta)\bigr)>9/8.
```
The determinant is at most $`(\max_i\|a_i\|_2^2)^d`$, and the input basis gives a positive starting determinant of polynomial bit length. There are polynomially many rational updates, each increasing the probability denominator length by $`O(\log(d+1))`$.

Factor $`M=L D L^\top`$ with unit triangular $L$ and positive diagonal $D$, exactly over the rationals. Choose powers of two $`\sqrt{2d D_{jj}}\le h_j<2\sqrt{2d D_{jj}}`$, and put
```math
 v_i=\mathop{\mathrm{diag}}\nolimits(h)^{-1}L^{-1}a_i,\qquad
 u=\mathop{\mathrm{diag}}\nolimits(h)L^\top c.
```
Then $`\|v_i\|_2\le1`$ and $`v_i^\top u=w_i`$. For every $`w\in W\cap[-1,1]^N`$, one has $`\|u\|_2^2\le8d\,c^\top M c=8d\sum_i p_i w_i^2\le8d`$. The matrix computation uses no witness.

## Preserving the first moments with polynomially many signs

For independent fair signs $`z\in\{-1,1\}^d`$, define the rational score
```math
 f_i(z)=\tfrac12\mathop{\mathrm{Im}}\nolimits\prod_{j=1}^d(1+\mathrm i\,v_{ij}z_j).
```
Its absolute value is at most $`\exp(\|v_i\|_2^2/2)/2<1`$. Its first Fourier coefficients give $`\mathbb E[z_jf_i(z)]=v_{ij}/2`$ exactly. Also $`\mathbb E[zz^\top]=I`$. The bounded first-coefficient interpolant is the classical imaginary Riesz product. [Blei, equations 5.64–5.68](https://arxiv.org/pdf/1812.05412#page=43)

These two moment identities admit an exact, constructible polynomial support. The feature vector consists of the $Nd$ entries $`z_j f_i(z)`$ and the $`\binom d2`$ off-diagonal products $`z_jz_k`$. For a fixed sign prefix let $`P_i`$ be the product of the already assigned factors. The conditional mean of $`z_j f_i`$ is $`z_j\mathop{\mathrm{Im}}\nolimits P_i/2`$ if $j$ is assigned, and $`v_{ij}\mathop{\mathrm{Re}}\nolimits P_i/2`$ otherwise. A pair's conditional mean is its product if both signs are assigned and zero otherwise.

Start from the empty prefix and its target moment vector. Extend every retained prefix by both choices with half its mass. In the convex hull of these explicit conditional vectors, the original target remains feasible. Select a basic feasible solution for the weights, retaining at most $`1+Nd+\binom d2`$ prefixes. Repeat for all $d$ coordinates. Each LP uses the same original target; the conditional products have polynomial bit length, as do the new basic weights by determinant bounds. This yields an exact law $`\pi`$ on the retained full sign vectors with both required moments.

For a target $w$ and its $u$ above, assign weight proportional to $`\pi_z|\langle u,z\rangle|`$ to the score row $`\mathop{\mathrm{sign}}\nolimits(\langle u,z\rangle) f(z)`$. The normalizer $`Z=\mathbb E_\pi|\langle u,z\rangle|`$ is at most $`\|u\|_2`$ by the covariance identity, and is positive for $`u\ne0`$. The resulting mean is **exactly** $w/(2Z)$. To produce actual Boolean words, include both overall signs of every threshold rounding of $f(z)$: draw one uniform threshold in $`[-1,1]`$ and set site $i$ to $+1$ if it is below $`f_i(z)`$. This has mean $`f_i(z)`$ and at most $N+1$ distinct words, enumerated by sorting the scores. Symmetry includes zero in the list's convex hull, so scaling down gives the stated inclusion. Neither the threshold enumeration nor prefix compression uses $w$.

The determinant update is a finite-design leverage-balancing step. Vector-to-sign conversion is also used for optimizing bilinear objectives. Here one explicit finite Boolean list simultaneously represents the targets in a whole cube section, using only rational conditional moments. [Wynn, *Results in the Theory and Construction of D-Optimum Experimental Designs*](https://doi.org/10.1111/j.2517-6161.1972.tb00896.x) · [Alon and Naor, *Approximating the Cut-Norm via Grothendieck's Inequality*](https://web.math.princeton.edu/~naor/homepage%20files/cutnorm.pdf)

## A spectral Hamming certificate when the local means have full dimension

There is a second application where the satisfying word need only have a large projection. For a rational subspace $`U\ne0`$ let $P$ be its orthogonal projector and $`\ell=N\max_i P_{ii}`$. Use its basis rows above and the uniform design $`M=A^\top A/N`$, where $A$ has rows $`a_i^\top`$. Then $`a_i^\top M^{-1}a_i=NP_{ii}\le\ell`$. Replace $2d$ by $`\ell`$ in the rational whitening step. For $x=Pw=Ac$ this gives $`\|u\|_2\le2\sqrt{\ell/N}\|x\|_2`$, with no coordinate bound needed on $x$. The first-moment construction produces mean $x/(2Z)$ with $`Z\le\|u\|_2`$. Consequently the list contains a word of Hamming agreement at least
```math
                 N/2+\sqrt N\,\|Pw\|_2/(8\sqrt{\ell})
```
with each target sign word $w$. The zero-projection case follows from symmetry. This list is constructed without $w$.

Detect disjoint pairs of complementary proper OR clauses on the same scope, each giving a signed NAE test. For any selected $`m_0`$ such pairs, let $B$ contain their signed three-site incidence rows. Every satisfying word obeys the **exact** identity $`\|Bw\|_2^2=m_0`$, because each signed row sums to $+1$ or $-1$. Thus any rational $`U,\tau>0`$ with $`B^\top B\succeq\tau(I-P)`$ certifies $`\|Pw\|_2^2\ge N-m_0/\tau`$. One direct rule uses $`U=\ker B`$ and tests dyadic values of $`\tau`$ by exact rational PSD tests. The matrix, its kernel and the coherence $`\ell`$ come from the printed signs and scopes. An input with $`m_0/\tau\lt N`$ and small $`\ell`$ produces a quantitative whole-word guarantee even when every singleton mean is locally free.

For example, take three $q$-site classes $A,B',C$ and a $D$-regular bipartite multigraph on two copies of $`[q]`$, with normalized incidence matrix $T$ of second singular value at most $`\rho\le1/4`$. For each $i$, independently enumerate two neighbors $j,k$ with multiplicity and print $`\mathrm{NAE}(A_i,B'_j,C_k)`$ as two proper clauses. This gives $`m_0=qD^2`$ tests and $N=3q$ sites. In $`B^\top B/D^2`$, the three diagonal blocks are identity; the upper off-diagonal blocks are $`T,T,T^\top T`$. The two-dimensional space of class constants summing to zero is its kernel, and the common constant has eigenvalue three. On the within-class mean-zero spaces the off-diagonal block norms are at most $`\rho,\rho,\rho^2`$; Cauchy–Schwarz or the maximum block row sum bounds the full perturbation norm by $`2\rho`$. Thus $`\tau=D^2/2`$ works, $`P_{ii}=2/N`$, and the agreement surplus is at least $`N/(8\sqrt6)`$ toward **every** satisfying word. Site sign flips and an arbitrary relabeling conjugate this calculation. Fixed-degree, connected, growing examples follow by a sufficiently large fixed power of a lazy regular expander walk, keeping its multiplicities. The three copies are different physical sites even at a loop. [Regular expander construction](sampler-counterexamples.md)

The unsigned NAE local tables all admit an open neighborhood of zero singleton means. Nevertheless the computed spectral kernel gives linear Hamming surplus. Arbitrary old proper clauses can be placed on $C$ with satisfiability preserved: constant opposite values on $A,B'$ extend every old model. Occurrence stays bounded for bounded-occurrence old clauses and fixed $D$. A word agreeing extensively on the three-class formula may still fail old clauses on $C$. This shows why its guarantee alone cannot decide that embedded SAT problem.

## Connected bounded-occurrence formulas with many distinct coordinates

In one block with $`q\ge6`$ a multiple of six, let a Boolean site indicate each nonempty **proper interval** of $`\{1,\ldots,q\}`$. For every nonsingleton interval split it into its contiguous floor/ceiling halves, and impose $`\text{parent}=\text{left}+\text{right}`$ over the integers. On the three Boolean sites this has three permitted corners and is printed by the five other proper OR rows. On the three equal consecutive thirds impose exactly one true, again by five proper OR rows. Induction computes every interval indicator as a sum of singleton indicators, and the thirds force their total to one. Conversely every choice of one position has a unique extension. Any interval is used as a child at most four times, since its length and left/right status allow at most two parent lengths. Degree remains bounded. The length-two intervals connect all neighboring singleton sites.

With $b$ blocks the local hulls enforce these same real equations, so the linear span of the signed singleton means on **all** $N=b(q(q+1)/2-1)$ sites has $`d\le b(q-1)+1`$. Before further clauses this is equality: each block has its own $q-1$ independent probability differences, and the common affine origin adds one direction. All proper intervals are nonconstant, and only a prefix and the complementary suffix can be equivalent up to negation. Identifying such pairs still leaves $`\Theta(bq^2)`$ different coordinate functions. For $q$ of order $b$, the resulting bias is $`\Omega(N^{-1/3})`$.

One can add any bounded-occurrence proper 3SAT on $b$ inputs, representing each input by membership in its block's first half. Both values have realizations in every block, so satisfiability is preserved, as is the dimension upper bound. A connected old incidence graph joins the blocks. In particular an unrestricted hidden mixture for this specific reduction image can coexist with an NP-hard exact search problem. The [one-call transfer](folded-literal-advice.md) requires its own physical image.

## A sharp limitation of the information used by this constructor

On a cycle of length $`N\ge4`$ coprime to three, impose $`x_i\oplus x_{i+1}\oplus x_{i+2}=b_i`$ by four proper clauses per scope. The kernel recurrence gives a three-periodic sequence and the only constant kernel word is zero. Hence every signing has a unique word, and these words range over the entire cube. Each parity tetrahedron contains an open neighborhood of the zero vector of **sign means**, for both choices of $`b_i`$. Therefore the local singleton polytope has full linear span for every signing. The Fourier loss coefficients of degrees one and two also vanish identically on every packet. A library that only sees the scopes, this span, and those aggregated coefficients must output the same list on all signings. The random-target bound from the formula-independent result then limits its worst-case margin to $`O(\sqrt{\log(2|E|)/N})`$. The printed cubic signs separately allow exact Gaussian elimination. This obstruction specifies exactly which observations lose the needed information.

The [rational controls](../experiments/source_rounding_advice.py) check the balanced embedding, prefix moments, actual threshold-word mixtures, interval gate scopes and cyclic parity obstruction.
