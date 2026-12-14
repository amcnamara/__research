# Conditioned product outcomes of a cubic exact-one tensor

Let $`p_\kappa`$ be the largest probability of any designated computational word of the normalized state obtained by applying three arbitrary invertible complex two-by-two matrices to $`W=|100\rangle+|010\rangle+|001\rangle`$. Each matrix has condition number at most $`\kappa`$. Then

```math
 p_\kappa\le\frac1{1+(16/27)\kappa^{-4}},\qquad
 p_\kappa^{-1}-1=\frac{16}{27}\kappa^{-4}+O(\kappa^{-6})\quad(\kappa\to\infty).
```

This prices an original-witness readout even when the wire bases destroy the variable equality and clause singleton supports. Record every variable-side occurrence bit and measure the bit difference on each Bell link. Together they give the raw clause word. Keep it whenever it consists of singletons and is constant at each variable. The clause words are independent computational draws from their normalized transformed tensors. The bases and their orientations may depend on the entire input. On the connected three-solution prism, inverse-polynomial verified success requires $`m/\kappa^4=O(\log m)`$, and this suffices. At the critical scale $`m/\kappa^4\to\lambda`$ with $`m,\kappa\to\infty`$, the optimal probability converges to $`\exp(-16\lambda/27)`$. This readout grants the tag of every individual variable port. [Support-preserving Bell corrections](correcting-bell-outcomes-on-the-planar-cubic-sat-reduction.md) · [Original planar SAT reduction](planar-hardness-of-pinned-even-factors-on-cubic-permissions.md)

## Three conditional determinants

Permute the output rows so the target is $000$. Scale each matrix $`A_i`$ so its first row $`(a_i,b_i)`$ has norm one. This leaves output probabilities and condition numbers unchanged. Then $`|\det A_i|\ge1/\kappa`$, since its largest singular value is at least one. Write $`c_S`$ for the output amplitude with ones exactly on $S$. Its zero amplitude is $`T=\sum_i b_i\prod_{j\ne i}a_j`$. We may assume $`T\ne0`$, and set $`r_S=c_S/T`$. For distinct $i,j,k$, conditioning the original $W$ on the first row at $k$ gives a two-by-two matrix with entries $`b_k,a_k,a_k,0`$. Taking its determinant after transforming its two remaining legs gives

```math
 c_\varnothing c_{ij}-c_i c_j=-\det(A_i)\det(A_j)a_k^2.
```

Moreover $`2|T|\le\sum_k |a_k|`$. Indeed in the sum of the three pair bounds $`|a_k|(|b_i a_j|+|b_j a_i|)\le |a_k|`$, by Cauchy–Schwarz, each original absolute term occurs twice. Power mean gives $`(\sum |a_k|)^4\le27\sum|a_k|^4`$. Thus

```math
   \sum_{i\lt j}|r_{ij}-r_i r_j|^2
        \ge \kappa^{-4}\frac{\sum_k |a_k|^4}{|T|^4}
        \ge \frac{16}{27}\kappa^{-4}.
```

Let $`L=\sum_{S\ne\varnothing}|r_S|^2`$ and $`X=\sum_i|r_i|^2`$. The Euclidean norm on the left before squaring is at most $`\sqrt{L-X}+X/\sqrt3`$, using $`\sum_{i\lt j}|r_i|^2|r_j|^2\le X^2/3`$. If $`L\le3/4`$, this expression is at most $`\sqrt L`$, by concavity of the square root at $L$. The other case gives $`L>3/4>(16/27)\kappa^{-4}`$ directly. Hence the target probability $1/(1+L)$ obeys the first inequality. This proof applies to every target and every complex filter, including singular-value directions with arbitrary phases.

## A filter attaining the leading constant

Use first row $`u=(1,1)/\sqrt2`$ and second row $b(v+u/3)$, where $`v=(-1,1)/\sqrt2`$. Apply this same filter at all three legs and permute the output bits to place the large atom at any desired singleton. Direct expansion about $000$ gives

```math
 r_i=0,\qquad r_{ij}=-4b^2/9,\qquad r_{123}=16b^3/27,\qquad
 L=\frac{16}{27}b^4+\frac{256}{729}b^6 .
```

In the $u,v$ coordinates the filter has rows $(1,0),(b/3,b)$. For $`\kappa\ge2`$ choose the smaller positive root of $`b^{-1}+10b/9=\kappa+\kappa^{-1}`$. The trace of the squared singular values divided by their product verifies that the condition number is exactly $`\kappa`$. The root is $`\kappa^{-1}+O(\kappa^{-3})`$, establishing sharpness of $16/27$. At $`\kappa=1`$ the known exact largest product probability is $4/9$. The uniform first direction $`(\sqrt{2/3},1/\sqrt3)`$ on all three legs attains it. [Wei and Goldbart, *Geometric measure of entanglement and applications to bipartite and multipartite quantum states*, Physical Review A 68 (2003)](https://doi.org/10.1103/PhysRevA.68.042307)

Preserving both original computational supports already forces diagonal wire filters. An invertible product transforming a three-bit equality state with two nonzero terms into the same two-dimensional support must preserve or exchange the two basis lines on every leg. To see this, flatten at one leg. The other two legs span two rank-one matrices inside the diagonal pencil. The only rank-one lines of that pencil are the two coordinate lines. Invertibility forces distinct images, and applying the same argument at another leg covers the third matrix. The orientation of the flips must agree within each equality star. The inverse transposes are again monomial at the clause. A nonzero bit translation cannot preserve its three singleton words. Thus every flip is absent when the actual named supports are required. The more general raw readout above accepts any verified measured singleton pattern.

## Consequence for the connected SAT source

At clause $j$ write $`q_{ji}`$ for the probabilities of the three singletons, indexed by the three known periodic solutions. They can sum to less than one. The probability that the raw word is a solution is $`\sum_i\prod_j q_{ji}`$. By Hölder it is at most $`\prod_j(\sum_i q_{ji}^m)^{1/m}`$. The same extremizing local choice can be installed at every clause in common solution order. Compactness after normalizing each matrix to largest singular value one ensures the supremum is attained. If $`P_{\kappa,m}`$ denotes this optimum, then

```math
    p_\kappa^m\le P_{\kappa,m}\le3p_\kappa^m .
```

When $`p_\kappa\ge1/2`$, one also has $`P_{\kappa,m}\le p_\kappa^m+(1-p_\kappa)^m`$. Under a coordinate cap $`p_\kappa`$ and total mass at most one, convexity places as much mass as possible in the two largest coordinates. These inequalities give the claimed critical limit and inverse-polynomial threshold. For $h$ informed *clause* edits, a fixed target needs all but $h$ of its singletons to match. Stochastic domination by independent Bernoulli trials bounds the best success between $`\Pr[\mathrm{Bin}(m,1-p_\kappa)\le h]`$ and three times that value, capped at one. Aligning all clauses to one solution attains the lower bound.

The experiment checks 12,000 exact Gaussian-integer slice determinants and 4,000 complex product atoms. It exhausts 110,592 triples of invertible integer matrices with entries in $`\{-1,0,1\}`$ for the equality-support claim, checks 10,200 rational filter amplitudes, and samples both the transformed clause halves and their matched inverse-transpose variable halves. A recovered raw assignment yields a zero-loss complete word on the actual 456-vertex printer. Choosing the favorable clause directions from an arbitrary planar SAT input remains a separate algorithmic requirement. [Explicit filters](../experiments/conditioned_product_outcomes_of_a_cubic_exact_one_tensor.py) · [Exact and native controls](../experiments/check_conditioned_product_outcomes_of_a_cubic_exact_one_tensor.py)
