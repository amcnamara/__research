# The exact weakest positive links that realize a soft clause

Iteration 30. A Boolean factor assigns weight $`\lambda`$ to one forbidden $`r`$-bit word and weight one to every other word, where $`r\ge 2`$ and $`0\lt \lambda \lt 1`$. Allow a hidden variable of any finite alphabet with arbitrary nonnegative unary weights, a single positive pairwise link to each real bit, and arbitrary positive unaries on the visible bits. The least possible maximum Birkhoff contraction coefficient of a link is exactly
```math
 b_{r,λ}=\frac{(1−λ)^{1/r}}{1+\sqrt{1−(1−λ)^{2/r}}}.
```
The formula is attained by a star with $`\le 2^{r}`$ hidden states. At strictly larger budgets its full hidden table can be strictly positive. This prices all positive latent-star encodings of the homogeneous soft clauses used in the IS compiler, including choices of visible fields, arbitrary latent state splitting, and unequal link matrices. [Pairwise physical lift](positive-pairwise-lift.md) · [Homogeneous phase weights](interior-selector-marginal.md)

## OS-CHANNEL. Binary star feasibility up to unary fields

For any strictly positive factor $`T`$ on $`r`$ Boolean variables and any $`0\lt b\lt 1`$ define $`K_{b}`$ on a bit by $`(1-b)J/2+bI`$. A latent-star realization with every link coefficient $`\le b`$ exists exactly when there are $`w_{i}\gt 0`$ such that
```math
 (K_b^{-1})^{\otimes r}\left[T(x)\prod_i w_i^{x_i}\right]
```
is coordinatewise nonnegative. The global positive scalar is immaterial. For necessity fix one leaf. Over all supported hidden states, the ratio of the link's entry at bit one to its entry at bit zero has maximum divided by minimum at most $`((1+b)/(1-b))^{2}`$ by the projective diameter definition. A common positive visible column scaling therefore fits all ratios into $`[t,1/t]`$, where $`t=(1-b)/(1+b)`$. Absorb previous visible unaries into the choice of scaling. After pulling each positive row sum into the hidden unary, the leaf rows are binary probability vectors. The interval of such rows with odds in $`[t,1/t]`$ is exactly the segment between the two rows of $`K_{b}`$. Expressing each hidden row as that convex combination on each leaf and expanding the product gives the stated nonnegative deconvolution. Conversely take the tensor entries after deconvolution as the hidden weights and use the appropriate coordinate of a tuple on each link. Undo the visible scalings. Zero-weight states may be removed. Each link has coefficient $`\le b`$, unchanged by multiplying columns by positive visible weights.

This is also a fixed-arity recognition procedure for other positive binary predicates, by real feasibility of the $`2^{r}`$ inequalities after clearing positive denominators. The explicit clause formula below avoids general quantifier elimination.

## OS-CLAUSE. Symmetrization and the optimal gauge

Flip literals to put the exceptional word at zero and write $`\delta=1-\lambda`$. For any feasible scaling necessarily $`t\le w_{i}\le \lambda/t`$: conditional on fixing the other visible bits the odds on bit $`i`$ in the scaled factor are a mixture of hidden odds in $`[t,1/t]`$, and their exact values are $`w_{i}`$ when another bit is one and $`w_{i}/\lambda`$ when all are zero. In particular $`t\le w_{i}\lt 1/t`$. After division by the common positive factor $`((1+b)/(2b))^{r}`$, the deconvolved entry for hidden ones at $`S`$ is
```math
 \prod_{i\notin S}(1−tw_i)\prod_{i\in S}(w_i−t)−δ(-t)^{|S|}.
```
The product is nonnegative. Every pair $`S`$ of size two must satisfy a strictly positive lower bound, hence every $`w_{i}\gt t`$ in a feasible solution. Odd $`S`$ impose no further condition. For every even $`j`$, average the logarithms of the inequalities for $`\lvert S\rvert =j`$. Concavity of $`\log(1-tw)`$ and $`\log(w-t)`$ implies the same inequality at the common arithmetic mean $`w`$ of all the $`w_{i}`$. Thus one common visible scaling suffices whenever any does.

Put $`a=1-tw`$ and $`u=w/t-1`$. The remaining inequalities require $`\delta \le a^{(r-j)}u^{j}`$ for every even $`0\le j\le r`$. For a given $`w`$ the minimum occurs at $`j=0`$ or $`j`$ equal to the largest even $`j^{*}=2`$ $`\mathrm{floor}(r/2)`$. At $`w_{0}=2t/(1+t^{2})`$, $`a=u=h=(1-t^{2})/(1+t^{2})=2b/(1+b^{2})`$. If $`w\gt w_{0}`$ the $`j=0`$ bound is less than $`h^{r}`$. If $`w\lt w_{0}`$ the $`j^{*}`$ bound increases up to $`h^{r}`$: for even $`r`$ it is $`u^{r}`$; for odd $`r`$ it is a $`u^{(r-1)}`$, whose derivative has the sign of $`(r-1)a-t^{2}u`$, positive for $`0\le u\le a`$. Hence $`\delta \le h^{r}`$ is necessary. Conversely at $`w_{0}`$ every even inequality holds if $`\delta \le h^{r}`$, and all the odd hidden entries are positive. This constructs the star; no additional conditional-odds inequalities need to be imposed on this explicit realization. Solving $`h^{r}=1-\lambda`$ gives the stated threshold. In particular a nearly forbidden pattern has a near-unit optimal link coefficient, even though the hidden alphabet can be arbitrarily large.

## OS-COUNT. Consequence for deterministic counting and repetition

Given a fixed-width soft CNF with clause penalties $`\lambda_{e}`$ and arbitrary positive visible unaries, choose a rational $`b`$ above the largest $`b_{(r_{e},\lambda_{e})}`$ and below $`1/D`$. Use the common rational $`w_{0}`$ and the explicitly deconvolved hidden tables to obtain a positive pairwise model on its literal-factor incidence graph. Unit clauses can be absorbed in visible fields. The binary encodings and common-alphabet lift use constant dimensions for fixed width. EXT-LI-YANG then supplies a deterministic relative approximation scheme on families with self-avoiding-walk counts bounded by a polynomial times $`D^{l}`$. A strict gap below $`1/D`$ permits fixed rational choices for a uniform complexity statement. The graph and arithmetic overhead are polynomial, and this is independent of graph treewidth. [Li and Yang, November 2026 revision, Theorem 1.4](https://arxiv.org/html/2609.12352v3)

Conversely replacing a soft clause of parameter $`\lambda`$ by a single star with all links of coefficient at most $`b`$ requires $`\lambda \ge 1-(2b/(1+b^{2}))^{r}`$. For a high-multiplicity clause the penalty enters exponentially in the multiplicity, so one cannot merge repetitions and freely keep the weak incidence channels of the original physical factors. The result concerns star gadgets with visible unary scalings. Models with loops or alternate global encodings can have other behavior.

The exact checker reconstructs every input row for sampled rational parameters on either side of the threshold and at equality. [Checker](../experiments/positive_pairwise_lift.py)
