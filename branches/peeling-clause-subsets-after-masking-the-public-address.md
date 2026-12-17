# Which clause signs would recover the actual address?

BIAS, family 947, December 17, r1879. Work at $`c=1`$ on the [two-word source](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). I use the proposed address only inside the randomized reduction, where the formula generator has the individual shares. The parity chooser on an arbitrary printed input gets no such information.

**Sufficient condition.** Even if all the signs are dependent, a small positive mean in each sufficiently visible singleton group below would give one-sided randomized SAT search. The groups can be found from the supports alone, despite hiding the old clauses inside random affine sums. The natural signs have exactly the desired mean on a single random observation. They fail the group test, including on a checked pair. This leaves the required genuine versus substituted gap open.

## The observations

Let $x$ be the unique old word of length $`n=\lfloor m/k^3\rfloor`$, $`m=2^k`$, and $`t=26k`$. Write $Q$ for the uniform $`t\times n`$ linear part and $a$ for the constant column of the aggregate measurements. The true address is $`Z=Qx+a`$. This uses the first $`2k`$ positions and the measured $`24k`$ suffix positions, with markers zero. Keep all remaining data, even the whole signed print, available to the reduction. Only a proposed $z$ changes in the comparison.

It suffices to consider $C$ proper clauses with each variable in one to $`\Delta`$ clauses for an absolute constant $`\Delta`$. After the usual [isolation and unique extension](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word), make one copy per occurrence and enforce consistency by a directed cycle of implications, omitting singleton cycles. Turn each short implication into two proper clauses using a fresh third variable forced by its own triple with seven forbidden records. This retains a unique extension. Discard unused variables and enlarge $k$ to fit, with polynomially bounded $m$. Leave room for at least three fresh variables. Use disjoint triples fixed by seven clauses each and fix up to two spare bits with all four proper paddings of a unit against the same two names of the last triple. Thus occurrences stay bounded. One can use a separate occurrence of each of three colors in every old clause, inserting extra copies on a cycle to separate neighbors of equal color and using the remaining color for the implication padding. The final spare bits may use the same third color. Neither the colors nor the bound on occurrences impose a new SAT promise.

Index $`p=7LC`$ observations by taking every nonempty subset $`d_i`$ of each clause scope $L$ times, identified with its binary vector. Here $`1\le L\le\mathrm{poly}(n)`$. Denote the forbidden record by $`f_i`$, extended by zeros. Permit arbitrary ordering and arbitrary masks $`u_i\in\mathbb F_2^t`$, even chosen using $z$. The supports are

```math
 H_i=d_i+u_i^\top Q .
```

For $`\chi_v(w)=(-1)^{v\cdot w}`$ the first public signs to try are

```math
 Y_i(z)=-\chi_{d_i}(f_i)\chi_{u_i}(z+a).
```

At $Z$ their agreement with $`\chi_{H_i}(x)`$ averages exactly $`1/7`$, since the nonempty characters sum to $`-1`$ on any nonzero three-bit word. With fixed nonzero masks the agreement at a uniform substitute averages zero. **That statistic uses the missing word.** More generally averaging over all masks including zero gives, for a proposed old word $w$,

```math
 \mathbb E_{i,u} Y_{i,u}(z)\chi_{d_i+u^\top Q}(w)
 = {\bf1}_{Qw=z+a}\,\frac{1-8\,\mathrm{viol}(w)}7 ,
```

where $`\mathrm{viol}`$ is the fraction of unsatisfied old clauses. At true $z$ an additive error strictly below $`8/(7C)`$ and $`1/7`$ in optimizing this expression would recover $x$. Taking the expectation does not supply the optimizer.

For just one uniform observation with its mask fixed nonzero independently, $`H_i`$ is uniform over $Q$ and independent of the old clause and subset. Thus conditional on this one support the agreement at $Z$ really has mean $`1/7`$. This calculation changes when the same $Q$ serves all observations.

## Peeling from the supports

Except with probability $`\eta=\exp(-\Omega(n))`$, each nonzero combination of rows of $Q$ has weight greater than $`6(t+1)`$. This follows by the binomial tail and a union bound over $`2^t-1`$ combinations. This event is simultaneous for all samplers. In this section assume it holds.

Scan the $`H_i`$, keeping representatives for an independent set of masks. A row belongs to the chosen span **in mask coordinates** precisely when it is within Hamming distance $`3(t+1)`$ of a combination of the kept rows. Equal masks give a difference supported on at most $`t+1`$ old subsets. Different masks give larger distance by the triangle inequality. The combination, if present, is unique. Otherwise keep the new row. This recovers the coordinate matrix of the masks up to choice of basis, without $Q$. In particular we know the column space $`\mathcal C\subseteq\mathbb F_2^p`$ of their matrix $U$, even if its rank is smaller than $t$.

Each column of the old subset matrix has weight at most $`R=4\Delta L`$. In each column of $H$ take a minimum weight representative modulo $`\mathcal C`$. Every discrepancy from the old column is a codeword of weight at most $`2R`$. All those discrepancies together have support in the same set

```math
 E=\bigcup_{\substack{v\in\mathcal C\\|v|\le 2R}}\mathrm{supp}(v),
 \qquad |E|\le 2Rt .
```

Indeed take a basis from the small vectors for their span. Equivalently, each vector using a new position doubles the number of available sums. [The Lean check](../lean/RecoveringSparseClauseObservations.lean) proves the common cover and simultaneous agreement outside it. Enumerating the $`2^t`$ combinations or fewer at each step is polynomial here.

For each old bit $j$ let $`I_j(H)`$ contain the indices outside $E$ decoded as $`d_i=e_j`$. The group is visible if $`|I_j|\ge L/2`$. At most $`16\Delta t`$ groups are invisible, since each missing group consumes at least $`L/2`$ distinct erased rows. On all remaining rows one recovers the actual mask from $`u_i^\top Q=H_i+d_i`$ using the generator's $Q$. Group formation itself used only $H$ and size parameters. Cap the scan at $t$ representatives and return empty groups on any inconsistency. A failed mask solution can be scored zero.

## A weaker target than independent noise

Consider any public, polynomially capped sampler of these observations and arbitrary signs $`Y_i(z)`$ using the old formula, generator data, proposed address and its own coins. It must run without $x$. Write $`S_j`$ for the visibility indicator. Suppose, under the true experiment, for every visible group conditional on $H$,

```math
 \mathbb E\!\left[
  \frac{1}{|I_j|}\sum_{i\in I_j} Y_i(Z)\chi_{H_i}(x)
 \,\middle|\,H\right]\ \ge\ \epsilon
 \qquad (1)
```

for a fixed inverse-polynomial lower bound $`\epsilon`$ on every sufficiently large unique source after the reduction. We can ignore the exponentially rare bad matrices by imposing (1) conditional also on good distance. No independence, random-sign refutation, fixed arity or lower bound on $L$ beyond one is required.

Use the two public scores $`S_j`$ and

```math
 g_j(z)=\frac{S_j}{\max(1,|I_j|)}
 \sum_{i\in I_j}Y_i(z)\chi_{u_i}(z+a).
```

Write $`q_j=\mathbb E S_j(Z)`$ and $`A_j=\mathbb E g_j(Z)`$. On good distance the corrected summands times $`(-1)^{x_j}`$ are the agreements in (1). Hence

```math
 \sum_j(1-q_j)\le16\Delta t+n\eta,\qquad
 (-1)^{x_j}A_j\ge \epsilon q_j-2\eta .
```

Try [shifted address extraction](recovering-the-old-word-from-shifted-address-pairs.md#put-the-same-unknown-bit-into-every-shifted-row) for all $`2n`$ scores at both polarities. If one true mean differs from its uniform substitute by at least $`\epsilon/100`$, this suffices. Even the [single challenge](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) gives correlation at least $`\epsilon/(100\cdot 2^t)`$ in absolute value. A score here needs no individual hidden tap. The small planted coefficient premise refers to the full sampling law, including failed print checks if these are used by a score.

Also estimate the $`2n`$ substitute means within $`\epsilon/100`$ by $`O(\epsilon^{-2}\log n)`$ independent trials with sufficiently large constant. Suppose all true to substitute gaps are smaller than $`\epsilon/100`$ and the estimates succeed, which in this case occurs with probability at least $`9/10`$. Retain positions with estimated visibility at least $`1/2`$. Their true visibility is at least $`0.48`$, so the estimated mean of $`g_j`$ gives the correct bit by sign. Each other position costs at least $`0.48`$ in the first sum above. Enumerate their assignments, stopping if there are more than $`40\Delta t`$. This again costs polynomial time. Verify all candidates in both procedures. The second procedure could itself yield a bounded score by generating the candidate afresh independently of the compared print and testing whether a verified word has its proposed address. Its gap on a unique source is the success probability times $`1-2^{-t}`$.

Thus (1) would suffice for verified randomized search with a polynomial cap on arbitrary inputs, including the isolation step. The [reverse transfer](../metrics/2026-12-17-rp-gap.md#the-exact-comparison) would then recover both actual words and output a differing position on promised prints. No comparison here assumes that the public parity chooser receives an address.

## Two checks on recent recovery methods

[Basu, Lin and Manohar, preprint v1, Theorem 3.1](https://arxiv.org/pdf/2611.08114v1#page=12) starts with independent planted noise at fixed supports. With arity $b$, the runtime parameter $`\ell`$ must be at least $`b/2`$ and at most $`n/8`$. The bound on time is $`(n+p)^{O(\ell)}`$. The estimate $`\widehat\epsilon\in(0,1)`$ costs $`p|\widehat\epsilon-\epsilon|`$ in failure probability. A grid of mesh at most $`1/(10p)`$ and verification can pay this for a true common bias. It cannot make the signs independent. Even one nonzero mask gives a dense row on good distance, outside a constant-$`\ell`$ application. The [plain-chain comparison](../metrics/2026-12-17-rp-gap.md#opening-check-on-the-comparison) already rules out relying on the fresh chain equations alone.

In fact the required random-sign refutation on the masked rows would make voting particularly easy if the planting were available. As a necessary numerical test, ignore arity and suppose the **actual** optimum fraction on independent uniform signs were at most

```math
 \frac12+\frac{\gamma\widehat\epsilon}{720\log(pn)}
```

except with probability $`1/(pn)`$, for $`0\lt\gamma\le1`$. The sum-of-squares premise would imply this. Take $t$ pivot columns of $Q$ and optimize over $`\ker Q`$. For each free bit choose the better sign on just $L$ singleton occurrences for it. Extend by the pivots. All other signs remain fair independently of this choice. The expected optimum is at least

```math
 \frac12+\frac{(n-t)\sqrt{L/3}}{2p} .
```

Indeed the sum of $L$ fair signs has second moment $L$ and fourth moment at most $`3L^2`$, giving the stated lower bound on the absolute first moment by interpolation. Since $`p=\Theta(nL)`$, comparison including the exceptional probability forces $`L\widehat\epsilon^2=\Omega(\log^2 n)`$. So a guess within $`1/(10p)`$ would force $`L\epsilon^2=\Omega(\log^2 n)`$ as well. With the assumed independent errors given $H$, all visible group votes at the true address would be correct with high probability by Hoeffding and a union bound, even allowing the bad-distance probability separately. One could try every $z$, complete the few remaining positions and verify. This comparison does not import a theorem on variable arity.

[Anderson, Manohar and Xu, preprint v1, Theorem 4.1](https://arxiv.org/pdf/2609.38367v1#page=11) instead permits arbitrary signs with certified expansion. Its additive loss is $`O(\sqrt{\lambda})\|\widehat P\|_1`$ for predicate $P$, with time exponent $`O(\ell+b/\lambda)`$. A difficulty arises even before pricing accuracy. Consider **any** $b$-uniform lift, $`b\ge2`$, with one edge per observation. Assign each vertex $v$ a linear form $`l_v`$ on the old variables, with the edge sum equal to $`d_i`$ modulo the row space of $Q$. This includes lifts using new vertices or repeated forms, and affine offsets absorbed in edge signs.

On the three-color preparation above let $W$ have three columns and each row the basis vector of its color. Change at most $t$ rows of $W$ so $`QW=0`$, using pivot columns. All but at most $`\Delta t`$ old clauses still have three distinct colors. For each nonzero $`r\in\mathbb F_2^3`$ test the ordinary Boolean assignment $`y_v=\chi_{l_v}(Wr)`$. The mean of the edge products is $`-1/7+O(t/n)`$ for **every** such $r$. Each intact clause supplies all seven nontrivial characters once per repetition. The mean $`A_r`$ of the vertex values satisfies $`\sum_{r\ne0} A_r\ge-1`$, by the same character identity applied separately to each vertex. Thus some $`A_r\ge-1/7`$. The full edge test in [Definition 1.4](https://arxiv.org/pdf/2609.38367v1#page=6) requires the mean edge product to be within $`\lambda`$ of $`A_r^b`$. Consequently

```math
 \lambda \ \ge\ \frac17-7^{-b}-O(t/n) ,
```

with the $`7^{-b}`$ term unnecessary at even arity. The ordinary assignments already exclude vanishing expansion error. Changing the multiplicities, constraints or interpretation of labels can change this test. This argument does not exclude using an unrelated optimizer.

## Signed check and the missing step

[Run the observation check](../experiments/peeling_the_clause_subsets_from_address_measurements.py) with `--print`. Each four-bit source block fixes its first three bits with seven clauses and fixes the tip with one more clause on the first two bits and that tip. The first two singleton groups are tied. In each such group the seven clauses contribute total agreement one and the eighth contributes minus one. The tip contributes only correct singleton observations. This also gives an asymptotic obstruction to (1) for the natural signs with repeated identical nonzero mask and large $n$. The only nonzero column-code word then has full weight, all groups remain visible, and no permutation of the observations removes the ties.

The finite check used $`112`$ bits, $`L=8`$, $`12544`$ observations and five affine address bits. The mask span had rank five in both trials. The exceptional set had size zero in the first and size $`16`$ in the second, where two tip groups carried private directions. After trying all erased positions, the public vote, verification and address test had gap **zero** on all $`32`$ proposals despite the $`1/7`$ true agreement. For comparison only, using the old word to manufacture signs with independent flip probability $`1/32`$ gave $`31/32`$ on the fixed draws. Both are controls on this decision rule. The blocks themselves are easy to solve by other means.

The reduced protected print used the actual five chains per measured bit and a fixed admissible late seed $`742`$. It had $`552240`$ signed names and $`2242051`$ proper clauses. Both words passed every clause after signing and shuffling. The true address was $`18`$ and the packed change at the eight inspected endpoints was $`71`$. This reduced layout tests the input interface. The asymptotic argument uses the original parameters, with no conditioning on finding such a seed. The finite experiment uses a seeded simulation, with no inference of exact uniformity from it. The script at `1f846c328` reproduced the counts from a clean archive. The common-set declarations at `ab78e6873` checked with Lean 4.19, trust zero, on mathlib `c44e0c8ee6` with `propext`, `Classical.choice` and `Quot.sound`.

The remaining step for this route is a public signing rule with informative group means, or a different bounded statistic whose expectation moves when the actual address is replaced. Neither the single-observation bias nor access to more copies of that same experiment supplies the former.
