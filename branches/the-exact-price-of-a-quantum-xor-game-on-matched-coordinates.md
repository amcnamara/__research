# The exact price of a quantum XOR game on matched coordinates

December 15, 2026. Family 885. Working argument for `computing-the-entangled-bias-of-two-maximally-entangled-questions`.

## What the spectrum tells us

Use two independent players, no communication, two-outcome local observables and arbitrary finite prior entanglement. The score is bias. Let the Hermitian game matrix have trace norm at most one and be supported on the span of the matched vectors $`|i,i\rangle`$ in known local bases. Use coefficients $`K_{ij}`$ so the score on a compressed operator $C$ is

```math
 \sum_{i,j} K_{ij} \langle i,i|C|j,j\rangle .
```

Thus $K$ is the transpose of the game on that subspace. Write $`c_{ij}=|K_{ij}|`$. Then

```math
 \begin{aligned}
 \omega^{me}=\omega^{nc}&=\max_{\sigma}\sum_i c_{i,\sigma(i)},\\[0pt]
 \omega^*=\omega^{os}&=\min\left\{\sum_i t_i:
       t_i\ge0,\ \ t_i t_j\ge c_{ij}^2\ \text{for all }i,j\right\}.
 \end{aligned} \qquad (1)
```

The first line uses a maximally entangled prior of freely chosen size and ordinary permutations. The second uses any prior and takes the supremum. The two right sides are the common-list and two-list relaxations of [Regev and Vidick, equations (11)–(12) and (16)–(17)](https://arxiv.org/pdf/1207.4939#page=17), with [the matrix conventions here](near-perfect-quantum-xor-games-from-two-matrix-bounds.md#precisely-which-matrix-sets). The minimum is a second-order cone problem since each two-by-two matrix with diagonal $`t_i,t_j`$ and off-diagonal $`c_{ij}`$ must be positive semidefinite.

In particular, for two equiprobable maximally entangled questions in local dimension $N$, use the [relative unitary](two-maximally-entangled-questions-on-a-reversible-clock.md#a-weighted-bound) with eigenvalues $`\lambda_i`$. The signs are opposite. Take $`K_{ij}=(1-\bar\lambda_i\lambda_j)/(2N)`$. This calculation works even for nonorthogonal questions. At all-even permutation cycles the value one is attained. At cycle lengths **3, 3, 2**, the second expression is $25\sqrt3/48$ and **no finite prior attains it**. Below we obtain its exact loss for every prior rank that is a power of three and a relative asymptotic at all ranks.

The weighted permutation idea is also used for [two changing referee rays](rank-exchange-as-two-referee-rays-merge.md#the-assignment-with-an-arbitrary-discarded-pair). The harmonic prior comes from [van Dam and Hayden](https://arxiv.org/abs/quant-ph/0201041). [Regev and Vidick, Claim 5.6](https://arxiv.org/pdf/1207.4939#page=27) already require unbounded rank for a different game as the bias approaches one. Here the two questions are both maximally entangled and the limiting bias is strictly below one. The rate in this example is a power of rank.

## Why both relaxations are exact here

In the common-list representation $`T=\sum_k X_k\otimes Y_k`$, the matrix with entries $`|\langle ii|T|jj\rangle|`$ has row and column sums at most one by Cauchy–Schwarz on the four square sums. Fill the deficits to a doubly stochastic matrix. Its value against nonnegative $c$ is no larger than a maximum assignment. To implement any permutation, take monomial unitaries $U,V$ in the same positions with entry products cancelling the phases of $K$. On each side put the corresponding unitary in the upper right block and its adjoint in the lower left block, with the two diagonal blocks zero. A shared two-level maximally entangled state averages the assignment and its adjoint, which have the same real score. This proves the first line.

For the two-list bound use the representation with row sum $`\sum_k X_k X_k^*\le I`$ and column sum $`\sum_k Y_k^*Y_k\le I`$. Charge

```math
 c_{ij}|X_k(i,j)Y_k(i,j)|
 \le (t_i |X_k(i,j)|^2+t_j |Y_k(i,j)|^2)/2 .
```

Summing proves the upper bound. It also holds for commuting strategies by the [compression to two lists](near-perfect-quantum-xor-games-from-two-matrix-bounds.md). The elementary [Schmidt calculation](two-maximally-entangled-questions-on-a-reversible-clock.md#a-weighted-bound) suffices for the ordinary tensor model.

**Saturation.** Remove zero rows with their zero columns, priced at zero. On the remaining coordinates take logarithms of the prices. The constraints on $`y_i=\ln t_i`$ are $`y_i+y_j\ge2\ln c_{ij}`$ on positive entries. The objective $`\sum_i\exp(y_i)`$ is strictly convex. A nonempty sublevel under the constraints is compact, since upper bounds on all $`y_i`$ imply lower bounds via at least one neighbor per coordinate. At the unique minimizer there are symmetric nonnegative numbers $`m_{ij}`$ with

```math
 \sum_j m_{ij}=t_i,\qquad
 m_{ij}>0\ \Longrightarrow\ c_{ij}=\sqrt{t_i t_j}.                \qquad (2)
```

Indeed the gradient must be a nonnegative combination of the active normals $`e_i+e_j`$. Otherwise a separating direction increases or preserves all tight left sides and decreases the objective for a sufficiently short step. For a diagonal constraint include twice its multiplier in $`m_{ii}`$. Conversely (2) certifies optimality by the first-order inequality for the exponential.

Give the prior probabilities $`p_a=1/(a H_D)`$ for $1\le a\le D$, where $`H_D`$ is the harmonic sum. At each $i$ partition the positive integers into sequences directed to neighbors $j$ with frequencies $`m_{ij}/t_i`$ for positive $`m_{ij}`$. For example use consecutive blocks of lengths $1,2,\ldots$ with counts rounded to within one. Pair the $`k`$th occurrence from $i$ to $j$ with the $`k`$th occurrence from $j$ to $i$. A diagonal sequence pairs with itself. Keep just the pairs with both positions at most $D$. On the two local spaces swap each such pair of basis vectors $(i,a),(j,b)$, with Alice inserting the cancelling phase in each direction. The phases are conjugates and a loop phase is real. Set both observables to zero on unused positions, a fair sign there. These are Hermitian contractions.

For an oriented active pair the kept positions satisfy $`a\sim k t_i/m_{ij}`$ and $`b\sim k t_j/m_{ij}`$. Its $`k`$th contribution is $`c_{ij}\sqrt{p_a p_b}\sim m_{ij}/(kH_D)`$, and the number kept is asymptotic to a positive constant times $D$. Summing the harmonic tail after any fixed initial segment yields limit $`m_{ij}`$. The full score tends to $`\sum_i t_i`$. This also proves equality for the commuting value. No finite attainment is inferred from this rounding.

For the two maximally entangled questions in **even** dimension the first line in (1) is attainable without a shared prior. Sort the eigenvalues around the circle and pair opposite indices in this order. To prove optimality of this involution, make two copies of each point. Each permutation gives a perfect matching of the doubled list, with the same sum of chord lengths. Perturb to distinct points on the circle in the same order. Every two edges in a maximum matching must cross in their interiors, since the diagonals of a strict cyclic quadrilateral together exceed either opposite pair of sides by the triangle inequality. Each edge therefore has equally many vertices on either side and pairs opposite positions. Taking the perturbation to zero proves the claim. The phases of this involution already give Hermitian observables without the extra two-level resource.

## Two triangles and a transposition

Let $P$ be the permutation with cycles of lengths $3,3,2$. Use the identity and $P$ as above. Work in units of **eight times** the bias until the last division. Thus $`c_{ij}`$ in the following calculation is just the half-chord. Write $b=\sqrt3/2$. The four groups of eigenvalues are $1,-1,\zeta,\bar\zeta$ with multiplicities $3,1,2,2$, where $\zeta=\exp(2\pi\mathrm i/3)$. Use price $1/b$ at $-1$ and $b$ elsewhere. Edges from $-1$ to $1$ have weight one. Between distinct groups of cube roots the weight is $b$. From $-1$ to a nonreal root it is $1/2$. Within a group it is zero.

These prices are feasible and optimal. In (2) place group mass $1/b$ between the first two groups, $(3b-1/b)/2$ between the first and each nonreal group, and $2b-(3b-1/b)/2$ between the nonreal groups. Spread each group mass uniformly over its rectangular block, with a symmetric copy in reverse. Thus

```math
 L=\omega^*=(7b+1/b)/8=25\sqrt3/48,\qquad
 \omega^{me}=\omega=(1+3b)/4 .
```

Here $\omega$ denotes the unentangled optimum. The second equality of values follows by pairing the single negative with a positive and the six remaining entries in three pairs of distinct cube roots. At most two assignment entries have weight one and every other entry has weight at most $b$.

Let $`L_D`$ denote the maximum bias with pure prior Schmidt rank at most $D$ and any local padding. Write $R$ for the $D$ by $D$ matrix $`(Ru)_j=u_{\lceil j/3\rceil}`$ with indices starting at one. Define

```math
 B_D=(I-bR)^{-1},\qquad a_D=\frac{1}{8b\,\|B_D\|_{2\to 2}^2}.
```

Then

```math
 a_D\ \le\ L-L_D\ \le\ a_D+\frac{3b}{8D},
 \qquad L-L_{3^r}=a_{3^r}\quad(r\ge0).                       \qquad (3)
```

Every finite rank has positive loss. Moreover

```math
 a_D=\Theta\!\left(D^{-\log_3(9/4)}\right),\qquad
 L-L_D=(1+o(1))\,a_D.                                      \qquad (4)
```

### Every prior pays for three slots

Sort its Schmidt amplitudes $`u_1\ge\cdots\ge u_D\ge0`$, padding by zeros, with $`\sum u_j^2=1`$. As in [the full-index estimate](two-maximally-entangled-questions-on-a-reversible-clock.md#a-weighted-bound), average the two matrices of squared observable entries. Complete the result to a doubly stochastic matrix on the **joint** spectral and prior labels. The completed nonnegative assignment with weights $`c_{ij} u_k u_l`$ is at least the true score. At each assignment entry from $(i,k)$ to $(j,l)$ charge the loss

```math
 (t_i u_k^2+t_j u_l^2)/2-c_{ij}u_k u_l .
```

All losses are nonnegative, and the two price terms sum over the assignment to $8L$. At a row of type $-1$ landing in a column of type $1$, the loss is $`(u_k-bu_l)^2/(2b)`$. At a row of type $-1$ landing elsewhere charge at least $`(1-b)u_k^2/(2b)`$. The nonreal case follows by completing a square, giving at least $`3u_k^2/(8b)`$. Charge the transposed rule also for columns of type $-1$. At an intersection of two such types there is no score and the two charges fit together.

For the rows alone, after multiplying charges by $2b$, the total is at least

```math
 \sum_{k=1}^D (u_k-bu_{\lceil k/3\rceil})_+^2.                 \qquad (5)
```

To see this, weaken each target cost to $`(u_k-bu_l)_+^2`$ and integrate its derivative $`2(z-bu_l)_+`$ from $z=0$ to $`z=u_k`$. For a nontarget the rate is $2(1-b)z$. At $`z>0`$ let $`k_0`$ be the number of rows with $`u_k\ge z`$. The available target amplitudes are three copies of each $`u_l`$ in decreasing order, with capacity one apiece. Their first $`k_0`$ rates are all at most the nontarget rate, since the corresponding amplitudes are at least $z$. Taking these rates is cheapest for mass $`k_0`$, even allowing arbitrary fractional assignments. Integration gives (5). The column proof is identical.

The inverse $`B_D=\sum_{h\ge0}b^h R^h`$ has nonnegative entries since $R$ has maximum row sum one. Thus $`u\le B_D((I-bR)u)_+`$ coordinatewise. The norm of the positive part is at least $`1/\|B_D\|_{2\to2}`$. With the two directions and division by eight this proves the first inequality of (3).

### An actual strategy

Choose a nonnegative top right singular vector $v$ of $`B_D`$, of norm one, with $`u=B_D v/\|B_D\|_{2\to2}`$. These vectors can be taken in decreasing order. Indeed both $R$ and $`R^\mathsf{T}`$ preserve the cone of decreasing nonnegative vectors, by repetition and consecutive group sums respectively. Thus so do $`B_D`$ and its transpose. Power iteration for $`B_D^\mathsf{T}B_D`$ starting at the vector of ones has a nonzero projection on the top space since one top vector can be chosen nonnegative by taking absolute values. Its normalized limit works. We have $`(I-bR)u=v/\|B_D\|_{2\to2}`$, so (5) is exact.

Swap the negative entry in position $k$ with the next unused positive slot at $\lceil k/3\rceil$. Each swap is an involution with the phase choice from (2). Together these swaps pay precisely $`8a_D`$ in unnormalized loss. At each position there remain two copies of each nonreal type and between zero and three positive slots. Pair all remaining entries within their position and across different types whenever the number of positive slots is even. With one or three positive slots pair all but one nonreal entry. Either nonreal type can be the one left. The number of such leftovers is even since the total number of remaining positive slots is $2D$.

Pair consecutive leftovers in increasing order of position, choosing opposite nonreal types for the two ends of each pair. Each such pair costs $`b(u_i-u_j)^2`$ counting both directions. For decreasing amplitudes, $`(u_i-u_j)^2\le u_i^2-u_j^2`$ when $i\le j$. Hence the total extra cost is at most $`b u_\ell^2\le 3b/D`$, where the first leftover is at $\ell\ge D/3$. If there are no leftovers the cost is zero. These are genuine Hermitian observables on the full bases of both players.

For $`D=3^r`$ the singular vectors may be taken constant on each level of the rooted tree with parent $k\mapsto\lceil k/3\rceil$. The root is its own parent and has two other children if $`r>0`$. All other nonleaf vertices have three. The same power iteration preserves the level subspace. If $`r>0`$ the leftovers are precisely on the last level, with equal amplitudes. If $r=0$ there are two positive slots remaining at the root. This proves the exact part of (3).

### Size of the inverse

The maximum multiplicity in $`R^h`$ is $`\min(3^h,D)`$, and the columns have disjoint supports. Splitting the series for $`B_D`$ at $`h=\lceil\log_3 D\rceil`$ gives the upper bound $`O((b\sqrt3)^h)`$ on its norm by two geometric sums. For the lower bound use just $`b^hR^h`$ on the first coordinate vector, giving $`b^h\sqrt D`$. This proves (4) since $`3b^2=9/4`$ and $`\log_3(9/4)<1`$.

## Verification and limits

[The numerical replay](../experiments/two_triangles_and_a_transposition_in_a_quantum_xor_game.py) forms both actual question matrices and both Hermitian signs in the original bases at nine ranks. The predicted biases at ranks 1, 3, 9 and 27 are 0.899519053, 0.901077956, 0.901673191 and 0.901920203. Each direct experiment agrees to $`10^{-10}`$. The limit is 0.902109796 to nine places. All 350 independent weighted assignments pass the finite bound. The explicit pairing agrees with the extremal singular value through rank 729 at powers of three. At ranks in between the given pairing can be suboptimal, even worse than a lower rank. The replay also checks the harmonic construction at four finite ranks on 28 generated price certificates with complex entries. The numerical tests use NumPy and SciPy.

[Lean 4.19](../lean/ThreeCopiesOfAnAmplitude.lean) checks the exact and missed charges, rate comparison, neighboring loss and nonnegative inverse comparison at trust zero with the standard axioms. The optimization, pairing, integration and rank arguments are by hand. The game is explicit. A short question circuit need not give efficient access to the matched basis or its phases. No P versus NP conclusion follows.
