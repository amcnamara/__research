# The worst shared rank cost for two maximally entangled questions

December 15, 2026. Family 885. Working proof for `the-worst-shared-dimension-for-two-maximally-entangled-questions`.

## A dimension independent price

Use two equiprobable maximally entangled questions with opposite required parities. Write their normalized coefficient matrices as $I,U$ after a local change of basis, with $U$ a unitary in dimension $N$, a power of two. No communication. Score is bias. The prior shared pure state may have Schmidt rank at most $D$. Private work is free. Write $`\beta_D`$ for the best such score and $`A=\omega^*`$ for the supremum over unrestricted finite priors. Mixing strategies cannot improve a supremum of this kind. All logarithms below are natural unless marked.

With $H=\ln D$, allowing nonorthogonal questions, we get

```math
 \lim_{D\to\infty} H^2\sup_{N,U}(A-\beta_D)
 = C_*=\max_{x\ge0}\frac{2\pi^2 x^2}{\cosh x}
 =21.01128546\ldots . \qquad (1)
```

The positive maximizer solves $x\tanh x=2$. **One prior depending only on the budget suffices** for the upper bound, even with short local circuits. The gate generator uses adaptive estimates of normalized traces before play. No such estimates are needed to specify the prior. Even among orthogonal questions, rank loss of order $`1/H^2`$ occurs for one fixed pair on five qubits per side. The worst orthogonal constant remains undetermined here. These estimates give order $1/\sqrt{\epsilon}$ prior qubits per side for uniform bias accuracy $\epsilon$ in either family.

We use [the matched-coordinate price](the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md#what-the-spectrum-tells-us), [the common-profile conversion](a-finite-entanglement-bound-for-rounding-two-quantum-xor-lists.md#weighted-conversion-with-a-single-profile) and [the sharp return calculation](the-sharp-error-of-returning-a-shared-entangled-pair.md#lower-bound-for-every-returned-pair). [Regev and Vidick, Claim 5.6](https://arxiv.org/pdf/1207.4939#page=27) treat growth with the question size in their family $`T_n`$. The [sine amplitudes attributed to Shor](https://cs.uwaterloo.ca/~watrous/Papers/CoherentStateExchange.pdf#page=6) and [ordering Schmidt coefficients](https://arxiv.org/pdf/1311.6842v2#page=2) are prior tools. Here all allocations use the same discretized amplitudes. In the converse an optimal assignment may spend part of its mass on cheaper pairs within each group. We include those contributions.

## Reducing the question size before spending rank

For a list of $m$ phases $`z_i`$ define $`G_{ij}=(1-\bar z_i z_j)/2`$ and $`c_{ij}=|G_{ij}|`$. By [the allocation formula](playing-two-maximally-entangled-questions-from-short-gates.md#small-strategy-using-only-the-rounded-list),

```math
 A=\min_{t_i\ge0,\ t_it_j\ge c_{ij}^2}\frac1m\sum_i t_i
   =\max_{P\ \mathrm{row\ stochastic}}\frac1m\sum_{i,j} c_{ij}\sqrt{P_{ij}P_{ji}} . \qquad (2)
```

We first arrange that $m$ is polynomial in $H$. This step is needed for a bound uniform over $N$. Set $`d=2^{-\lceil8\log_2(1+\lceil\log_2 D\rceil)\rceil}`$ and let $B$ be the least power of two at least $8/d$. Work at sufficiently large $D$. Use the [local filters for matching two partitions](playing-two-short-quantum-questions-with-no-prior.md#from-the-unknown-phases-to-coordinate-intervals) at this $d$. Here are the details needed for using a prior.

Let $`P_i`$ now denote the true phase projections in the $B$ shifted bins, $`z_i`$ their centers, and $`Q_i`$ the coordinate intervals. The total variation of their normalized ranks is at most $d$. The ideal contraction $C$ satisfies $`CP_i=Q_iC`$ and $`\tau(I-CC^*)\le 3d`$, for normalized trace $\tau$. The implemented success block $\widehat C$ is within $d$ in normalized Hilbert–Schmidt norm. Use it and its complex conjugate locally, returning independent fair signs on failure. For exact bin phases the ideal joint success matrices are $`CC^*`$ and $`U_1CC^*`$ with $`U_1=\sum_i z_iQ_i`$. Each is within $\sqrt{3d}$ of the corresponding target $`I,U_1`$ since $`0\le I-CC^*\le I`$. Rounding phases and replacing the filters cost another $O(d)$ in vector norm by expanding one factor at a time. Tensoring with any unit prior preserves the estimate. Thus every target strategy transfers at bias cost $O(\sqrt d)$, counting failures. For the unrestricted optimum itself, align equal bin labels by a common basis change and use that a fraction at most $d$ of the names disagree. This compares the two optima in both directions at the same accuracy.

Let $`m_0`$ be the least power of two at least $B/d$ and $`m=\min(m_0,N)`$. Round the interval boundaries to multiples of $N/m$. If $m=N$ nothing changes. Otherwise at most a fraction $B/m\le d$ of names changes, again costing $O(\sqrt d)$. The result is a list on $m$ labels tensored with a common Bell factor. Discard the factor for play. For unrestricted priors it has no effect on the optimum since it can also be supplied from the prior.

Let $K$ be the least power of two at least $`4m_0/d^2`$. Use [the smooth optimization and rounding in (3)](playing-two-maximally-entangled-questions-from-short-gates.md#small-strategy-using-only-the-rounded-list) with tolerance $d$ to get $`P_{ij}=k_{ij}/K`$ losing $O(d)$ in (2). All counts are nonnegative integers and each row sums to $K$. In particular $\ln K=O(\ln H)$, independently of the input. Both this computation and the preceding filter generation cost polynomial time in the circuit length and $1+H$ with the stated offline trace estimates.

## One prior for all the rows

Use a size $K$ Bell pair and the following state of rank at most $`L=2^{\lfloor\log_2(D/K)\rfloor}`$. Put $h=\ln L=H-O(\ln H)$. For $1\le a\le L$ take Schmidt amplitudes

```math
 u_a=\left(\int_{a-1}^a v(y)^2\,dy\right)^{1/2},\qquad
 v(y)=y^{-1/2}g(\ln y),\qquad
 g(t)=\sqrt{2/h}\sin(\pi t/h)\,{\bf1}_{[0,h]}(t).
```

Use zero off the positive half-line. The squared norm is one by the change of variable $t=\ln y$. The cumulative probability up to $1\le y\le L$ is $r-\sin(2\pi r)/(2\pi)$ for $r=\ln(y)/h$. This permits preparation by a binary tree of controlled rotations followed by coherently copying the sampled label to the second register before distribution. Compute the two child masses from the interval endpoints to absolute error $`\eta\le L^{-3}(2+H)^{-40}`$, clip at zero, and normalize, using a fair split if both vanish. The total variation of the next bit times the true parent mass is at most $2\eta$ by the triangle inequality. Telescoping over levels bounds the total variation by $4L\eta$. The Euclidean error in square root amplitudes is at most $\sqrt{8L\eta}$. Each level computes interval bounds reversibly from the prefix, with polynomial bit precision for logarithms, sines and rotations, uncomputing its work. For example reduce logarithms to $[1,2]$ by powers of two and use the series for the inverse hyperbolic tangent with argument at most $1/3$. Allocate another $`O(H^{-10})`$ in vector error across the levels. This needs polynomially many gates in $1+H$, without loading a table of length $L$.

At label $i$ divide the $K$ labels into consecutive blocks with sizes $`k_{ij}`$. Convert the label within a nonempty block to an occurrence $`1\le r\le k=k_{ij}`$. Reindex the pair $(a,r)$ by $\ell=(a-1)k+r$. The map retaining $i,j,\ell$ has a reversible inverse by division. Extend the local encoding with workspace and clear the old registers. Each player's state now uses occurrences with amplitudes proportional to

```math
 e_k(\ell)=\frac{u_{\lceil\ell/k\rceil}}{\sqrt{k}}
 \quad (1\le\ell\le kL)
```

and zero outside that range. Both sides measure the Hermitian swap of $i,j$ keeping $\ell$. On Alice's side give the matrix entry from $(j,i)$ to $(i,j)$ phase $`\overline{G_{ij}}/|G_{ij}|`$ when defined, and one otherwise. This swap acts on the full rectangular register, including unused slots. In the score, the term $`c_{ij}\sqrt{P_{ij}P_{ji}}/m`$ in (2) acquires exactly the factor $`\langle e_{k_{ij}},e_{k_{ji}}\rangle`$ by summing over matching $\ell$. Omit terms with either count zero. Arithmetic on $\ell$ needs only $O(H)$ bits. Counts and phases are available from the small list. All implementation tolerances can be taken inverse polynomial to make the additional loss $`o(H^{-2})`$.

Extend $u$ as a step function on the unit cells. Its distance from $v$ in $`L^2`$ is $`O(h^{-3/2})`$. Indeed the error from the cell mean is bounded in squared norm by the integral of $`|v'|^2`$ on that cell. Replacing the mean by the root mean square at most doubles the squared error because $v$ is nonnegative. On the support, $`|v'(y)|\le C(1+\ln y)y^{-3/2}h^{-3/2}`$ for an absolute constant $C$, and the boundary values vanish.

Norm preserving dilation by $k$ takes the step function to the one for $`e_k`$. On $v$ this becomes translation of $g$ by $\ln k$ in logarithmic coordinates. Since $`\|g'\|_2=\pi/h`$,

```math
 \begin{aligned}
 \|e_k-e_l\|_2 &\le \pi|\ln(k/l)|/h+O(h^{-3/2}),\\[0pt]
 1-\langle e_k,e_l\rangle &\le\frac{\pi^2}{2H^2}\ln^2(k/l)+o(H^{-2}).
 \end{aligned}
```

The remainder is uniform for $1\le k,l\le K$ since $\ln K=O(\ln H)$. For each contributing pair put $`x=|\ln(P_{ij}/P_{ji})|/2`$. Its contribution to the leading coefficient of the loss is

```math
 \frac{P_{ij}+P_{ji}}{2m}\ c_{ij}\frac{2\pi^2 x^2}{\cosh x}.
```

Use $`c_{ij}\le1`$ and sum the arithmetic means, which have total at most one. This proves the upper bound in (1) including discretization, reduction and failed filters.

For orthogonal questions one can improve this upper coefficient to $`2\pi^2(\ln2)^2/\cosh(\ln2)`$. Indeed the reduced list has average phase of modulus $O(d)$ by counting the changed names. Every optimal price satisfies $`t_i A\ge m^{-1}\sum_j c_{ij}^2\ge 1/2-O(d)`$, so $`t_i\ge1/2-O(d)`$. The gap in (2) is the average over ordered pairs, with divisor $m$, of

```math
 \tfrac12(\sqrt{t_iP_{ij}}-\sqrt{t_jP_{ji}})^2
      +(\sqrt{t_it_j}-c_{ij})\sqrt{P_{ij}P_{ji}} .
```

Discard pairs with $`c_{ij}/\sqrt{t_it_j}\lt 1-1/H`$ or with $`|\ln(t_iP_{ij}/(t_jP_{ji}))|\gt 1/H`$. Their combined score weight is $`O(H^2d)`$ by this nonnegative gap decomposition and $`\cosh u-1\ge u^2/2`$. Even times $`\ln^2 K`$ this vanishes. Else $`t_i t_j\le1+o(1)`$, so both price ratios are at most $4+o(1)$ and $x\le\ln 2+o(1)$. The coefficient function increases on this interval.

## Two groups and a strict price difference

Fix two groups of sizes $1\le a\le b$, with $N=a+b$. Assume every cross half-chord is $f\gt0$, and every internal half-chord is at most $\rho$ times its group's price, for some $0\le\rho\lt1$, with prices

```math
 t_A=f\sqrt{b/a},\qquad t_B=f\sqrt{a/b}.
```

By (2) these prices and the allocations uniform across the opposite group give $A=2f\sqrt{ab}/N$. Then

```math
 \lim_{D\to\infty} H^2(A-\beta_D)
   = A\frac{\pi^2}{2}\ln^2(b/a). \qquad (3)
```

For achievability use the sine state alone, with $L=D$. List the $a$ copies of each prior amplitude consecutively in the first group and the $b$ copies in the second, in the same order of prior labels. Swap across the groups by list index, cancelling phases and using fair signs on the unused labels. This gives $`A\langle e_a,e_b\rangle`$. It also gives exact equality when $a=b$ by a simple swap.

For the converse, write the prior probabilities as $`\lambda_r`$, padding with zeros. Put $`P_k=\lambda_r/a`$ on each joint label $k=(i,r)$ in the first group and $`Q_l=\lambda_s/b`$ on each joint label $l=(j,s)$ in the second. Each distribution has mass one. Compress the two local observables to the question and prior supports in their respective Schmidt bases. They are Hermitian contractions even with private workspace. Entrywise absolute products are bounded by the average of the two squared moduli, a symmetric substochastic array $W$ on the **joint labels**. See also the [nonuniform rank check](when-the-three-copy-bound-is-attained-on-eight-names.md). Write $M$ for its rectangular block from the first group to the second. Define

```math
 \begin{aligned}
 S&=\sum_{kl} M_{kl}(\sqrt{P_k}-\sqrt{Q_l})^2,\\[0pt]
 Z&=\sum_k P_k(1-\sum_l M_{kl})+\sum_l Q_l(1-\sum_k M_{kl}).
 \end{aligned}
```

The two cross blocks contribute at most $`A\sum_{kl}M_{kl}\sqrt{P_kQ_l}=A(1-(S+Z)/2)`$. An ordered internal pair of the first group contributes at most $`\rho(A/2)W_{kk'}(P_k+P_{k'})/2`$, and likewise for the second. The internal blocks together therefore contribute at most $\rho A Z/2$. For any achieved bias $\beta$,

```math
 A-\beta\ \ge\ (A/2)\,[S+(1-\rho)Z]. \qquad (4)
```

Consider a sequence approaching the lower limit with optimization error $`o(H^{-2})`$. The construction bounds $S,Z$ by $`O(H^{-2})`$. Pass to a subsequence with $`H^2 S\to c^2`$ and with the laws of $`-\ln\lambda_r/H`$ sampled at weights $`\lambda_r`$ converging weakly to $\mu$. A subsequence exists and $\mu$ is supported on $[0,1]$ since the tail above $1+t$ is at most $`D^{-t}`$ for $t\gt0$.

For a smooth compactly supported real test $\phi$ put $`G(v)=v^2\phi(-2\ln v/H)`$ for $v\gt0$ and $G(0)=0$. Its second derivative is uniformly bounded for $H\ge1$. Also $G'(v)=2v(\phi-\phi'/H)$ at the same argument. By the two fixed replication counts,

```math
 H\left[\sum_l G(\sqrt{Q_l})-\sum_k G(\sqrt{P_k})\right]
   \ \longrightarrow\ \ln(b/a)\int\phi'\,d\mu .
```

Inserting the weights $M$ to compare matched entries only costs $O(H Z)=o(1)$. Expand at $`\sqrt{P_k}`$, with total remainder $O(H S)=o(1)$. By Cauchy–Schwarz the absolute limit is at most $`2c(\int\phi^2\,d\mu)^{1/2}`$, using the row bound on $M$ and the vanishing shift $\ln(a)/H$. For $0\lt w\lt\pi$ take $\phi(t)=w\tan(w(t-1/2))$ near $[0,1]$ with a smooth cutoff before its poles. Write $`y^2=\int\phi^2\,d\mu`$ with $y\ge0$. Then

```math
 \ln(b/a)(w^2+y^2)\le2cy .
```

For $b\gt a$ this implies $c\ge w\ln(b/a)$. Take $w$ up to $\pi$ and apply (4), proving (3).

## Extremes and finite checks

Two opposite signs of multiplicities $a,b$ have $f=1$ and $\rho=0$. With $x=\ln(b/a)/2$ their coefficient in (3) is exactly $`2\pi^2x^2/\cosh x`$. Approximate the desired group fraction by dyadics, first using (3) for each fixed game and only then taking a supremum over games. This proves the lower bound in (1). The maximizing ratio $b/a$ is about $62.21999$.

For an orthogonal example use 14 phases at one and nine each at $(-7\pm i\sqrt{32})/9$. Their sum vanishes. Take $a=14,b=18$. Here $f=\sqrt{8/9}$, the prices are $\sqrt{8/7},\sqrt{56}/9$, and the largest internal half-chord is $\sqrt{32}/9$. Thus $\rho=\sqrt{32/56}$ works. We get $A=\sqrt{7/8}$ and coefficient $0.29154703\ldots$ in (3).

For opposite signs there is also a finite check. Let $`E_{ij}`$ count the indices $1\le\ell\le aD$ with $\lceil\ell/a\rceil=i,\lceil\ell/b\rceil=j$, divided by $\sqrt{ab}$. Then $`\beta_D=A\lambda_{\max}((E+E^\top)/2)`$. Sort amplitudes in decreasing order for the upper bound by rearrangement on the cross block, padding the shorter list with zeros. For the lower bound take a nonnegative maximizing vector and perform the swap in that index order, whether sorted or not. When $a=1$ and $`D=b^k`$ for $b\gt1$, the parent map is $i\mapsto\lceil i/b\rceil$. Average the nonnegative eigenvector over rooted tree symmetries. Level sizes are $1,b-1,(b-1)b,\ldots$. In the orthonormal level basis the symmetric matrix has first diagonal entry $1/\sqrt b$, other diagonal entries zero, first off-diagonal $\sqrt{(b-1)/b}/2$ and remaining off-diagonals $1/2$.

[Python and SciPy](../experiments/log_rank_loss_on_two_quantum_questions.py) check 135 finite sign comparisons, 40 overlap calculations, 36 frequency inequalities and 36 coherent reindexings. At $`D=63^{10000}`$ the tridiagonal calculation gives scaled loss $21.00145663$ against limit $21.01106943$. In 90 comparisons on the orthogonal example, all 30 maximizing assignments for the tested priors in the assignment relaxation used internal edges. A draft direct swap check ordered labels by question first. Changing to prior first restored agreement with the stated pairing. [Lean 4.19](../lean/SineEdgePrice.lean) checks the internal refund inequality, tangent step, row total, overlap loss and orthogonal arithmetic at trust zero with standard axioms. The convergence, compilation and capacity arguments above are mathematical proofs. This is a bound on a resource for two questions. It gives no complexity class conclusion.
