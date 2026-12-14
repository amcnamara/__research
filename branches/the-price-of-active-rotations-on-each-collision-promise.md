# The price of active rotations on each collision promise

An independent test of [coherent collision testing](coherent-collision-testing-at-the-original-herald-rate.md) gives a stronger lower bound for its specified small rotations. The geometric mean of the two class-average costs must be large. The test can skip a query coherently, choose either direction and change its angle between control branches. The error guarantee also needs to hold only on average within each class.

## The public instance

Grant the [rank test for closeness](detecting-cubic-information-cost-from-visible-collisions.md#public-data-and-the-test-statistic). For odd $`d\ge 3`$ put $`q=2^d`$ and $`N=q^2`$. A label $`y_j`$ contains a point $`j=(a,h)`$ and its cubic value $`ah(a+h)`$ over the field of size $q$. The point can be in a common public change of coordinates. Two labels are close when any corresponding values among $`a,h,a+h`$ coincide. The verifier is fixed for all the oracles below.

Let $k$ be a power of two at least eight and $`q\ge 3\cdot 2^{24}k`$. Split functions from $`[N]`$ to itself into two promise classes. Write $X$ for permutations and $Y$ for functions taking each attained value exactly $`N/k`$ times. A uniformly random index $i$ generates label $`y_{f(i)}`$. In $X$ the close probability of two independent draws is $`(3q-2)/q^2\le 2^{-24}/k`$, counting the common point once. In $Y$ exact repeats alone give probability $`1/k`$. This is an actual pair of promises on the same verifier. For other integer thresholds $k$ take the largest power of two below $k$, keeping the original field and contrast.

## Oracle and charge

In the original example let $R$ be the fixed failure basis state and put

```math
G_f=N^{-1/2}\sum_i |1,i,y_{f(i)}\rangle,\qquad
K_f=|G_f\rangle\langle R|-|R\rangle\langle G_f|,\qquad
U_f(\theta)=\exp(\theta K_f).
```

This specifies the unitary on all columns, including the inverse at the negative angle. Starting at $R$ gives success probability $`p_0=\sin^2\theta`$. The private index keeps different preimages orthogonal even for aliases.

Allow a finite algorithm with arbitrary intervening operations independent of the hidden function. Purify measurements and retain any branch registers. In each query, control $c$ can select any real angle $`\theta_c`$ and even its own replacement of $`G_f`$ of the form

```math
\sum_i u_i |i\rangle |v_{i,f(i)}\rangle,\qquad
\sum_i |u_i|^2=1,\qquad \|v_{i,j}\|=1 .
```

These are in the success subspace orthogonal to a fixed failure state for this control. The coefficients and vectors are chosen independently of the hidden table, with dependence on an entry only through the displayed indices. This allows arbitrary phases at those indices and arbitrary extra local work. The larger set of operations is a resource for distinguishing the original two classes. Its individual rotations need not generate the original uniform-index label law.

Index all query steps and their controls by $t$. For input $f$ let $`r_{f,t}`$ be the squared norm immediately before the query in that control. Define

```math
A_f=\sum_t |\theta_t| r_{f,t},\qquad
\overline A_X=\mathbb E_{f\in X}A_f,\qquad
\overline A_Y=\mathbb E_{f\in Y}A_f .
```

Both averages are uniform. A zero angle is free. If average wrong-answer probability on each class is at most one third, then

```math
\sqrt{\overline A_X\overline A_Y}=\Omega(k^{1/3}).
```

In particular, using only the original attempt and its inverse with $`|\theta|=\arcsin\sqrt{p_0}\le (\pi/2)\sqrt{p_0}`$ requires geometric mean active query count $`\Omega(k^{1/3}/\sqrt{p_0})`$. A fixed bound on total calls must be at least this large. This statement charges failed attempts on their incoming branch weights.

## From ordinary queries to small rotations

[Kutin, Theory of Computing (2005), Theorem 1.1](https://theoryofcomputing.org/articles/v001a002/v001a002.pdf#page=2) gives the ordinary function-query lower bound here since the multiplicity divides the domain size and the range has the same size. The [proof on p. 33](https://theoryofcomputing.org/articles/v001a002/v001a002.pdf#page=5) uses the symmetrized bounds on **all** valid triples, plus the threshold bounds on each of the two promises. The parent's truncated vector is formed on one space for all functions. Its discarded norm is below $`1/1024`$ since the first omitted order is at least eleven and $`e\sqrt 2/8\lt 0.481`$. Its rescaled squared projection is therefore bounded on all functions, with separation after constant amplification. The polynomial criterion applies.

For an independent route use [Lee, Mittal, Reichardt, Špalek and Szegedy, version two, Theorem 1.1 and Definition 3.3](https://arxiv.org/pdf/1011.3020v2#page=5). Their **upper** bound on ordinary query complexity in terms of the adversary converts Kutin's lower bound into a rectangular matrix $`\Gamma`$, rows in $X$ and columns in $Y$. Take the off-diagonal block of the symmetric matrix for the Boolean decision. In operator norm,

```math
\lambda=\|\Gamma\|=\Omega(k^{1/3}),\qquad
\|\Gamma_i\|\le 1,\qquad
(\Gamma_i)_{fg}=\Gamma_{fg}\,\mathbf 1[f(i)\ne g(i)] .
```

The [arbitrary unitary adversary, Belovs, Theorem 37 and (25)](https://arxiv.org/pdf/1504.06943#page=22) suggests checking the actual operator differences. [Belovs and Yolcu, Definitions 4.1 and 4.2](https://arxiv.org/pdf/2301.02003#page=12) charge the squared norm at each active query. We use that convention with absolute angle weights and prove the two-class estimate directly.

For a fixed branch write $`V_X`$ for the isometry adjoining the successful vector to each input basis label on the left, and $`V_Y`$ for its counterpart on the right. Consider

```math
V_X\Gamma-(\Gamma\otimes I)V_Y .
```

In coordinate $i$ every entry with $`f(i)=g(i)`$ cancels. Thus we can replace $`\Gamma`$ in that coordinate by $`\Gamma_i`$. The resulting two maps have norms at most $`|u_i|`$ each since adjoining the corresponding local vector is isometric. Summing squares over orthogonal index coordinates bounds the whole norm by two. Swapping the classes and using the adjoint matrix gives the reverse estimate.

Write $`K_X,K_Y`$ for the block diagonal generators and $`H=\Gamma\otimes I`$ with identity on the algorithm registers. Relative to the fixed failure line and its orthogonal complement, $`K_XH-HK_Y`$ has only two off-diagonal blocks. The preceding estimates bound each by two, so the norm of the combined map is at most two. Arbitrary additional registers tensor with identity. Integrate the derivative of $`e^{(\theta-s)K_X}H e^{sK_Y}`$ from zero to the angle. Both exponentials are unitary. Hence

```math
\|e^{\theta K_X}H-H e^{\theta K_Y}\|\le 2|\theta| .
```

## Relabel the witness, then average the two errors

Choose unit singular vectors $`\alpha,\beta`$ with $`\alpha^*\Gamma\beta=\lambda`$. Let $s$ range uniformly over pairs of domain and range permutations acting on functions by pre- and post-composition. The action is transitive on each class. On $Y$ one may first match the attained values and then biject their equal-sized fibers. The filtered norm bounds are unchanged by simultaneous relabeling since coordinates are permuted and equality of values is preserved.

For each $s$, use in the two algorithm states the inputs $`sf`$ and $`sg`$ at indices $f$ and $g$ respectively, weighted by $`\alpha_f`$ and $`\beta_g`$. Progress is the real part of the inner product of the left state with $H$ applied to the right state. Its initial value is $`\lambda`$. Common operations preserve it. For control $t$ the loss is bounded above by $`2a_{s,t} b_{s,t}`$ where

```math
a_{s,t}^2=|\theta_t|\sum_f |\alpha_f|^2 r_{sf,t},
\qquad
b_{s,t}^2=|\theta_t|\sum_g |\beta_g|^2 r_{sg,t}.
```

Indeed the rotation estimate bounds the change of the corresponding block of the inner product, and the control blocks are orthogonal. These costs can depend on the entire preceding state. The averages over $s$ of the sums of the squared quantities are precisely the two uniform mean costs.

Let $`e_X,e_Y`$ be the two uniform mean errors, counting every non-answer as an error or replacing it with a fixed answer. For a binary answer project onto each outcome at the end. The final progress averaged over $s$ is at most

```math
\lambda\left(\sqrt{(1-e_X)e_Y}+\sqrt{e_X(1-e_Y)}\right)
\le \frac{2\sqrt 2}{3}\lambda .
```

For each output use the norm of $H$ times the product of the two projected norms, then Cauchy–Schwarz over relabelings. The squared norms average to the class probabilities. The expression increases in each error up to one third when the other error is also at most one third. One can see this by writing the sum in parentheses as the sine of the sum of the two arcsines of the error square roots. No per-relabeling success hypothesis is needed.

Finally sum the losses over all controls and relabelings. Cauchy–Schwarz gives

```math
(1-2\sqrt 2/3)\lambda\le 2\sqrt{\overline A_X\overline A_Y}.
```

[Lean, RareHerald.meanGap](../lean/TwoPromisesAtARareHerald.lean) checks the last aggregation including the orbit averages, conditional on the gap, branchwise loss and relabeling identities. The operator and error bounds above are mathematical arguments. The same result holds for a measured stopping rule halting almost surely on the two finite classes. At a finite cutoff answer arbitrarily on unfinished branches. The average errors tend to the original errors, while the two truncated costs are bounded by the full ones.

## Checks and limits

The [independent replay](../experiments/active_angular_cost_across_both_collision_promises.py) uses every function on four letters, including the 196 functions outside the permutation and two-to-one promises. On all 17 columns with phase varying by index and value the maximum inverse residual was below $`3\cdot10^{-16}`$. Third mixed differences vanished for both directions. A signed asymmetric trial matrix on the 24 by 36 promises gave generator difference norm 1.20685 and maximum angle-normalized rotation difference 1.20636. In five steps with two active controls and one skip, all 576 relabelings met the individual bounds. The two mean angular costs were 1.24526 and 1.24391. This is a check of the proof, without optimizing that finite matrix.

At $`q=2`$ every pair is close, outside the theorem. At $`q=8`$ the direct polar computation agrees with the three projection counts minus twice exact equality on all $`64^3`$ changes of three entries of the identity function. The uniform close mass $`22/64`$ even exceeds the mass $`1/8`$ on an eight-point transversal. The field-size condition matters. At the promised $`q=2^{29}`$ and $`k=8`$, the uniform mass is about $`5.59\cdot10^{-9}`$, below the required threshold, while the corresponding eight-point transversal rule gives $`1/8`$. The large check uses exact counts and the four-dimensional span separating the blank, common and two exclusive parts of the successful vectors.

The bound concerns a worst-case oracle construction. A global phase choice on just one component of a private work qubit can destroy it. Append the plus or minus state to the successful vector according to the hidden promise class. This preserves every visible label probability and the herald rate, yet one success and an $X$-basis measurement distinguish the classes. Such a phase depends on the whole function. Likewise an unrestricted extension on unused columns can write the answer directly. The bound makes no claim about a supplied circuit description.

The comparison used collision testing, state conversion, active quantum query cost and arbitrary unitary adversaries. [Peng and Wu, November 2026 preprint, Theorem 1.3](https://arxiv.org/pdf/2611.01767v1#page=6) concerns a single parallel layer of ordinary queries. [Peng, Hou and Dong, November 2026 preprint](https://arxiv.org/abs/2611.17804) concern finding collisions at bounded multiplicity. Neither is the adaptive rare rotation test. No priority claim is needed. This is an oracle cost bound, with no consequence here for unrestricted witness generation or for $P$ versus $`\mathrm{BQP}`$.
