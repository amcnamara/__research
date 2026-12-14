# Entropy and total variation on tensor powers of the clause subspace

Let $`S\subseteq\mathbb C^N`$ have an explicit rank-at-most-two density matrix $`\rho`$ supported on it with uniform diagonal. The [clause construction](pure-states-in-clause-subspaces.md) supplies these data on every input. For any positive integer $t$ a polynomial-size randomized circuit can prepare a pure state in $`S^{\otimes t}`$ whose measurement entropy is at least $`t\log_2 N-2`$ with probability at least one half over the classical circuit seed. The seed specifies the same pure state on every preparation. Nevertheless, writing $d(S)$ for the minimum single-copy pure measurement distance from uniform in total variation, every pure state in the tensor power has joint measurement distance at least $d(S)/(2-d(S))$. In particular a promise of vanishing entropy deficit *per copy* holds even on gap-NO inputs.

## The collision probability of a reproducible pure state

Use the spectral decomposition of the given matrix and set $`A_{xl}=\sqrt{\lambda_l}v_l(x)`$. The two columns are orthogonal and each row has squared norm $1/N$. Rank one already gives an exactly uniform pure state. At rank two prepare $t$ independent coherent bits with amplitudes $`\sqrt{\lambda_0},\sqrt{\lambda_1}`$. For a bit string $J$, apply the diagonal phase
```math
 \xi_J=i^{\sum_j a_jJ_j}(-1)^{\sum_{j\lt k}b_{jk}J_jJ_k},
```
using independent uniform coefficients $`a_j\in\mathbb Z/4`$ and $`b_{jk}\in\mathbb F_2`$. Map each label $l$ isometrically to $`v_l`$. The resulting pure state has amplitude $`\sum_J\xi_J\prod_j A_{x_jJ_j}`$ at $x$. Its ideal circuit uses at most $t(t+1)/2$ phase gates and $t$ local isometries given by the spectral vectors. In the clause family the latter can be implemented to the desired accuracy in polynomial time. The phase average used below is the diagonal second-moment identity. Related exact diagonal unitary designs use random single-qubit phases and controlled-Z gates. [Nakata, Hirche, Morgan and Winter, TQC 2015, Corollary 6](https://doi.org/10.4230/LIPIcs.TQC.2015.191)

The mean of $`\xi_J\xi_L\overline{\xi_K\xi_M}`$ vanishes unless $`\{J,L\}=\{K,M\}`$ as multisets. The linear phases force the ordinary integer bit sums $`J_j+L_j=K_j+M_j`$ at each position. On positions where $`J_j\ne L_j`$, the pair $`(K_j,M_j)`$ chooses one of two orders. Two different choices of order at two such positions change the parity of the corresponding quadratic coefficient. Thus all choices agree. In the two surviving matchings the phase product is one, and the case $J=L=K=M$ is counted twice.

For squared amplitudes $P(x)$ the resulting exact average is
```math
 \mathbb E\,N^t\sum_x P(x)^2
 =2-\left(N\sum_{x,l}|A_{xl}|^4\right)^t.
```
Indeed the first two pairings each contribute $`(\sum_J\prod_j |A_{x_jJ_j}|^2)^2=N^{-2t}`$ at each site. The duplicate contributes $`\sum_J\prod_j|A_{x_jJ_j}|^4`$, which factorizes when summed over sites. Markov's inequality gives $`N^t\sum_xP(x)^2\le4`$ with probability at least one half. Collision entropy then gives the claimed bound on Shannon entropy. This is a guarantee over the preparation seed and requires no efficient entropy estimator.

For $`t=O(\log N)`$ a deterministic choice attains the mean or better in polynomially many arithmetic operations. Expose the coefficients one at a time and choose the value with smallest conditional collision expectation. Each expectation is a sum over $16^t$ ordered quadruples of bit strings. Its sum over physical coordinates factorizes into $t$ single-copy four-entry moments. Every unresolved phase coefficient contributes its elementary character average. This avoids enumeration of the $N^t$ physical outcomes. With approximate spectral vectors one may allow inverse-polynomial slack in the normalized collision cost, using sufficient polynomial precision across these sums.

## Conditioning exposes a pure single-copy slice

Let $P$ be the joint outcome law of an arbitrary pure state in $`S^{\otimes t}`$ and let $y$ collect the last $t-1$ outcomes. Every positive-probability conditional first-register law comes from a pure vector in $S$, since applying the basis bra on the remaining registers leaves a vector in that space. For the uniform laws $`U,U_Y`$, the triangle inequality and contraction under marginalization give
```math
 d(S)\le\sum_y P_Y(y)\,\mathop{\mathrm{TV}}\nolimits(P_{X|y},U)
 =\mathop{\mathrm{TV}}\nolimits(P,U\otimes P_Y)
 \le 2\mathop{\mathrm{TV}}\nolimits(P,U\otimes U_Y).
```
A sharper lower bound is $d/(2-d)$ with $d=d(S)$. For one conditional row, let $`r=P_Y(y)/U_Y(y)`$ and express its joint overlap with uniform per unit $`U_Y(y)`$ as $`\sum_x\min(rP_{X|y}(x),U(x))`$. When $`r\le1`$ this is at most $`\min(r,1-d)`$. When $`r\ge1`$ it is at most $`\min(1,r(1-d))`$. Both bounds lie below the line $(1-d)(1+r)/(2-d)$, as seen by checking the two breakpoints $1-d$ and $1/(1-d)$. The zero-mass row has zero overlap. Averaging and using $`\mathbb E_{U_Y}r=1`$ bounds the total overlap by $2(1-d)/(2-d)$. Subtracting from one proves the claim. Finite $N$ ensures $`d<1`$.

The same proof applies with $S$ replaced by the support of the supplied matrix. On an erroneous canonical frame even a satisfiable formula can have a constant gap on that smaller support. Conditioning on specified outcomes of a coherent computation confined to its tensor powers preserves this support constraint. This also holds for an arbitrary rank-one measurement on the other registers. An unrefined outcome can leave a mixture. Repeating the preparation to obtain identical copies of a particular conditional state incurs the probability of the conditioning event.

In fact the optimum inside a specified rank-two support can be found from at most $`2\binom{N}{2}`$ directions. For the isometry with columns $`v_0,v_1`$, each coordinate probability is affine in a qubit Bloch vector $r$. Let $`r_0`$ represent the supplied mixed state, so $`|r_0|<1`$ and $`p_i(r)-1/N=b_i\cdot(r-r_0)`$. The $`b_i`$ are read directly from the two-column isometry. If they fail to span $`\mathbb R^3`$, any common null direction from $`r_0`$ meets the unit sphere at an exactly flat state. Otherwise $`K=\{u:\sum_i|b_i\cdot u|\le1\}`$ is a compact polytope. The first dilation $`r_0+sK`$ to hit the unit sphere has a vertex on the sphere since a convex norm attains its maximum at a vertex. In each cone of the planes $`b_i\cdot u=0`$ the defining functional is linear, so the vertices of $K$ are among the normalized intersections of pairs of independent planes. Enumerate both signs of each nonzero $`b_i\times b_j`$, rescale to the boundary of $K$, and solve $`|r_0+s u|=1`$ for its positive root. Half the smallest root is the optimum total variation, and its point on the sphere supplies the pure state. This takes $O(N^3)$ arithmetic operations. For the six rows of the qubit measurement along three signed coordinate axes, $`p_{j,\pm}=(1\pm r_j)/6`$. The optimizer returns $1/6$ at any axis. The method evaluates how much single-copy error remains in the supplied support before any tensor search.

The entropy statement applies on both input classes. A uniform procedure that achieves small *absolute* single-copy variation on every YES remains the missing step for the conditional complexity result. The [exact controls](../experiments/tensor_clause_states.py) enumerate the surviving phase pairings and the collision average and check the conditioning inequality on rational probability tables.
