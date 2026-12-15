# How many independent copies change a moving wire?

[Keeping the wire bounded](a-fixed-quantum-wire-over-many-separable-memories.md) gives uniform continuity for repeated separable inputs without a perfect common bit, even with different entangled priors.

Fix a finite bipartite density $`\rho`$ with no nonconstant bit available with perfect agreement by local measurements alone. Write $`a,b`$ for its two faithful marginals after support restriction, and $`\tau=a\otimes b`$. Give the two sites $n$ independent copies. Use the [two descriptions of a moving register](the-sharp-cost-of-moving-a-register-between-correlated-memories.md) with local operations joint across all copies, and arbitrary finite entangled priors independent of the physical inputs. The two descriptions $`W,Y`$ may use different priors. Let
```math
 e^2=\mathrm{Tr}(\rho^{\otimes n}(W-Y)^\dagger(W-Y)),\qquad
 d=\mathrm{Tr}(\tau^{\otimes n}(W-Y)^\dagger(W-Y)).
```
Thus $e$ is vector error and $d$ is squared error.

**Result.** There is a finite constant depending only on $`\rho`$ for which
```math
 d\le K_\rho\sqrt N\,e,\qquad 1\le N\le n .
 \qquad (1)
```
Here $N$ is determined by two tests on the original marginal inputs, defined below. It ignores unused copies. In particular an exactly shared bit still cannot appear at any finite number of copies. At complex maximal correlation one the order $`\sqrt n`$ cannot be improved in general, even with no shared resource and a moving register of dimension $`n+1`$. At strictly smaller correlation use the sharper [linear bound on squared errors](the-sharp-cost-of-moving-a-register-between-correlated-memories.md) with the same coefficient for every $n$.

## An observable count of changed copies

Use the common-index contractions $`P=(P_i)_i,Q=(Q_i)_i`$ of [the two descriptions](the-sharp-cost-of-moving-a-register-between-correlated-memories.md#different-resources-one-set-of-coefficients). Their columns act on the two marginal input spaces respectively. Test $P$ on the canonical purification of $`a^{\otimes n}`$. Implement the column as a contraction with a failure outcome. On success project each output site together with its own reference onto its original local purification. Record just the first site failing this local projection in any fixed order. Assign no site on global failure or if all local tests pass. Repeat the definition with $`Q,b`$. Add the two subprobabilities at site $j$ to get $`z_j`$, and put
```math
 s=\sum_j z_j,\qquad N=\frac{s^2}{\sum_j z_j^2}
```
when $`s\gt0`$, taking $`N=1`$ otherwise. This is the inverse collision probability of the normalized site distribution. An extra copy on which both descriptions act by identity never fails. These are population probabilities with access to the two local contractions, including their defining adjoints and the local purifications. The claim includes no query bound for estimating rare events or constructing adjoints from samples.

Let $`x_i=P_i\sqrt{a^{\otimes n}}`$ and $`y_i=Q_i\sqrt{b^{\otimes n}}`$, with Hilbert–Schmidt norms on these two stacks of matrices. Vectorization realizes the local tests as coordinate projections onto $`\sqrt a`$ and $`\sqrt b`$ in operator Hilbert space. In particular $s$ is the sum of the two squared norms away from the respective all-identity directions.

For matrices $`U,V`$ on one copy write $`F(U,V)=U\otimes I-I\otimes V`$, with the same notation for whole lists of inputs. As in the [single-input comparison](when-moving-a-wire-preserves-agreement-on-independent-memories.md#what-is-matched-exactly), put $`b_0=2-\|x\|_2^2-\|y\|_2^2\ge0`$. Then
```math
 e^2=b_0+\sum_i\|F(P_i,Q_i)\sqrt{\rho^{\otimes n}}\|_2^2,\qquad
 d=s+b_0+\sum_i|\mathrm{Tr}(a^{\otimes n}P_i)-\mathrm{Tr}(b^{\otimes n}Q_i)|^2
 \le s+e^2 .
 \qquad (2)
```
The inequality is Cauchy on the true state.

## Retaining the entire matched subspace

For one copy, the form on $`(U\sqrt a,V\sqrt b)`$ given by $`\mathrm{Tr}(\rho(U^\dagger\otimes V))`$ defines a contraction by Cauchy. Its matrix tensorizes. This uses the same argument as [Beigi v5, Theorems 1 and 2(a)](https://arxiv.org/pdf/1210.1689v5#page=4). Keep **all** singular pairs at singular value one, starting with $`\sqrt a,\sqrt b`$. Such pairs have the form $`A\sqrt a,B\sqrt b`$ with $`F(A,B)\sqrt\rho=0`$, by equality of the two vectors in Cauchy. All remaining singular values are at most some $`\lambda\lt1`$, taking zero if needed. On the product the top singular pairs are the products of top pairs, and the same $`\lambda`$ bounds the rest.

Project $`(x,y)`$ jointly onto this matched subspace, with equal coefficients on the two members of every top pair. Write $`(X,Y')`$ for this projection. In a singular pair of value $u$ the true squared difference has matrix with diagonal $`1,1`$ and off-diagonal $`-u,-u`$. Its positive eigenvalues are at least $`1-\lambda`$ on all copies, including unmatched dimensions. Therefore
```math
 \|x-X\|_2^2+\|y-Y'\|_2^2\le c^2 e^2,\qquad c=(1-\lambda)^{-1/2}.
 \qquad (3)
```
In particular the approximation involves neither the dimension of the shared resources nor any inverse of an exponentially small marginal probability.

## Summing the one-copy test

Take the Hermitian witnesses $`H,J`$ from [the finite matrix inequality](when-moving-a-wire-preserves-agreement-on-independent-memories.md#a-finite-witness-for-the-estimate). We may center them separately by subtracting $`(\mathrm{Tr}H)a,(\mathrm{Tr}J)b`$. Their traces sum to zero. The two local means coincide on matched pairs, as do their marginal second moments, so both witness conditions are unchanged. Set
```math
 L=a^{-1/2}Ha^{-1/2},\quad R=b^{-1/2}Jb^{-1/2},\quad
 V=\max\{\sqrt{\mathrm{Tr}(aL^2)},\sqrt{\mathrm{Tr}(bR^2)}\},\quad
 M=\max\{\|L\|,\|R\|\}.
```
For weights $`w_j\ge0`$ put $`L_w=\sum_j w_j L^{(j)}`$, each summand acting on its indicated site only. Define $`R_w`$ similarly. Let $Z$ be the sum of the following two tests on the matched stacks.
```math
 Z=\mathrm{Tr}(X^\dagger X L_w)+\mathrm{Tr}((Y')^\dagger Y' R_w).
```
Treat a stack as a column, summing over its common index in the adjoint product.

For a fixed site, expand all other sites in their matched orthonormal bases. Both stacks have the same expansion coefficients in these paired bases. For each outside index and each column index the two remaining local vectors give a matched pair. The witness inequality bounds the sum of their squared norms off the identity directions by their two local tests. This follows because the independent square norm of a matched pair is exactly the sum of the two variances. Sum over the common outside index, then over sites. Thus $Z$ dominates the expected sum of weights of **all** failed local tests on these two subnormalized stacks. In particular, by (3) and the squared triangle inequality for the orthogonal first-failure projections,
```math
 \sum_j w_j z_j\le2Z+2\|w\|_\infty c^2 e^2 .
 \qquad (4)
```

Expand $`X=x+(X-x)`$ in the test. Contractivity gives $`x^\dagger x\le a^{\otimes n}`$. Its difference from that marginal has trace norm exactly $`1-\|x\|_2^2`$. Centering gives
```math
 \mathrm{Tr}(a^{\otimes n}L_w)=0,\qquad
 \|xL_w\|_2^2\le\mathrm{Tr}(a^{\otimes n}L_w^2)\le V^2\|w\|_2^2,\qquad
 \|L_w\|\le M\|w\|_1 .
```
Bound the linear error terms using the middle estimate, and the two quadratic errors and the two trace defects using the last. Adding the other side gives
```math
 Z\le2\sqrt2\,c V\|w\|_2 e+M(1+c^2)\|w\|_1 e^2 .
```
Consequently (4) gives
```math
 w\cdot z\le A\|w\|_2 e+B\|w\|_1 e^2,\qquad
 A=4\sqrt2\,cV,\quad B=2M(1+c^2)+2c^2.
 \qquad (5)
```
Choosing $`w=z`$ and dividing by $`\|z\|_2`$ when nonzero gives $`s\le A\sqrt N\, e + B N e^2`$. Use (2) if $`\sqrt N\,e\le1`$, and $`d\le4`$ otherwise. This proves (1) with $`K_\rho=4+A+B`$. [Lean](../lean/FirstFailedMemoryCopy.lean) checks the scalar inference including the case where all the recorded weights vanish.

## One joint register suffices for the lower bound

Suppose complex maximal correlation is one. Choose a centered matched pair $`P,Q`$ with both marginal square norms one. Fix
```math
 0\lt\alpha\lt 1/\max\{\|P\|^2,\|Q\|^2\}.
```
Keep the local input spaces as the two outer outputs. On the first side use the column
```math
 P_0=\sqrt{I-\alpha G_P},\qquad
 P_j=\sqrt{\alpha/n}\,P^{(j)},\quad 1\le j\le n,\qquad
 G_P=n^{-1}\sum_{j=1}^n(P^\dagger P)^{(j)} .
```
The other description uses the corresponding $Q$ column on the second side. Each leaves the opposite site alone. These are isometries. Each nonzero index gives exact agreement on the true input. For index zero, $`G_P`$ has mean one and variance $`O(1/n)`$ under $`a^{\otimes n}`$. The square-root function used here has bounded derivative over the whole spectral interval. Replacing $`P_0`$ by the scalar $`\sqrt{1-\alpha}`$ therefore costs $`O(1/n)`$ in squared norm. The other site obeys the same bound. This proves
```math
 e^2=O(1/n),\qquad d=2\alpha+O(1/n).
```
Each side contributes exactly $`\alpha/n`$ at each first-failed site from the nonzero indices. The two remaining failure lists from index zero have combined mass $`O(1/n)`$. Thus $`\sum_j z_j^2=4\alpha^2/n+O(1/n^2)`$ and $`N/n\to1`$.

For input dimensions $`d_1,d_2`$, the joint physical input dimension is $`(d_1d_2)^n`$ and total output dimension is $`(n+1)(d_1d_2)^n`$. A minimal purification of the actual input adds a reference of dimension $`\mathrm{rank}(\rho)^n`$. Independent marginals use $`(d_1d_2)^n`$ for that reference. The moving register needs $`\lceil\log_2(n+1)\rceil`$ qubits. There is no prior entanglement, extra discarded work, measurement, postselection or communication in defining the two maps. Only their placement differs. No circuit synthesis cost is asserted.

## Actual two-product example

Take the [nonorthogonal product mixture](when-moving-a-wire-preserves-agreement-on-independent-memories.md#controls-and-limits) at $`c=1`$ in that example, with
```math
 P=Q=\begin{pmatrix}1&-2\\[0pt]0&-1\end{pmatrix},\qquad \alpha=1/8.
```
The two eigenvalues of $`P^\dagger P`$ are $`3\pm2\sqrt2`$. Both conditional kets have the same spectral probabilities since the mean is one in each. Consequently measurements of the site squares have identical independent laws on all $`2n`$ sites even under the true joint density. If $G$ is the mean of $n$ such outcomes on one side, then
```math
 e^2=2\,\mathrm{Var}(\sqrt{1-\alpha G}),\qquad d=2\alpha+e^2,\qquad
 n e^2\longrightarrow\frac{2\alpha^2}{1-\alpha}.
```
Indeed $`\mathrm{Var}(G)=4/n`$ and the fourth centered moment is $`O(n^{-2})`$ by expanding independent bounded summands, so the Taylor remainder has square mean $`O(n^{-2})`$. The scaled ratio $`d/(\sqrt n\,e)`$ tends to $`\sqrt{7/4}`$.

[The check](../experiments/where_the_first_purified_memory_copy_changes.py) contracts the small product operators, applies both orders of the local verification tests and compares nonidentical entangled priors with local dimensions $`2,3`$. At $`n=2`$ it also builds the entire pair of isometries and purifications. In $`36`$ cases through $`n=5`$, the centered test and the shifted witnesses with traces $`3,-3`$ agreed. On five copies, using one copy gave $`N=1`$. Using all gave $`4.99999999`$. For $`n=1048576`$ the spectral sum over the binomial law gives $`e^2\approx3.40598\cdot10^{-8}`$, $`d\approx0.25000003406`$ with a $`21`$-qubit register. This last computation evaluates the formula without constructing exponentially large operators.

## Where common randomness differs

A copied perfect common bit with nontrivial probabilities would violate (1) even at one finite $n$. Grant the stronger classical-output comparison from [George and Tomamichel v3, Theorems 50 and 51](https://arxiv.org/pdf/2505.15281v3#page=30) and the [public arithmetic and geometric endpoint argument](https://github.com/the-omega-institute/trureturing/blob/d89d310fc52b31f6be3359832a1ecf46c7c14159/Blueprint/D5/S3/Quantum/GeorgeTomamichelMaximalCorrelation.md). The latter repository [reports a formal proof](https://www.trureturing.org/research/george-tomamichel-2025-am-gm-maximal-correlation/) that geometric maximal correlation one implies a nontrivial perfectly agreeing pair of projections. I have not rebuilt that external development. Together they already preclude extracting even asymptotically common nondegenerate classical data by local measurements on many copies when the original bit is absent.

The proof of (1) is independent of that external endpoint. It compares purifications of two placements of a quantum wire. The small-error example supplies no pair of local classical decisions. The dependence on $N$ leaves open the cost for a wire of fixed dimension as the number of physical copies increases.
