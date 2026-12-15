# Changing hidden components of a fixed quantum wire

On independent copies of a finite bipartite density $`\rho`$ use the [two placements](one-sided-agreement-tests-for-a-fixed-quantum-wire.md) of a wire of dimension $m$. In $W$ the left local isometry writes the wire, in $Y$ the right one does. Keep all local work in the common output. Each placement has its own finite shared pure resource, independent of the input. Their Schmidt probabilities and ranks can differ. With marginals $`a,b`$ and $`L=(W-Y)^\dagger(W-Y)`$ write
```math
 x=e^2=\mathrm{Tr}(\rho^{\otimes n}L),\qquad\space
 d=\mathrm{Tr}((a\otimes b)^{\otimes n}L).
```
Call a law continuous here if $d$ tends to zero with $x$ for every fixed $m$, uniformly over $n$, both resources and both placements. Work throughout on the supports of the two marginals.

**Results.** Continuity passes to finite products, and to finite mixtures of continuous laws whenever the mixture has no perfect common bit. It also passes from a law supported inside a larger one if their two marginal supports agree. In particular it depends only on support. These implications cover entangled examples with nontrivial orthogonal projections in **each** local matched algebra. The two projections need not be mates. I do not know that these rules resolve every entangled input without a perfect common bit.

## Checking the projection criterion

A matched pair consists of matrices $`X,Y`$ with $`XP=P Y^\top`$ on every coefficient matrix $P$ in the support. Compression to the local supports matters. Appending one unused local coordinate gives a spurious matched pair of rank-one projections, both with probability zero. A common bit requires orthogonal projections on both sides in the **same** matched pair, with probability strictly between zero and one.

The local square separation in [the one-sided test](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#from-a-projection-test-to-a-positive-form) checks only one algebra. I verified the orientation in [Davidson, Kribs and Shpigel, Theorem 5.15](https://arxiv.org/pdf/math/0411521v1#page=24). A failure of strict separation gives centered nonscalar matrices with $`\sum_i X_i^\dagger X_i=D+D^\dagger`$ in the sense that $D$ and the $`X_i`$ belong to the local algebra. Congruence by $`(I+D)^{-1}`$ sends
```math
 (I-D)^\dagger(I-D)+2\sum_i X_i^\dagger X_i=(I+D)^\dagger(I+D)
```
to a column normalization. The column whose entries are $`(I-D)(I+D)^{-1}`$ and two copies of each $`X_i(I+D)^{-1}`$ cannot be scalar. Otherwise the first entry makes $`(I+D)^{-1}`$ scalar too. Apply the theorem to the row of **adjoints**. Compress its recurrent projection to the finite algebra and take adjoints as in the parent. If this projection is identity, the resulting self-adjoint nonscalar algebra supplies a nontrivial spectral projection. Conversely an orthogonal projection $P$ is already the first entry of the isometric column $`(P,I-P)`$ and defeats strict square separation.

The [rational test](../experiments/solving_both_matched_algebras_on_singular_entangled_inputs.py) takes three tag bases with columns
```math
 S_0=(e_0,e_0+e_1,e_0+e_2),\quad\space
 S_A=(e_0,e_1,e_1+e_2),\quad S_B=(e_0,e_0+e_1,e_2).
```
For the left and right columns $`u_i,v_i`$ with the same index, take the product tag tensored with either the vacuum $`|00\rangle`$ or $`\psi=(|01\rangle+|10\rangle)/\sqrt2`$. The support spans these six vectors. For each tag, matching on the vacuum and the excitation forces the two local blocks in the respective tag bases to have the same form $`x_i I+y_i|0\rangle\langle1|`$. Indeed each local two-dimensional span is invariant by the excitation equation, and the vacuum fixes the first column. The script solves the unrestricted linear system, including both real and imaginary parts when testing self-adjointness.

| Left and right tags | Hermitian left | Hermitian right | Both Hermitian |
| --- | ---: | ---: | ---: |
| $`S_0,S_0`$ | 1 | 1 | 1 |
| $`S_0,S_B`$ | 1 | 2 | 1 |
| $`S_A,S_B`$ | 2 | 2 | 1 |
| $`S_A,S_A`$ | 2 | 2 | 2 |

On $`S_0`$ write $`P_i=u_i u_i^\dagger/\|u_i\|^2`$. Use
```math
 H=\sum_{j=1,2}\left(P_0+P_j-\frac{u_0u_j^\dagger+u_ju_0^\dagger}{u_0^\dagger u_j}\right)\space
 \otimes |0\rangle\langle0|+S_0 S_0^\dagger\otimes\mathrm{diag}(-1,1).
```
The real tag overlaps in the denominators are nonzero. Then $`\mathrm{Tr}(HX)=0`$ and
```math
 \mathrm{Tr}(HX^\dagger X)=\sum_{j=1,2}|x_j-x_0|^2+\sum_i\|u_i\|^2|y_i|^2 .
```
This has rank five as a complex Hermitian form. Scaling gives the required centered inequality by finite dimensionality. On $`S_A,S_B`$ the left can project onto tag zero and the right onto tag two. Both mates are oblique. Restricting to two support vectors, even with an invertible matrix among them, cannot remove either local projection while retaining the local supports, because it only drops matching equations. Two signed regular pencils retain exactly the third row of the table.

## Charging independent groups once

For independent groups of physical pairs, let $`d_J`$ denote the squared error after replacing the law on just the groups in $J$ by the products of their own marginals. Each group can already consist of many copies. For nonnegative weights on replacement sets with $`\sum_{J\ni i}w_J\ge1`$ for every group $i$, and at least one group,
```math
 d\le\sum_J w_J d_J,\qquad\space
 d\le\sum_i d_{\{i\}}. \qquad (1)
```
Compare [matrix Efron–Stein, Theorem 1](https://arxiv.org/pdf/1506.06801#page=5) for independent classical arguments. Here each replacement breaks a quantum correlation while preserving the two physical marginals.

Use the [open resource contractions](a-fixed-quantum-wire-over-many-separable-memories.md#which-prior-appears-in-each-sum) with stacks $`P_{hsr}=\sqrt{\eta_r}T_{h,sr}`$ and $`Q_{hsr}=\sqrt{\omega_s}U_{h,rs}`$. The probabilities are those of the two different priors. In the left column inner product $`\mathrm{Tr}(a X^\dagger Y)`$ with the whole left marginal $a$, decompose orthogonally by the exact set $S$ of groups centered against the identity. Do likewise on the right. Write $`a_S`$ for the sum of the two squared stack norms on that set. Column contraction gives $`\sum_S a_S\le2`$. For the real overlap $`R_S`$ of the two corresponding pieces against the true law, joint Cauchy gives $`b_S=a_S-2R_S\ge0`$. Distinct sets have zero cross terms by independence and centering. Replacement kills precisely the terms meeting $J$ in the sense that these overlaps become zero while every disjoint term keeps its value.

Thus with $`u=2-\sum_S a_S+b_\varnothing\ge0`$,
```math
 d_J=u+\sum_{S\ne\varnothing}\space
 \begin{cases}a_S & S\cap J\ne\varnothing,\\[0pt]
 b_S & S\cap J=\varnothing.\end{cases}
```
Every nonempty $S$ is hit with weight at least one. This proves (1). [Lean](../lean/ChangingGroupsOfPhysicalMemories.lean) checks this finite covering deduction, taking the nonnegative terms and coverage as hypotheses. The constant one is tight by writing a common bit from one group and ignoring the others. True error is zero, and the independent squared error $`4p(1-p)`$ for a bit of probability $p$ occurs on replacing its own group alone.

To bound $`d_{\{i\}}`$, purify all **other** groups as an additional shared prior with the purifying register kept untouched on one side. Tensor this same extra state with each original resource separately. It is independent of group $i$. The isometries keep the same work and act trivially on the extra purification. Both the true error and the error replacing group $i$ are therefore exactly the required ones. This proves the finite product assertion with the sum of the individual moduli at the same true squared error. For a partial list of groups, the other groups can first be absorbed in both priors.

## Replacing a hidden part

Take a fixed finite decomposition $`\rho=\sum_i p_i\sigma_i`$, with no classical label delivered. Replace any specified continuous components by $`\sigma_{i,A}\otimes\sigma_{i,B}`$, leaving the remaining components unchanged. Call the resulting density $`\rho'`$. If $`d\le F_i(x)`$ on each selected component for a nondecreasing concave bound $`F_i`$, then
```math
 \mathrm{Tr}((\rho')^{\otimes n} L)\le x+\sum_{i\ {\rm selected}}F_i(x). \qquad (2)
```
Expand the tensor powers over the same hidden words. For each word collect positions of each selected type into a group. Treat unselected positions as spectators. The product calculation charges each present type once at the true squared error for this word. If no selected type occurs, keep that true error. Average and use Jensen. Without a concave bound, split at conditional squared error $`\sqrt x`$. The exceptional words contribute at most $`4\sqrt x`$ since $`L\le4I`$. Either way, vanishing true error forces vanishing error on the new law, with no dependence on $n$. The argument exposes no word register to either map.

The enlarged support contains the original one, and the marginals stay fixed. If the new law is continuous then the original law is, by (2) and the identical final product. If all components are replaced, the new law is separable. A perfect common bit on it would restrict to a perfect common bit with unchanged probability on the old support. The [separable estimate](a-fixed-quantum-wire-over-many-separable-memories.md) therefore proves the mixture assertion. Conversely a perfect common bit obstructs continuity at $`m=2`$.

In particular, if a continuous $`\sigma`$ is supported inside $`\rho`$, write $`\rho=p\sigma+(1-p)\zeta`$ with $`0\lt p\lt1`$ by finite-dimensional domination. Replacing the first term adds the rectangle $`\mathrm{supp}(\sigma_A)\otimes\mathrm{supp}(\sigma_B)`$ to the support. One can iterate this finite enlargement whenever another continuous piece becomes available. A preexisting common bit persists. Its projections preserve the smaller local supports by the matching equations, and agree there with a deterministic value since $`\sigma`$ is continuous. Thus they still agree on the entire added rectangle.

If the local supports of $`\sigma`$ are the original ones, $`\rho'\ge c(a\otimes b)`$ for some $`0\lt c\lt1`$. Subtract the product term and normalize. The remainder has the same marginals, so on centered columns the correlation norm of $`\rho'`$ is at most $`1-c`$. On any nonempty support in a tensor power the same bound holds by multiplication. Hence each $`b_S`$ there is at least $`c a_S`$, proving
```math
 c d\le\mathrm{Tr}((\rho')^{\otimes n}L). \qquad (3)
```
Only the one-copy domination constant enters. It need not be uniform as the spectrum changes.

## A coherent input outside both one-sided tests

Use the $`S_A,S_B`$ row, with normalized product tags $`t_i`$. Take $`\sigma`$ to be the uniform mixture of the six tagged vectors. It factors into a separable tag law with connected overlap graph and the [vacuum and Bell mixture](a-qubit-over-many-mixtures-of-vacuum-and-a-bell-pair.md). Both are continuous, so (1) applies. There is no separable piece inside this support with the same local supports. In invertible tag coordinates a vector has block diagonal coefficient matrix with blocks
```math
 \begin{pmatrix}x_i&y_i\\ y_i&0\end{pmatrix}.
```
Rank one forces every $`y_i=0`$, leaving the qubits in the vacuum.

For either sign put
```math
 z_\pm=(t_0\otimes|00\rangle\pm i t_2\otimes\psi)/\sqrt2,\qquad\space
 \rho_\pm=(\sigma+z_\pm z_\pm^\dagger)/2 .
```
These states mix the two factors coherently and are entangled. Their two-qubit marginal has nonzero coherence between $`01`$ and $`10`$ and no $`11`$ weight, so partial transpose has a negative principal minor. Since $`z_\pm z_\pm^\dagger\le6\sigma`$ by the six-column frame, $`\rho_\pm\le7\sigma/2`$. The updated law dominates half the product of the marginals of $`\sigma`$, giving $`c=2/49`$ in (3). The identical support preserves the two local projections and excludes a common bit. Both signs are continuous.

The [direct contraction](../experiments/keeping_both_prior_resources_on_hidden_mixture_components.py) checks 54 full isometry pairs including different prior ranks and singular padding. A joint two-copy wire in rotated bases tests all four component words with unchanged operations. Its true and updated squares are $`1.59355960,1.59568821`$ and $`1.60405969,1.60784097`$ for the two signs. If one allows a prior correlated with a fair physical bit, it can copy that bit for zero true error while independent redrawing gives squared error one. Group independence matters separately. Take identical uniform left trits, constant right inputs, and a flag for two left zeros against the constant zero. The product of the **whole** marginals costs $`2/3`$, while breaking either trit away from its spectator gives only $`2/9`$ apiece. This is outside (1). All estimates concern the fixed wire model and give no complexity class conclusion.
