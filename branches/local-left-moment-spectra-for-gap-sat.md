# Predicting left SAT signs from the spectra seen by individual right sites

On the [signed Not-2 reduction](predicting-one-side-of-hard-parities.md), each block has one left site $i$, two distinct right sites $j,k$, and preferred sign product $`s_C`$. Sample a block uniformly and orient its two right endpoints uniformly as $`j\to k`$. Let $`\pi_j`$ be the resulting source-endpoint distribution. Suppose a normalized real Boolean degree-four pseudoexpectation $L$ predicts a mean parity error $`\delta=\mathbb E_C(1-s_C L(X_iX_jX_k))/2`$. Write $`l_i`$ for its unit left singleton Gram vectors. The decoder needs only their pair Gram $G$, the signs, and the public scopes.

For each used right site $j$, form the local left covariance $`\mathbb E[l_i l_i^\top\mid j]`$. Let $`P_j`$ project onto its top $r$ directions, or its whole support when smaller. Set $`T=\mathbb E_{i,j}\|P_j l_i\|^2`$, the occurrence-weighted sum of the top $r$ eigenvalues at each right endpoint. No common subspace of dimension $r$ is required. All these spectra are computable from weighted principal submatrices of $G$.

For any proposed left sign word $a$, write $B(a)$ for the native bipartite right Gram maximum of $`\mathbb E_{C,j\to k}s_C a_i\langle u_j,v_k\rangle`$. The existing decoder rejects all NO instances at $`B\le64\alpha`$, decides with additive SDP precision $`\alpha`$, and can extract a raw word at $`B\ge72\alpha`$. The two list constructions below lower-bound the maximum $B$ attained on their output.

## One shared hyperplane with different right-side test vectors

The degree-two monomials and the singletons belong to the same Gram space. Put $`d_C=l_i-s_C[X_jX_k]`$, where brackets denote the moment vector. Then $`\|d_C\|^2=4\delta_C`$, with $`\delta_C=(1-s_CL(X_iX_jX_k))/2`$. For any vector $`F_j`$ in the left-singleton span of norm at most one, represent it as a left linear polynomial. Its product with $`X_j`$ has the same norm by $`X_j^2=1`$, and
```math
          \langle [F_jX_j],[X_k]\rangle=\langle F_j,[X_jX_k]\rangle .
```
A zero-norm difference between two representations remains zero after multiplication by $`X_j`$. Use these vectors on the two sides of the right SDP, padding the first side to unit length in fresh coordinates if necessary. Consequently
```math
     B(a)\ \ge\ \mathbb E_{C,j\to k}
           a_i\big(\langle F_j,l_i\rangle-\langle F_j,d_C\rangle\big).
```
This is why the test direction can depend on the right endpoint even when a left site occurs at many different endpoints.

Draw a common standard Gaussian $g$ in the left Gram span, and output $`a_i=\mathop{\mathrm{sign}}\nolimits\langle g,l_i\rangle`$. For the proof, let $`e_{jh}`$ be an orthonormal basis of the chosen local subspace and use $`F_j=r^{-1/2}\sum_h\mathop{\mathrm{sign}}\nolimits\langle g,e_{jh}\rangle e_{jh}`$. The sign correlation of two Gaussian projections with inner product $z$ is $`2\arcsin(z)/\pi`$. Since $`z\arcsin z\ge z^2`$, the expected signal at $i,j$ is at least $`2\|P_jl_i\|^2/(\pi\sqrt r)`$. The local basis signs are independent fair bits, giving $`\mathbb E\langle F_j,d_C\rangle^2\le4\delta_C/r`$. Cauchy–Schwarz now yields
```math
                 \mathbb E B(a)\ \ge\space
              \frac{(2/\pi)T-2\sqrt\delta}{\sqrt r}.
```
In particular, if this exceeds $`73\alpha`$ by inverse-polynomial slack, a verified good prediction occurs with inverse-polynomial probability since $`B\le1`$. For example, compute the right score to accuracy $`\alpha/4`$ and retain an estimate above $`72.5\alpha`$, which ensures true score above $`72\alpha`$. Gaussian simulation and approximate vector factoring can absorb a smaller inverse-polynomial tolerance. The right-side $`F_j`$'s and mixed third moments are needed only to prove the bound. [Gaussian hyperplane signs](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf)

## A deterministic list from second left moments alone

For rational $`H,K\ge1`$ a deterministic polynomial-size list attains
```math
   \max_a B(a)\ \ge\space
   \frac{T-\sqrt{3T}(H^{-1}+K^{-1})-2\sqrt\delta}
        {HK\sqrt r}
```
in exact arithmetic. Arbitrarily small inverse-polynomial additive slack suffices for rational implementations. Neither local eigenspaces nor $r$ are used to generate the list.

Embed the left vectors in at most $`n_L`$ real coordinates. Enumerate an unbiased four-wise independent sign vector $g$ on those coordinates. One construction evaluates a random cubic at distinct points in a binary extension field of size at least $`n_L`$ and applies a fixed nonzero binary linear functional to each field value. Let $`Z=\langle g,l_i\rangle`$, and conditionally use a shared uniform threshold on $`[-1,1]`$ to output signs with means $`\mathop{\mathrm{clip}}\nolimits(Z,-H,H)/H`$. All signs are constant between successive thresholds from the $`n_L`$ values, so enumerate these intervals. In the analysis use $`F_j=P_jg/(K\sqrt r)`$ when $`\|P_jg\|\le K\sqrt r`$ and zero otherwise.

Put $`Y=\langle g,P_j l_i\rangle,\ t=\|P_jl_i\|`$. Then $`\mathbb E ZY=t^2,\ \mathbb E Z^4\le3,\ \mathbb E Y^4\le3t^4`$. Clipping $Z$ costs at most $`\sqrt3\,t/H`$ in this bilinear mean, by Cauchy–Schwarz and $`\mathbb E Z^2 1_{|Z|>H}\le3/H^2`$. The second cutoff has probability at most $1/K^2$ since $`\mathbb E\|P_jg\|^2\le r`$. Removing that event from the clipped product costs at most $`\sqrt3\,t/K`$ by the fourth moments. For the error term first average over the common threshold. The numerator of its absolute mean is at most $`\|\mathop{\mathrm{clip}}\nolimits(Z,-H,H)\|_2\,\|\langle g,P_jd_C\rangle\|_2\le2\sqrt{\delta_C}`$. Average the estimates using $`\mathbb E t\le\sqrt T`$. This proves the list guarantee.

For precision, embed by columns of the positive square root of $G$, extending the Gram span to Euclidean dimension $`n_L`$. If each represented left vector is within $`\epsilon`$ of its true column, the common-threshold mean changes by at most $`|\langle g,\Delta l_i\rangle|/H`$, of average at most $`\epsilon/H`$. The true comparison vector $`[X_jX_k]`$ and the analysis test vector have norm at most one. Thus the expectation bound loses at most $`\epsilon/H`$, without sign separation assumptions. An entrywise Gram approximation within $`\nu`$ has operator error at most $`n_L\nu`$. Symmetrizing it, projecting to the positive cone, and taking its positive square root gives column errors at most $`\sqrt{2n_L\nu}`$ plus factorization tolerance by the PSD square-root inequality. All list members are scored using the original right SDP; no assumption on the constructor's output is needed on a NO.

For example with $`T=1,\ H=K=8,\ \delta\le4\alpha`$, the numerator is $`1-\sqrt3/4-4\sqrt\alpha`$. For sufficiently small fixed $`\alpha`$, any neighborhood rank $`r\le c/\alpha^2`$ for a sufficiently small absolute $`c>0`$ therefore suffices for deterministic gap decision with room for precision. A polynomial-time constructor on every YES meeting the bound above $`74\alpha`$ gives $P=NP$. A uniform efficient quantum Gram estimator on every YES meeting it gives $`\mathrm{SAT}\in\mathrm{BQP}`$ and would give $P=NP$ under $P=BQP$. Existence with a known satisfying word is immediate at rank one. One can solve the ordinary degree-four parity-loss SDP in polynomial time to additive precision. A satisfying word makes its optimum at most $`4\alpha`$ on the annotated YES family. For that feasible solution the local spectral profile is directly testable. What remains open is finding a sufficiently concentrated solution on every YES, or recovering a useful proposal when the computed profile is diffuse. A numerical SDP implementation must reserve slack for feasibility and factorization errors.

The local and global ranks can diverge. Give each left site its own pair of right sites and use one parity block on this disjoint triple. Draw its left spin and its first right spin independently, and set the second right spin to enforce the preferred parity. The genuine law has $`\delta=0`$, its full left Gram is the identity of arbitrary size, and every right neighborhood has rank one. Here every left prediction has an exact right completion. On high-girth NO with zero-error moments, the left singletons can also be orthogonal, but each right site's incident left labels can be numerous. In the annotated model, the Gaussian bound forces $`T\le32\pi\alpha\sqrt r`$ on any such NO table with $`\delta=0`$. It leaves open how to obtain local concentration specifically on YES. [Hard source](prescribed-exceptions-in-near-parity-sat.md) · [Prefix criterion](conditioning-left-moments-for-gap-sat.md) · [Finite controls](../experiments/local_left_moment_spectra_for_gap_sat.py)
