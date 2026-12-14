# A source word from a boundary spin matrix

Can the shared-site proposal be specified by one efficiently constructed matrix, without first selecting a physical planar graph? Let $K$ be any real skew-symmetric matrix on an ordered list of $n$ old sites. Write $`s_i=\pm1`$, $`s_U=\prod_{i\in U}s_i`$, and
```math
 D_K(s)=\sum_{|U|\ {\rm even}}\mathop{\mathrm{Pf}}\nolimits(K_U)s_U,\qquad
 Q_K(s)=\frac{2^{-n}D_K(s)^2}{\det(I+K)} .
```
The empty Pfaffian is one. Parseval and the principal-minor expansion of $`\det(I+K)`$ show that $`Q_K`$ is a probability law for **every real $`K`$**. In particular the normalization never vanishes. Rational input with polynomial bit length will be assumed for the algorithms.

If $`K_{ij}`$ for $`i\lt j`$ are the ordered pair moments of a physical zero-field planar Ising boundary, its actual spin law is $`2^{-n}D_K(s)`$ by the Groeneveld–Boel–Kasteleyn boundary correlation identity and Walsh inversion. This identity applies to a common boundary sequence, including signed couplings with positive Boltzmann weights. For such a table, $`Q_K`$ is its normalized squared density. On an outerplanar signed pair graph take the boundary model at half the desired inverse temperature. Then $`Q_K`$ gives the desired old-source Ising law exactly. More generally a supplied word $w$ can always be encoded by taking $`K_{ij}=w_iw_j`$ above the diagonal: every even principal Pfaffian is $`w_U`$, so $`Q_K`$ is supported on $w,-w$. The construction problem is choosing a useful matrix and ordering from the clauses alone. [Groeneveld, Boel and Kasteleyn, 1978, boundary-sequence theorem](https://www.lorentz.leidenuniv.nl/IL-publications/dissertations/sources/Boel_1978.pdf) · [Complete guarded source law](cyclic-guarded-source.md)

## A polynomial contraction for prefix evidence and extra tests

For the law $`Q_K`$, any prescribed prefix and $l$ additional pinned sites have exact mass computable with at most $4^l$ Pfaffians of order $2n$. There is no lower bound on the probability of the prefix. Here is an explicit construction including the signs from crossings.

Use two copies of the site list in the order $`1,\ldots,n,n',\ldots,1'`$. Form a block-diagonal skew matrix $B$ with the original $K$ on the first list. For $`i\lt j`$ its second block has entry $`B_{j',i'}=K_{ij}`$. Reversing a list of even length $2h$ and negating its skew matrix both contribute sign $(-1)^h$. Thus for any even subsets $U,V$, the two corresponding blocks have principal Pfaffian product $`\mathop{\mathrm{Pf}}\nolimits(K_U)\mathop{\mathrm{Pf}}\nolimits(K_V)`$.

Expand the square of $`D_K`$ and average the free spins. Terms survive exactly when the two chosen subsets agree on every free site. On each additional pin after the prefix enumerate its two membership bits, one per copy. For this enumeration force an included copy to come from $B$, and an excluded copy from the second matrix $C$ described below, by zeroing its row and column in the opposite matrix. Membership on the prefix is free to vary in the expansion.

For the pinned copies form a clique in $C$, with upper-triangular entries $`s_i s_j`$ for their prescribed values in the displayed list order, also between distinct copies of the same site. For a free site $i$, the only allowed $C$-edge is between $i$ and $i'$. Give it weight $`(-1)^{t_i}`$, where $`t_i`$ is the number of *excluded* additional-pin copies strictly between $i$ and $i'$. Apply the row restrictions after setting these weights. The paired free-site edges are nested. Removing one such edge from a Pfaffian leaves a sign equal to minus one to the power of the number of remaining vertices strictly between its endpoints. Other live free-site pairs contribute even counts. The only other interior vertices are exactly the prescribed excluded pin copies counted by $`t_i`$, since the prefix lies outside. Thus the edge weights cancel these signs. The remaining clique has even cardinality and principal Pfaffian equal to the product of its prescribed spin signs, since every even all-ones upper skew matrix has Pfaffian one by expansion. Across the two copies the product of *all* pinned signs is one. The clique product on excluded copies is therefore exactly the desired product on included copies.

For $`T_{jj}=(-1)^j`$ in one-based display order, compute
```math
 \mathop{\mathrm{Pf}}\nolimits(C-TBT)
 =\sum_{|E|\ {\rm even}}\mathop{\mathrm{Pf}}\nolimits(B_E)\mathop{\mathrm{Pf}}\nolimits(C_{E^c}).
```
The sign for moving $E$ to the front is $`(-1)^{\sum_{j\in E} j-|E|(|E|+1)/2}`$; the sign of the twist on $`B_E`$ cancels it. The preceding construction shows that summing these Pfaffians over the extra-pin memberships gives exactly the sum of the surviving Walsh terms. Multiply by $`2^{-\#\mathrm{pins}}/\det(I+K)`$ for the required probability. The Pfaffians, determinant, and sums have polynomial bit complexity when $`l=O(\log n)`$, including if many terms cancel. This derivation also handles odd $n$, since the doubled list is always even.

Sequential prefix probabilities already give an exact expected-polynomial classical sampler with rational coins. More strongly, if $`Q_K`$ gives inverse-polynomial probability of beating the original threshold by constant slack, the verifier walk and these prefix plus test marginals produce a deterministic word on this instance that beats the strict threshold. Inverse-polynomial mean slack only needs the original constant-arity tests. Thus a uniform deterministic construction on every YES of a complete reduction under the robust-tail guarantee would give **P = NP**. A good old word on the cyclic guarded image extends to a full native word at its certified minimum cost. [Native word extraction](verifier-walk-marginals.md#recovering-a-word-on-the-same-native-instance)

## A consistency test for the unsquared boundary formula

For the physical boundary law $`P_K=2^{-n}D_K`$ the exact squared-density moment relative to a uniform word is $`\det(I+K)`$. The same holds on any chosen subset with the corresponding principal submatrix. For $m$ ordinary old ORs of maximum occurrence $D$ and distinct ports, a uniform word beats threshold $`\gamma m`$, $`\gamma<1/8`$, with probability at most $`e^{-cm}`$, $`c=2(1/8-\gamma)^2/(3D)`$. Cauchy–Schwarz bounds the probability for the boundary proposal by $`\sqrt{\det(I+K)e^{-cm}}`$. Allowing either the measured old word or its global complement costs at most a factor two. This permits arbitrary repair of private native bits after the old word is fixed. On the canonical zero-loss metric in the pair-relaxation calculation, distinct old sites have correlation zero. Any **single** planar law realizing these pairs with all old sites on the same boundary is exactly uniform on the old sites, so its strict native success is exponentially small on every YES. With perturbed pair data, $`\log\det(I+K)=\sum_j\log(1+\sigma_j^2)\le\sum_{i\lt j}K_{ij}^2`$, using one singular value $`\sigma_j`$ per skew block. Sublinear squared correlation sum also gives exponential failure. These bounds concern $`P_K`$, whose pair data are actually $K$; $`Q_K`$ can have different pair moments. [Complete metric and scope](planar-pair-consistency.md)

There is a deterministic way to use an arbitrary signed $`P_K`$ as a diagnostic. Every pin event has signed mass $`2^{-k}D_{K_I}(s_I)`$ for its $k$ prescribed signs. Compute $D$ with one Pfaffian by the twist identity above, using the upper all-ones skew matrix for $C$, $`B=\mathop{\mathrm{diag}}\nolimits(s)K_I\mathop{\mathrm{diag}}\nolimits(s)`$, and an extra zero row and column in $B$ if $k$ is odd. If the predicted mean native loss is below its budget, split the signed score $`\mathbb E_{P_K}[\mathbf1_{\rm prefix}(\mathrm{budget}-\mathrm{loss})]`$ across the two next pins and retain a positive child. Each score needs only one prefix plus the endpoints of each test. At a full word one either gets measured loss below budget or an explicit negative full-atom value of the proposed boundary law. This is an exact audit of an attempted matrix without a positivity oracle.

## A sharp test for crossing independent edges

Let $K$ have nonzero upper entries $`k_e`$ only on a matching. Each term in $`D_K`$ chooses a set of whole matched pairs $S$ and has sign $`(-1)^{\#\mathrm{cross}(S)}`$ from their chord crossings. In $`Q_K`$ the correlation on a matching edge $e=ij$ is
```math
 \mathbb E[s_i s_j]
 =\frac{2k_e}{1+k_e^2}
        \prod_{f\ {\rm crossing}\ e}\frac{1-k_f^2}{1+k_f^2}.
```
Indeed multiplying by $`s_i s_j`$ pairs subsets differing on $e$; their sign product counts just selected crossing neighbors. All other choices sum independently. For two crossing edges the magnitudes of the two correlations sum to at most one: write $`a_i=2|k_i|/(1+k_i^2)`$, $`b_i=|1-k_i^2|/(1+k_i^2)`$, and use $`a_e b_f+b_e a_f\le1`$.

For one isolated crossing pair define $u,v$ as the two edge spin products. Its polynomial is $1+k u+h v-kh uv$. For any target pair $(u,v)$ the probability under $`Q_K`$ is at most $1/2$, since the bilinear form on $(1,ku),(1,hv)$ has matrix entries $1,1,1,-1$ and operator norm $`\sqrt2`$. Take $b$ independent four-site blocks with this order, encoding each of the two desired edge parities by complementary NAE tests with a fresh helper. Either helper value costs precisely the indicator of a wrong parity. For a matching-supported $K$ at arbitrary real edge weights, the chance of fewer than $`\alpha b`$ failures for fixed $`\alpha<1/2`$ is at most $`\exp[-2(1/2-\alpha)^2 b]`$ by independence and bounded differences on the indicators of an imperfect block. This is an explicit satisfiable source. Ordering each matching pair consecutively and setting its signed weight to unit magnitude instead returns a perfect word with certainty. The test distinguishes the ordering of a sparse proposal even when its coefficient magnitudes can use the full input. General dense matrices and arbitrary order selection are outside the negative result. [Exact controls](../experiments/boundary_spin_word.py)

## Testing the matrix supplied by the zero-loss pair table on a complete gap image

There is a direct choice of $K$ from the two-NAE compiler. For minimum-word search, use its exact common-reference reduction. Put all public sites (incoming 3SAT variables plus the shared reference) before the private clause helpers. In the simple complete pair table, pass from distance to correlation $1-2d$. The skew matrix for this order, up to an arbitrary common real factor, is
```math
 K=\begin{pmatrix}0&A\\-A^\mathsf T&0\end{pmatrix}.
```
In a column for an old OR with signed spins $a,b,c$, the public vector of correlations is $(-a-b+c+r)/2$ in the signed coordinate basis. The unmentioned entries vanish. Ordering the public sites arbitrarily inside the first group and the helpers arbitrarily inside the second is permitted. Squaring the amplitudes makes this prescription a genuine efficient sampler on any formula. [Canonical pair table](planar-pair-consistency.md#a-zero-loss-table-on-the-unchanged-compiler)

Its marginal on the public sites can lose all information about the old word. Before the Walsh measurement in the sampling formula, the normalized real vector has occupation-basis coefficients proportional to $`\mathop{\mathrm{Pf}}\nolimits(K_{I\cup J})`$, where $I$ is public and $J$ private. This coefficient vanishes unless $`|I|=|J|=k`$, in which case it equals $`(-1)^{k(k-1)/2}\det A_{I,J}`$. Summing out the helper coordinates gives the public density matrix in this basis:
```math
 (\rho_{\rm pub})_{I,I'}=
 \begin{cases}
  \det\big((AA^\mathsf T)_{I,I'}\big)/\det(I+K),& |I|=|I'|,\\[0pt]
  0,&\text{otherwise}.
 \end{cases}
```
The rectangular minor identity is Cauchy–Binet. Measuring all sites in the Walsh basis samples $`Q_K`$, and the public marginal is the Walsh measurement of this matrix. If a selected set of public rows is orthogonal to all other rows, including each other, the displayed minors vanish whenever membership of a selected site differs between $I$ and $I'$. Summing the remaining outcomes leaves a diagonal density on those sites. Their measured bits are therefore jointly fair independent. Marginalizing over privately measured helpers here allows them to have been read. An algorithm using their values to rewrite old bits would produce a different law.

For a complete bounded-occurrence signed NAE source on $m$ triples, replace each source triple by the eight old OR clauses below, then apply the two-NAE reduction. First print the ordinary clause with the source's three signs and its full literal complement with the same ordering. Their minimum and actual combined loss at the old bits is the original NAE loss. Let $`b_i,b_j,b_k\in\{\pm1\}`$ be the three nonzero public coefficients in the column of the first OR, omitting the common scale $1/2$ and omitting the reference. The second OR negates all three. For each of the three unordered pairs $i,j$, take a fresh site $p$. Print two ORs ordered $(i,j,p)$, with the third literal positive in both. Choose the old literals of the first so that their two public column coefficients $`d_i,d_j`$ have $`d_i d_j=-b_i b_j`$, and negate both old literals in the second OR. Both padding clauses pass whenever $p$ is true. Every old source word can thus extend with its original loss, and no extension can lower that loss.

In $`AA^\mathsf T`$, the two original columns contribute $`2b_i b_j`$ to the old–old pair, before the common scale. The associated two added columns exactly cancel it. The old–padding and old–reference entries cancel within each column pair as well. This holds separately for each source triple, even when other triples use the same sites. All distinguished old rows are now orthogonal as required. Original occurrence grows by only a fixed factor. Arbitrary separate scalings on public rows and a common column scaling within each eight-clause block preserve these cancellations, including zero scalings. This gives **exactly uniform original NAE spins on every output and at every such scale** for the indicated public-first canonical ansatz. The complete reduction retains its old raw NO budget $g m$; auxiliary minimization cannot change a failed original triple. Even choosing a common complement leaves NAE loss invariant. Uniform old spins have mean loss $m/4$. At fixed maximum occurrence $D$, bounded differences gives probability at most $`\exp[-2(1/4-g)^2m/(3D)]`$ of beating that budget for $`g<1/4`$, including on every YES. This failure affects a positive law with exact normalization and position-dependent signed entries. It survives optimization of every private site while keeping the measured old bits. The padding can be recognized and removed; the theorem tests using the matrix of the printed instance. Interleaving public and private sites or rescaling individual columns outside these groups changes the construction. The following results quantify the effect of extra pair interactions.

## A dense low-rank correction still leaves exponentially small success

The preceding control also tests *arbitrarily strong, source-dependent* modifications to the public–helper interaction matrix. For any real rectangular $A$, put $`G=AA^\mathsf T`$. Its public occupation state is
```math
                  \rho_G=\Gamma(G)/\det(I+G),
       \qquad \Gamma(G)=\bigoplus_{k=0}^{n_{\rm pub}}\bigwedge^k G .
```
The entries of each exterior block are precisely the minors above, and $`\det(I+K)=\det(I+G)`$. Take any strictly positive diagonal $`D_0`$ whose occupation probabilities $`d_i/(1+d_i)`$ lie in $`[\epsilon,1-\epsilon]`$. With $`r=\mathop{\mathrm{rank}}\nolimits(G-D_0)`$, one has the operator bound
```math
                             \rho_G\ \preceq\ \epsilon^{-r}\rho_{D_0}.
```
In particular the probability of **any** event on the public Walsh measurement is at most $`\epsilon^{-r}`$ times its uniform probability. The strength and condition number of $G$ do not enter this bound.

For the proof let $`M=D_0^{-1/2} G D_0^{-1/2}`$, equal to identity off an $r$-dimensional space with orthonormal basis $U$ of eigenvectors and eigenvalues $`\theta_j\ge0`$. The largest eigenvalue of $`\Gamma(M)`$ is $`L=\prod_j\max(1,\theta_j)`$. Exterior powers preserve products and transpose, giving $`\Gamma(G)\preceq L\Gamma(D_0)`$. Set $`C=U^\mathsf T D_0(I+D_0)^{-1}U`$, so $`\epsilon I\preceq C\preceq(1-\epsilon)I`$. The matrix determinant lemma gives
```math
 \det(I+G)/\det(I+D_0)
       =\det(I-C+\mathop{\mathrm{diag}}\nolimits(\theta)C)
       =\sum_{T\subseteq[r]} p_T\prod_{j\in T}\theta_j .
```
Here $`p_T=\det(I-C)\det([C(I-C)^{-1}]_{T,T})`$ by principal-minor expansion. They are diagonal entries of the positive matrix $`\det(I-C)\Gamma(C(I-C)^{-1})`$. Its eigenvalues are products of one of $`c_j,1-c_j`$ for each eigenvalue $`c_j`$ of $C$, hence every $`p_T\ge\epsilon^r`$. The term that takes all $`\theta_j>1`$ alone gives the lower bound $`\epsilon^r L`$ for the determinant ratio. This proves the normalized operator inequality, including singular $G$.

In the eight-OR construction with the fixed nonzero canonical scale, all rows except the reference have positive squared norm bounded above and below by constants depending only on the occurrence bound and scale. They are mutually orthogonal: padding sites belong to disjoint column pairs. Take $`D_0`$ equal to these diagonal entries and put one at the reference. Only the reference row and column of $`AA^\mathsf T-D_0`$ can be nonzero, so its rank is at most two. For **any** public–helper matrix perturbation $E$ of rank $k$, the change in the Gram has rank at most $2k$, since it equals $`E(A+E)^\mathsf T+AE^\mathsf T`$. The perturbed Gram thus has $`r\le 2k+2`$. Additional helper columns are allowed by zero-extending $A$. The public-first squared-Pfaffian proposal using $A+E$ can beat the old raw threshold with probability at most
```math
 \epsilon^{-(2k+2)}
 \exp\!\left[-\frac{2(1/4-g)^2m}{3D}\right].
```
Here $D$ is the original signed NAE occurrence bound. Inverse-polynomial success on this full family requires a linear-rank public–helper change at fixed canonical scale, even allowing the modification to depend on every original clause. The next result also treats added within-public and within-helper terms. A witness-dependent dense kernel remains capable of perfect recovery as above.

## Arbitrary scales and full skew perturbations

There is a stronger *word-event* bound without an occupation floor. It also permits low-rank perturbations on **any pairs of sites**. The public-before-private order is kept. First, in the rectangular case, if $`G-D_0`$ has rank $r$ for any diagonal $`D_0`$, a minor $`G_{I,J}`$ with $`|I\setminus J|>r`$ vanishes: those rows receive no diagonal contribution. The reduced occupancy matrix is therefore zero between indices at Hamming distance exceeding $2r$. Equivalently its Walsh measurement has vanishing spin-product moments of order greater than $2r$.

For the full real skew case the Pfaffian coefficients themselves form the occupation vector of
```math
 \exp\!\left(\sum_{i\lt j}K_{ij}c_i^\dagger c_j^\dagger\right)|0\rangle
```
before normalization, by expanding in the anticommuting creation operators. For this fermionic Gaussian state the expectation of an even product of distinct Majorana operators is a Pfaffian of their covariance entries, up to the fixed phase associated to their number. Odd expectations vanish. With $`u_i=Z_{\lt i}X_i,\ v_i=Z_{\lt i}Y_i`$, the real cross covariance $`-i\langle u_i v_j\rangle`$ is the orthogonal matrix $`O(K)=(I+K)(I-K)^{-1}`$; all off-diagonal same-type entries vanish. To see the Cayley formula directly, orthogonally reduce real $K$ to two-dimensional skew blocks and zeros, changing both Majorana lists by the same orthogonal transformation. One block with upper entry $k$ has normalized vector proportional to $`|00\rangle+k|11\rangle`$. Its cross matrix has diagonal $(1-k^2)/(1+k^2)$ and upper/lower entries $`\pm2k/(1+k^2)`$, giving the claimed Cayley transform; tensor products of the even blocks give the general formula. [Bravyi, fermionic Gaussian states and Wick contractions](https://arxiv.org/abs/quant-ph/0404180)

At bipartite $K$ the public cross block of $O(K)$ is $`2(I+G)^{-1}-I`$. For **all** the permitted block and row scalings in the padded construction, $G$ differs from its diagonal by rank at most two, because off-diagonal entries are supported on the reference row and column. The public cross block is thus within rank two of a diagonal, with no bound on the scales and with zeros allowed. For any real skew update $F$, $O(K+F)-O(K)$ has rank at most $`\mathop{\mathrm{rank}}\nolimits F`$ by the inverse-difference identity applied to $`2(I-K)^{-1}-I`$. The full covariance on the two public Majorana lists consequently differs from a matrix containing only independent within-site $`u_i,v_i`$ blocks by rank at most $`d=2\mathop{\mathrm{rank}}\nolimits F+4`$.

For a subset $S$ of public output spins their moment is $`\langle\prod_{i\in S}X_i\rangle`$. In the specified order the Jordan–Wigner strings use only public modes. Since $`Z_i=-iu_i v_i`$, the product uses exactly one Majorana at each site of $S$ and either zero or two elsewhere. The within-site comparison matrix restricted to those Majoranas has at least $`|S|`$ zero rows. When $`|S|>d`$ even, the perturbed restriction is still singular and its Pfaffian is zero. Thus the density relative to fair public bits, or its marginal on just the distinguished old sites, is a **nonnegative Boolean polynomial of degree at most $`d`$**.

For completeness, any nonnegative Boolean density $f$ of degree at most $d$, normalized to fair mean one, satisfies $`\|f\|_2\le3^d`$. The elementary fourth-moment inequality $`\|f\|_4^2\le3^d\|f\|_2^2`$ follows inductively by writing $f=g+s h$: expansion and Cauchy–Schwarz give $`\|f\|_4^2\le\|g\|_4^2+3\|h\|_4^2`$, with $`\deg h\le d-1`$. Interpolate $`\|f\|_2\le\|f\|_1^{1/3}\|f\|_4^{2/3}`$. Hence any event of uniform probability $p$ has perturbed probability at most $`3^d\sqrt p`$. On the eight-OR image the below-budget event has $`p\le e^{-cm}`$ as above. Even with arbitrary original row/block scalings and arbitrary full skew updates, inverse-polynomial success requires $`\mathop{\mathrm{rank}}\nolimits F=\Omega(m)`$. This tests rank in the original public-first representation. The constants do not restrict the magnitude of the proposed coefficients or require the updates to respect its two blocks.
