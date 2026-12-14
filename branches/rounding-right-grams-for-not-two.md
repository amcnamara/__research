# Rounding a right-site Gram on the signed Not-2 verifier

Write a literal triple in the [annotated verifier](prescribed-exceptions-in-near-parity-sat.md) as $`(t_e a_i,\epsilon_e b_j,\eta_e b_k)`$. The edge joins distinct right sites $j,k$, has left-site color $i$, right sign $`\sigma_e=\epsilon_e\eta_e`$, and parity target $`s_e=-t_e\sigma_e`$. Edges carry their printed weights. When $`t_ea_i=-1`$, passing Not-2 requires $`\sigma_e b_jb_k=1`$. Give each right site a real unit vector $`v_j`$. Form, for each color and pole,
```math
 D_{i,t}=\mathop{\mathrm{span}}\nolimits\{v_j-\sigma_e v_k:i(e)=i,\ t_e=t\}.
```
Require $`D_{i,+}\perp D_{i,-}`$. These are polynomially many linear equations on the positive semidefinite right Gram, with diagonal one. Every satisfying word gives a rank-one feasible Gram because all differences on its active pole vanish. A sufficiently low-rank Gram gives a deterministic native word decoder. Unrestricted feasibility holds on every input of a specified hard reduction, including every NO.

## Why feasibility gives approximate transport

For a feasible Gram choose an orthogonal reflection $`S_i`$ with eigenvalue $t$ on $`D_{i,t}`$; extend arbitrarily by signs on their common orthogonal complement. For either orientation of an edge, the residual satisfies
```math
 \|S_i v_j-s_e v_k\|^2
     =2t_e\langle S_i v_j,v_j\rangle+2\sigma_e\langle v_j,v_k\rangle. \qquad (1)
```
Indeed $`S_i(v_j-\sigma_e v_k)=t_e(v_j-\sigma_e v_k)`$ and $`S_i`$ is self-adjoint. The residual norm agrees after exchanging $j,k$.

Let $`\beta`$ bound the largest reset parameter and $`\varepsilon`$ the total variation between the ideal verifier and the printed block distribution. Under the ideal distribution the folded left index, its polarity, and the folded first right index have equal mass at both left polarities conditional on the two indices. The pre-reset pair $(x,y)$ is jointly invariant under $`(x,y)\mapsto(-x,-y)`$ and a reset replaces the chosen $`y_j`$ by $`x_{\pi j}`$, respecting this symmetry. The same marginal statement holds for $(x,z)$ because pre-reset $z$ is uniform independent of $x$, followed by the same reset. Hence the first term on the right of (1) has absolute mean at most $`4\varepsilon`$ after printing, for arbitrary $`S_i,v_j`$.

For every right sign word, the absolute mean of $`\sigma_e b_jb_k`$ is at most $`\beta+2\varepsilon`$. This follows from the ideal folded right-pair estimate and total variation. Let $J$ be the symmetric signed right adjacency for this mean, with diagonal zero after trimming. Its bipartite sign norm is at most twice the maximum absolute quadratic sign objective, by polarization and independent completion of zeros. The real Grothendieck bound $`K_G<2`$ therefore gives $`|\mathbb E_e\sigma_e\langle v_j,v_k\rangle|\le 4(\beta+2\varepsilon)`$. As a result,
```math
       \xi=\mathbb E_e\|S_i v_j-s_e v_k\|^2\le8\beta+20\varepsilon. \qquad (2)
```
The same argument adds at most $`2\mathbb E_e\|(S_i-t_e I)(v_j-\sigma_e v_k)\|`$ to the bound if approximate reflections are supplied. [Håstad, Lemma 4.6 and the reset distribution](https://people.kth.se/~johanh/sicompnottwo.pdf) · [Native polarization and Grothendieck bound](predicting-one-side-of-hard-parities.md)

## Extracting a scalar word

Suppose right unit vectors in dimension $d$ admit these reflections with mean squared residual at most $`\xi`$. They may also be used on other signed two-right-site inputs satisfying that residual bound. Draw independent uniform unit directions $g,h$. Form right row signs $`\mathop{\mathrm{sign}}\nolimits\langle g,v_j\rangle`$ and column signs $`\mathop{\mathrm{sign}}\nolimits\langle h,v_j\rangle`$. Symmetrize the edge orientation and choose each left sign to maximize the resulting bilinear score. This algorithm uses only the right vectors and signed edges.

For analysis, compare with $`a_i=\mathop{\mathrm{sign}}\nolimits\langle g,S_i h\rangle`$. For one oriented edge set $`u=S_iv_j`$, $`b=s_ev_k`$, and $`\rho=\langle u,b\rangle`$. The hyperplane signs of two unit vectors at angle $`\theta`$ differ with probability $`\theta/\pi`$. Thus after averaging over $g$ this edge contributes $`(2/\pi)\arcsin(\langle h,u\rangle)\mathop{\mathrm{sign}}\nolimits\langle h,b\rangle`$. Write $`\gamma_d=\mathbb E_h|\langle h,b\rangle|`$. Its linear term inside the $`(2/\pi)`$ factor averages to $`\gamma_d\rho`$ by rotational symmetry.

The remainder $`R(z)=\arcsin z-z`$ is odd and nondecreasing and satisfies $`|R(z)|\le(\pi/2-1)|z|`$. If $`\rho\ge0`$, the conditional law of $`\langle h,u\rangle`$ given $`w=\langle h,b\rangle`$ is symmetric about $`\rho w`$. Thus the signed remainder has nonnegative conditional mean. For $`\rho<0`$ its mean is at least $`-(\pi/2-1)\gamma_d`$. For $d=1$ the same conclusions follow directly at $`\rho=\pm1`$. On the edge average, $`\mathbb E\rho=1-\xi/2`$ and $`\Pr[\rho<0]\le\xi/2`$. Both edge orientations have the same $`\rho`$. Therefore some pair of directions gives a bilinear score of at least
```math
                 (2/\pi)\gamma_d(1-\pi\xi/4). \qquad (3)
```
For its chosen left signs, polarize the two right sign words $y,z$ into $(y+z)/2$ and $(y-z)/2$. Their quadratic scores differ by the bilinear score. Complete the zeros by conditional expectation for the appropriate objective sign, using the zero diagonal. Orient the left signs by a global flip if needed. The resulting raw word has parity correlation at least half of (3). Strictly above $`16\alpha`$ it has raw loss below the NO threshold.

For rational rank-$`d`$ Gram data at fixed $d$, enumerate both sign patterns deterministically. Choose $d$ independent Gram columns; their right-site coordinate rows differ from the underlying vectors by an invertible change of coordinates, preserving the set of open hyperplane cells. Incrementally extend each realizable sign prefix in both ways, testing its strict inequalities by linear programming with right-hand sides scaled to one. There are $O(n^d)$ cells at fixed $d$; boundaries have spherical measure zero. For a general dimension, random directions also give a verified word with probability at least the additive slack of (3) above $`32\alpha`$. For an explicit range, take $`0<\alpha\le10^{-3}`$, $`\beta,\varepsilon\le\alpha^2`$ and $`d\le(100\alpha)^{-2}`$. The second and fourth moments of a unit sphere coordinate give $`\gamma_d\ge1/\sqrt{3d}`$ by Hölder, so (3) exceeds $`32\alpha`$. The reduction permits these reset and printing tolerances. Every genuine NO at this setting excludes such a low-rank feasible Gram.

## Why the unrestricted right-site SDP passes hard NO inputs

Fix a dictionary on the basic right questions, extend it componentwise over the shared questions, and let $`g_R`$ denote the resulting dictator at each extended right question $R$. Give each such $R$ its own orthogonal unit axis $`w_R`$ and label its folded site $`[y]`$ by $`g_R(y_0)w_R`$, where $`y_0`$ is the recorded representative. For an incident extended left question $Q$, suppose that the extended right dictator projects to one well-defined left coordinate $`\ell_{Q,R}`$. On a canonical query $`x_0`$ at $Q$ put $`a_{i,R}=(x_0)_{\ell_{Q,R}}`$. Whenever $`t_ea_{i,R}=-1`$, the right product is $+1$ under the test, with or without a reset. Thus its signed vector difference vanishes. All nonzero differences from the same $R$ at the same left color lie on just one pole. Distinct $R$ have orthogonal axes, proving feasibility for both YES and NO. Deleting or reweighting tests preserves every required orthogonality.

One can ensure the well-defined projection property on a complete reduction. Take the [proper signed NAE gap](two-plane-projection-choice.md), ask for a variable bit on the left and a satisfying pattern on a clause on the right, and project to the local bit corrected for its literal sign. Each projection is exactly three-to-one, one per incident pair. Each violated NAE under the left labels costs at least one of its three incidence checks, so a gap $g$ gives soundness at most $1-g/3$ and perfect completeness holds. Fixed parallel repetition gives arbitrarily small constant soundness and retains one product map per incident tuple pair. Apply Håstad's smooth extension and inner verifier to that basic game. For each fixed extended pair the shared questions retain their componentwise dictionary labels, and the distinguished basic right question name is determined by removing the shared multiset from the right tuple. Any ambiguity between occurrences of the same name gives the same dictionary answer. This proves the claimed same-image obstruction. The original bounded occurrences and fixed repetition and extension parameters bound the question degrees by constants depending on the verifier. [Håstad, Lemma 3.1 and Section 3](https://people.kth.se/~johanh/sicompnottwo.pdf)

Within the family $`v_{[y]}=g_R(y_0)w_R`$ one can use fewer axes. Join right questions $R,R'$ in a conflict graph if their projected answers differ at any common left question $Q$. Orthogonal axes on every conflict suffice by the preceding proof. They are necessary as well if every positive-probability proper inner test is retained, which the discretization can ensure. Choose $x$ with opposite signs at the two differing left coordinates. On $R$ take $x$ or $-x$ so its dictator sees projected $+1$; on $R'$ take the opposite. In the no-reset event each right product is $-1$, producing nonzero differences in the two directions $`w_R,w_{R'}`$ on opposite poles of the same folded left site. Both tests have distinct folded right sites because $x$ has both signs and the projection is surjective. Thus the minimum Gram rank within this family is the minimum dimension of a unit-vector orthogonal representation of the conflict graph. Greedy coloring gives a public construction in at most one more than its maximum degree, a verifier-dependent constant on the bounded-degree realization. The NO rank bound constrains the size of that constant. Finding a right Gram crossing (3) on every YES remains open.

## Right covariance in place of exact rank

Let $P$ project onto any $r$-dimensional subspace and define the endpoint tail $`\tau=\mathbb E_j\|(I-P)v_j\|^2`$, drawing $j$ from a uniformly oriented edge. The top $r$ eigenvectors of the endpoint covariance minimize $`\tau`$. Write $`u_j=Pv_j/\|Pv_j\|`$, choosing an arbitrary unit vector in the subspace for zero projections. Then $`\|u_j-v_j\|^2=2(1-\|Pv_j\|)\le2\|(I-P)v_j\|^2`$. For every color the compression $`A_i=P S_i P`$ on the retained space is a self-adjoint contraction. On two copies of that space use the involution
```math
      \widetilde S_i=
      \begin{pmatrix}A_i&(I-A_i^2)^{1/2}\\[0pt]
                      (I-A_i^2)^{1/2}&-A_i\end{pmatrix}.
```
The two blocks commute and their squares sum to the identity. The new right site is $`(u_j,0)`$. Its edge energy is **exactly** $`\|S_i u_j-s_e u_k\|^2`$ computed in the original ambient space: both squared norms equal $`2-2s_e\langle u_k,A_i u_j\rangle`$. The lower block restores the norm lost under compression. Minkowski's inequality over oriented edges gives new mean squared energy at most
```math
                   \xi'=(\sqrt\xi+2\sqrt{2\tau})^2.
```
Apply (3) with $`2r,\xi'`$ to obtain the same deterministic word criterion at fixed $r$. The cut signs along the embedded right sites are just signs of linear functionals on their $r$ retained coordinates.

There is also a decision test that pays only for the mean captured length $`m_P=\mathbb E_j\|Pv_j\|`$, which can exceed $`1-\tau`$. For each unit direction $h$ of the retained space form the right **column** word $`z_k=\mathop{\mathrm{sign}}\nolimits\langle h,v_k\rangle`$, setting a zero to $+1$. On the uniformly oriented edges compute the bipartite SDP
```math
            B_z=\max_{\|\ell_i\|=\|w_j\|=1}
                      \mathbb E_{e=(i,j,k)}s_e z_k\langle\ell_i,w_j\rangle.
```
Here $i$ ranges over left sites while $j$ ranges over right sites. Use the feasible comparison vectors $`\ell_i=S_i h`$, $`w_j=v_j`$. For uniform $h$ in the retained subspace, $`\mathbb E_h h\mathop{\mathrm{sign}}\nolimits\langle h,v_k\rangle=\gamma_r Pv_k/\|Pv_k\|`$ when the projection is nonzero and zero otherwise. Consequently
```math
                   \mathbb E_h B_z\ \ge\ \gamma_r(m_P-\sqrt\xi). \qquad (4)
```
Indeed the inner product with $`s_eS_i v_j`$ differs from the one with $`v_k`$ by at most the edge residual norm, before multiplying by $`\gamma_r`$. The bound works even if many sites have zero projection. On a NO, for all left and row sign words the symmetrized bilinear with fixed column word $z$ has magnitude at most $`32\alpha`$ by polarization. Grothendieck gives $`B_z<64\alpha`$ whenever the sign optimum is positive, and zero otherwise. A lower bound in (4) above $`64\alpha`$ with inverse-polynomial slack therefore yields deterministic decision for fixed $r$ by enumerating the column cut cells. At least $`72\alpha`$ suffices for randomized verified word extraction using the native margin, Grothendieck rounding and polarization. [Rounding constants](predicting-one-side-of-hard-parities.md)

A two-cut version gives a direct probabilistic word guarantee. Draw $h$ in the retained space, $g$ in the full space, use their column and row words, and optimize the left signs. Comparing as before with $`\mathop{\mathrm{sign}}\nolimits\langle g,S_i h\rangle`$ gives bilinear mean at least $`(2/\pi)\gamma_r(m_P-(\pi/2)\sqrt\xi)`$. For $`w=\langle h,s_e v_k\rangle`$ and $`z=\langle h,S_i v_j\rangle`$ use $`\arcsin(z)\mathop{\mathrm{sign}}\nolimits(w)\ge|w|-(\pi/2)|w-z|`$. This follows separately for matching and opposite signs and holds also at zero. Average the absolute projections and use Cauchy–Schwarz for the edge residual. A margin above $`32\alpha`$ gives a verified word with at least that margin as success probability per trial.

The arrangement claims use supplied exact coordinates with polynomial-bit linear comparison, for example a rational subspace in a rational factorization. Two-sided truncation only needs the sign patterns of the unnormalized projected vectors at nonzero sites; for zero sites choose one public direction. Alternatively, normalized coordinate vectors approximating the true unit directions to distance $`\zeta`$ can be used with slack. In the two-sided theorem the transported root-mean-square residual increases by at most $`2\zeta`$ when both endpoints are perturbed by that much. In the one-sided SDP test an error $`\zeta`$ in each nonzero normalized column direction changes its sign on at most $`2\arcsin(\zeta/2)/\pi`$ of uniform directions. The bounded comparison objective changes by at most twice this probability on average. These statements do not require a spectral gap when the retained subspace and vectors are supplied.

The [finite checker](../experiments/rounding_right_grams_for_not_two.py) tests the source marginal symmetry, the right-table construction and its conflicts, residual transport, two-direction polarization, the reflection dilation and one-sided projection scores.
