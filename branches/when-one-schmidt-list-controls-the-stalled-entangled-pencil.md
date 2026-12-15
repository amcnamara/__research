# When one Schmidt list controls the stalled entangled pencil

Even though the [separate square tests stop](where-the-two-square-tests-stop-on-entangled-pencils.md#opposite-minimal-indices) on this support and every one of its tensor powers, one fairly concentrated shared resource suffices for a uniform continuity bound. The other shared resource can have arbitrary finite rank and spectrum.

Fix a density $`\rho`$ with full support on the two-dimensional space of kets with coefficient matrices
```math
 P(x)=\begin{pmatrix}x_1&x^{\mathsf T}\\x&0\end{pmatrix},
                     \qquad x\in\mathbb C^2.
```
Keep the [moving wire problem](when-moving-a-wire-preserves-agreement-on-independent-memories.md). The two sites receive $n$ copies, the shared pure resource is independent of those copies, and all local work stays in the output. In placement $W$ the first site produces the register of dimension $m$. In placement $Y$ the second does. Write $`\eta,\omega`$ for the respective lists of squared Schmidt coefficients, $`a,b`$ for the two physical marginals and
```math
 e=\|(W-Y)\sqrt{\rho^{\otimes n}}\|_2,\qquad
 d=\|(W-Y)\sqrt{(a\otimes b)^{\otimes n}}\|_2^2 .
```
Here the matrix norm is Hilbert–Schmidt. Thus $e$ is a vector error on the true purification and $d$ a squared error on independent inputs.

**Result.** For fixed $m$, in particular for a qubit, there are constants $`C,c\gt0`$ depending only on $`\rho,m`$ such that
```math
 \boxed{\quad d\le C\,\Delta^c,\qquad
 \Delta=\min_{\xi\in\{\eta,\omega\}}\ \sum_r\min(\xi_r,e^2) .\quad} \qquad (1)
```
This quantity minimizes the discarded probability plus $`e^2`$ times the number of retained weights. Thus if either list has a head of size $R$ with vanishing tail and $`R e^2\to0`$, then $`d\to0`$ uniformly in the number of copies. The two placements need not share the same list, and there is no lower bound on an individual positive weight. Formula (1) leaves open two very diffuse lists. A coherent choice of position below explains why the sum of squares of the position probabilities alone cannot control the new loss term.

## Why change the test

Grant the [joint finite witness (2)](when-moving-a-wire-preserves-agreement-on-independent-memories.md#a-finite-witness-for-the-estimate) and the [weighted position calculation (4)](how-many-independent-copies-change-a-moving-wire.md#summing-the-one-copy-test). Those estimates alone lose a factor growing with the number of active positions. We use them only on a weighted sum of low-degree terms. We keep both original resource weights in the [open contractions](a-fixed-quantum-wire-over-many-separable-memories.md#which-prior-appears-in-each-sum).

The comparison with noisy noninteractive simulation is sensitive to the marginal. [Beigi v5, Example 7 and Theorem 9](https://arxiv.org/pdf/1210.1689v5#page=9) allows unit complex correlation with non-Hermitian maximizers. Its necessary condition does not exclude that case here. [Dong, Jiang, Qin, Yao and Zhou, preprint v2, Theorem 1.1](https://arxiv.org/pdf/2609.39318v2#page=4) concerns two-qubit sources with maximally mixed marginals and a game value. The physical marginals here are qutrits and nontracial. In looking at low influences and matrix hypercontractivity, [Montanaro and Osborne v5, Corollary 51](https://arxiv.org/pdf/0810.2435v5#page=28) suggested the fourth moment step. Its low-degree estimate is for Hermitian qubit operators with normalized trace. Below we need rectangular blocks with a marginal on one end, sometimes multiplied in the opposite order. We prove the required inequality directly. No priority or game simulation claim is intended.

For the present pencil the paired actions are
```math
 X=\begin{pmatrix}\alpha&w^{\mathsf T}\\0&\beta I_2\end{pmatrix},
 \qquad
 X'=\begin{pmatrix}\beta&w^{\mathsf T}+(\alpha-\beta)(1,0)\\0&\alpha I_2\end{pmatrix}.
```
Write $`\mathcal M`$ for the space of pairs, identified using the column inner product $`\mathrm{Tr}(aX^\dagger Z)`$, equal to its mate on the other side. With $`H=\mathrm{diag}(-1,1/2,1/2)`$, the form $`\mathrm{Tr}(HX^\dagger X)`$ is indefinite. Adding the corresponding form for $`X'`$ cancels the diagonal difference, giving
```math
 \tfrac12\left(\|w\|^2+\|w+(\alpha-\beta)(1,0)^{\mathsf T}\|^2\right).
```
Also the two linear traces sum to zero. This verifies the joint witness up to a positive state-dependent scaling. The subspaces of pairs diagonal on the first side and diagonal on the second intersect just in the scalars. If $`P,Q`$ are the column-orthogonal projections onto their respective complements inside $`\mathcal M`$, then $`P+Q\ge g I`$ on the centered paired space for some $`g\gt0`$. Each side has a nontrivial diagonal projection, so the separate one-sided test is unavailable.

## Paying for site probabilities in square sum

Use the [paired expansions and two norms](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#two-correlation-norms). The contraction $T$ takes the first physical system and resource index $r$ to the first physical system, wire $h$ and index $s$. The contraction $U$ uses the second physical system and reverses the indices. Use local column singular bases starting with identity, then the remaining matched pairs, then the unmatched directions. For each tensor word $z$ write the two weighted coefficient arrays in common index order $`h,s,r`$ as
```math
                 f_z=\sqrt{\eta_r}\,t_z,\qquad b_z=\sqrt{\omega_s}\,u_z .
```
Let $`S(z)`$ be the set of nonidentity positions. Let $`\lambda_z`$ be the product singular value and $`z_S`$ the sum of $`\lambda_z\langle f_z,b_z\rangle`$ on support $S$. The two column defects and the nonnegative costs
```math
          \|f_z\|^2+\|b_z\|^2-2\lambda_z\Re\langle f_z,b_z\rangle
```
sum to $`e^2`$. Off the matched words the squared mass is $`O_\rho(e^2)`$ by the fixed singular gap. In particular $`\sum_z\|f_z-b_z\|^2\le C e^2`$.

The [geometric correlation endpoint](how-many-independent-copies-change-a-moving-wire.md#where-common-randomness-differs) applies since there is no common bit. Here is also a direct check for this particular pencil. Take centered $`X,Y`$ of unit geometric norm, meaning $`\|a^{1/4}Xa^{1/4}\|_2=\|b^{1/4}Yb^{1/4}\|_2=1`$. Define
```math
 X(z)=a^zXa^{-z},\qquad Y(z)=b^zYb^{-z},\qquad
 F(z)=\mathrm{Tr}\big(\rho(X(\bar z)^\dagger\otimes Y(z))\big).
```
The finite matrix powers make $F$ holomorphic and bounded on $`|\Re z|\le1/4`$. Both marginal supports are full since the columns of $`P(1,0)`$ and $`P(0,1)`$ together span the local space and the matrices are symmetric. At the right boundary both matrices have unit column norm and at the left boundary both have unit row norm. Cauchy and the three-lines theorem give $`|F(0)|\le1`$.

If equality held, adjust a constant phase. The maximum principle would give $`F(z)=1`$ throughout. Right-boundary equality in Cauchy makes $`X(\bar z)`$ and $`Y(z)`$ matched there. Left-boundary equality makes their adjoints matched there, by using the vectors $`(X(\bar z)^\dagger\otimes I)\sqrt\rho`$ and $`(I\otimes Y(z)^\dagger)\sqrt\rho`$. Apply the identity theorem to each **local** subspace condition separately. Indeed the sets of $`\bar z`$ on the two boundaries are vertical lines and both local algebras and their adjoints are complex linear subspaces. Thus each analytic matrix family takes values everywhere in its own local algebra and its adjoint algebra. Here these intersections consist of diagonals of the form $`\mathrm{diag}(u,v,v)`$. Each family is constant since similarity fixes the spectrum and the entries vary continuously. The right-boundary pair would then be diagonal on both sides, hence scalar, contradicting centered unit norm.

Compactness now gives $`0\lt\nu\lt1`$ bounding the centered geometric correlation. On tensor products the pairing on a given centered support has norm at most $`\nu`$ to its size by tensoring the one-site matrix of the form in geometric orthonormal bases. The [full overlap estimate (3)](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#two-correlation-norms) gives
```math
 \sum_S\nu^{-|S|}|z_S|\le\sqrt m,\qquad
 \sum_{|S(z)|\gt K}(\|f_z\|^2+\|b_z\|^2)
              \le e^2+2\sqrt m\,\nu^{K+1}.                 \qquad (2)
```
Constants denoted by $C$ may increase and depend only on the fixed state and wire.

For nonnegative nonincreasing weights $`p_l\le1`$, put $`D_p=\sup_{l\ge1}l p_l`$ and form
```math
 I_j(p)=\sum_{z:j\in S(z)}p_{|S(z)|}(\|f_z\|^2+\|b_z\|^2).
```
We will use
```math
                   \sum_j I_j(p)^2\le C(1+D_p)e^2. \qquad (3)
```
Indeed use the joint matched projection of the two arrays, averaging the matched coefficients and removing the rest. The total squared perturbation is at most $`C e^2`$. For any nonnegative $`w_j`$, apply the joint witness at the **same position** $j$ on both projected arrays, keeping all other letters paired. Its weighted sum bounds the weighted mass of every nonidentity position on those arrays. Consequently
```math
 \sum_j w_j I_j(p)
 \le C\left(e\|w\|_2+e^2\|w\|_1\right).
```
To see the error terms, the projected mass can be used with $`p_l=1`$ since it is nonnegative. Replacing the arrays in the squared norms costs a factor two and $`O(\|w\|_1 e^2)`$. The label observable on the first side is a sum with weights $`w_j`$ of copies of $`(a^{-1/2}Ha^{-1/2})^{\mathsf T}`$. Its operator norm costs $`C\|w\|_1`$, and its norm on the actual stack costs $`C\|w\|_2`$ by contractivity and zero marginal mean. The latter pays the linear cross term. The former pays the quadratic error and the column defect. The same bounds hold for the second side. These are the estimates preceding [the active-site bound](how-many-independent-copies-change-a-moving-wire.md#summing-the-one-copy-test), here counting all positions. Now take $`w_j=I_j(p)`$. Its one-norm is at most $`2D_p`$, proving (3) by completing the square.

## A fourth moment on the untouched sites

For a tensor product marginal $`\sigma=a^{\otimes l}`$, use a single-site column-orthonormal basis beginning with identity. For $`B=\sum_z b_z X_z`$ on these sites, with scalar coefficients in that basis, there is $`D\ge1`$ depending only on $a$ such that
```math
 \sqrt{\mathrm{Tr}\,\sigma(B^\dagger B)^2}
             \le \sum_z D^{|S(z)|}|b_z|^2 .                \qquad (4)
```
Expand the trace into four words. Any site occurring in exactly one support kills the term by centering. Each other term is bounded in absolute value by the product of the four absolute coefficients times $M$ to the sum of their degrees, with $`M=\lambda_{\min}(a)^{-1/2}`$ bounding the operator norms of the letters. Group the absolute coefficients into $`c_S=M^{|S|}\sum_{S(z)=S}|b_z|`$.

Take independent scalar variables $`\xi_j`$ equal to $`2,-1/2`$ with probabilities $`1/5,4/5`$. Their first four moments are $`0,1,3/2,13/4`$. Thus $`\mathbb E(\sum_S c_S\prod_{j\in S}\xi_j)^4`$ dominates the expansion. The elementary inequality
```math
                  \mathbb E(A+\xi B)^4\le(A^2+5B^2)^2
```
for real scalars, followed by the triangle inequality in $`L^2`$ on the other variables, bounds the square root of this fourth moment by $`\sum_S 5^{|S|}c_S^2`$ by induction. Cauchy within each support gives (4) with $`D=40 M^2`$. For a rectangular stack of blocks $B$ with the same input, add the bounds over its output rows by the triangle inequality in the column norm on $`B^\dagger B`$. The row count costs nothing extra.

Write $`\mathcal D_\theta`$ for multiplying the coefficient of degree $l$ by $`\theta^l`$, acting only on these physical sites. This is a tensor product of $`\theta\,\mathrm{id}+(1-\theta)\mathrm{Tr}(a\,\cdot\,)I`$. It is unital completely positive, including when matrix indices are left untouched. Fix $`0\lt\theta\lt1`$ with $`D\theta^2\le1/2`$ on both sides. For the smoothed stack the right side of (4) is at most the input column mass weighted by $`2^{-|S(z)|}`$. We will need this decay even for coefficients of arbitrarily high degree.

## The loss when only the spectator coefficients are smoothed

Fix a set $J$ of live sites. In this paragraph work on the left. Combine the other physical sites with the resource, using
```math
       \sigma=a^{\otimes|\bar J|},\qquad
       \alpha=\sigma\otimes\mathrm{diag}(\eta),\qquad
       \beta=\sigma\otimes\mathrm{diag}(\omega).
```
Fix a unit basis letter $`X_i`$ in the range of $P$ and complete the paired bases accordingly. Write $`A_j`$ for the coefficient of $T$ with $`X_i`$ at $j$ and identities elsewhere in $J$, retaining all spectator operators. Put
```math
       B_j=\overline{\mathcal D_\theta A_j},\qquad
       K_B=\sum_{j\in J} B_j^\dagger B_j .
```
Use a consistent basis and its conjugate on the labels. The [singleton column and row bounds](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#a-norm-test-for-one-matched-direction) give $`K_B\le I`$ and $`\sum_j B_jB_j^\dagger\le C I`$. Indeed they apply before smoothing, then the two Schwarz inequalities for the same unital completely positive map preserve them.

The coordinate of $`X_i`$ vanishes on the intersection of the local matched algebra with its adjoint, exactly the diagonals. Thus there exists $F$ with
```math
        \mathrm{Tr}(X_j^\dagger F)=0,\qquad
        \mathrm{Tr}(X_j F)=\mathbf 1_{j=i}
```
for the local matched basis. Use the [label compression](two-different-projection-tests-on-a-moving-quantum-wire.md#what-the-label-test-can-read) of $`L_0=(a^{-1/2}F a^{-1/2})^{\mathsf T}`$ on the purification label. Write $`P_0`$ for the plane of the vectors $`\mathrm{vec}(X_j\sqrt a)`$ with a zero extra label bit. Complete $`L_0`$ on inputs with this bit zero by adding the output $`(c_0 I-L_0^\dagger L_0)^{1/2}`$ with bit one, taking $`c_0`$ sufficiently large. Set the action on bit one inputs to zero. With $`N=P_0 L P_0`$ this gives
```math
       P_0 L^\dagger(I-P_0) L P_0=c_0 P_0-N^\dagger N.
```
The vacuum is the vector for identity. The vacuum row of $N$ reads $i$ and $N$ kills the vacuum. The negative term above is the precise loss relative to the old positive-form argument.

Apply $T$ to the canonical purification of its local input with all labels retained, obtaining $`\Xi`$. For $`0\lt e\le1`$ project to matched live letters and at most $k$ nonidentity live positions to get $`\Theta`$. Take $`k\ge1`$ of order $`1+\log(1/e)`$ with $`\nu^{k+1}\le e^2`$. Put $`Z=\sum_j L^{(j)}\otimes B_j`$ on the labels. Nothing on the labels is provided to either placement. Define
```math
\begin{aligned}
 V&=\sum_j A_j\sqrt\alpha\,(\mathcal D_\theta A_j)^\dagger,\\[0pt]
 G&=\mathrm{Tr}\big((I_m\otimes\sqrt\beta)V\big),\\[0pt]
 \mathcal E&=\sum_j\|(\Pi_j\otimes B_j)\Theta\|^2,
\end{aligned}
```
where $`\Pi_j`$ selects the nonvacuum at $j$. We have
```math
                 G^2/m\le\|V\|_2^2\le C(e+\mathcal E).    \qquad (5)
```
Here are the details ensuring the change of $`B_j`$ is valid.

* By (2) and the unmatched bound, $`\|\Xi-\Theta\|\le Ce`$. The second moment of the retained count plus two is bounded, since the word costs pay $`(k+2)^2e^2`$ and the overlaps pay $`2\sqrt m\sup_l(l+2)^2\nu^l`$.
* The [count calculation after (5)](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#a-norm-test-for-one-matched-direction) uses just the two operator bounds of the $`B_j`$ and the vanishing vacuum mean of $L$. On counts at most $l$, $`Z,Z^\dagger`$ cost $`C\sqrt{l+1}`$ in norm by separating sites already active from sites being excited. Each changes count by at most one, hence $`\|Z^\dagger Z\Theta\|\le C`$. Expansion gives $`\|Z\Theta\|^2\le\|Z\Xi\|^2+Ce`$.
* Contractivity gives $`\|Z\Xi\|^2\le c_0\mathrm{Tr}(\alpha^{\mathsf T}K_B)`$. The expectation of $`K_B`$ on $`\Theta`$ loses at most $`Ce`$ relative to this trace without $`c_0`$, by the column defect and projection. In $`Z\Theta`$, keep the mutually orthogonal components leaving the matched plane at each individual site and the all-vacuum component. The former contribute at least $`c_0\langle\Theta|K_B|\Theta\rangle-\|N\|^2\mathcal E`$. The latter has matrix $V$ since all live singleton words are retained. This proves the second inequality. In a basis where $`\alpha`$ is complex, the purification is $`\mathrm{vec}(\sqrt\alpha)`$ and the label marginal is $`\alpha^{\mathsf T}`$, explaining the transpose in the trace.

For the first inequality, the test matrix has squared norm $m$. In fact $G$ is real nonnegative. It is the sum over spectator supports of the geometric singleton masses weighted by $`\theta`$ to the support size. The decomposition into identity and centered letters is orthogonal in the geometric, row and column norms. This is why smoothing just the test blocks preserves a useful vacuum coefficient.

## A bound using the input list of this stack

Let $`t\gt0`$ and $`K\ge1`$ an integer. Let $`M_T(t)`$ be the squared mass of $f$ with input weight $`\eta_r\lt t`$. We claim
```math
 \mathcal E\le C\left(e^2+\nu^K+M_T(t)\right)
                    +C_0^K e^2/t                                  \qquad (6)
```
for a fixed $`C_0\gt1`$. The same bound holds for the right calculation with $`Q,U,\omega`$ and $`M_U(t)`$ taken on $`b_z`$.

In the loss only, discard total degrees above $K$ and input weights below $t$ from $`\Theta`$. The map to the direct sum of $`(\Pi_j\otimes B_j)`$ is contractive by $`K_B\le I`$, so (2) pays for the difference, using the squared triangle inequality. The total degree projection commutes with the live projection because they use the same column support decomposition.

For the remaining vector let $`C_{v,r}`$ be the **unweighted** spectator operator of $T$ for live word $v$, input index $r$, and all output indices stacked. Retain exactly the degrees allowed above. Write $`A_{j,r}`$ for $`A_j`$ at that input index, with no truncation. Let $`p_{v,r}`$ be the squared column norm of $`C_{v,r}`$ for $`\sigma`$, and let $`u_{j,r}`$ be the squared column norm sum for $`A_{j,r}`$ with spectator degree $l$ weighted by $`2^{-l}`$. For a single $`j,v,r`$ the squared contraction before the Schmidt factor is
```math
\begin{aligned}
 &\|C_{v,r}\sqrt\sigma\,(\mathcal D_\theta A_{j,r})^\dagger\|_2^2
        =\mathrm{Tr}(D_1\sqrt\sigma D_2\sqrt\sigma)\\[0pt]
 &\qquad\le\sqrt{\mathrm{Tr}(\sigma D_1^2)\,\mathrm{Tr}(\sigma D_2^2)}
       \le D^K u_{j,r}\,p_{v,r}.
\end{aligned}
```
Here $`D_1,D_2`$ are the adjoint squares of the smoothed singleton and the retained block respectively. The first bound is Hilbert–Schmidt Cauchy on $`\sigma^{1/4}D_i\sigma^{1/4}`$ and the arithmetic-geometric mean in the eigenbasis of $`\sigma`$. The second is (4).

The different $r$ contributions add **coherently**. For fixed $`j,v`$ the triangle inequality followed by Cauchy gives
```math
 \left(\sum_{\eta_r\ge t}\sqrt{\eta_r u_{j,r} p_{v,r}}\right)^2
       \le\left(\sum_r\eta_r u_{j,r}\right)
                     \frac{\sum_r\eta_r p_{v,r}}{t}.
```
The live words $v$ are orthogonal after selecting $j$ in their support. The first parenthesis is bounded by $`I_j(p)`$ for $`p_l=2^{1-l}`$ at $`l\ge1`$. The numerator in the second factor summed over those $v$ is bounded by $`I_j(q)`$ for $`q_l=\mathbf1_{l\le K}`$. This uses both original weighted arrays in the definition of $`I_j`$, even though the contraction is on just one side. Cauchy over $j$ and (3) now give at most $`C D^K\sqrt{1+K}\,e^2/t`$. Enlarging $`C_0`$ proves (6).

## Using the same head twice

Suppose the better list in (1) is $`\eta`$. Keep its entries exceeding $`e^2`$, with count $R$ and discarded weight $p$. Then $`\Delta=p+R e^2`$. It is enough to treat $`0\lt\Delta\lt1`$, so $`R\ge1`$. The direct estimate is $`M_T(t)\le p+Rt`$. Testing the **output** indices of $U$ gives the reverse estimate
```math
      M_U(t)\le C(p+e^2+\nu^K)+C_1^K R t .                  \qquad (7)
```
Indeed the mass of $`b_z`$ off the retained $r$'s is at most $`2p+Ce^2`$ by $`\sum_z\|f_z-b_z\|^2\le Ce^2`$ and the input column bound on $T$. Above degree $K$ use (2). At degrees up to $K$, on the retained $r$'s and small $`\omega_s`$, drop those weights at cost $t$. The unweighted column norm squared on each support is at most $`\kappa^K`$ times the row norm squared, where $`\kappa=\lambda_{\max}(b)/\lambda_{\min}(b)`$. Only the centered sites count, since all other letters are identity. Summing these row squares costs at most $`mR`$ by $`UU^\dagger\le I`$ and orthogonality of distinct supports for the row norm. This proves (7) without a count of the small $`\omega_s`$'s.

Take $`t=e/\sqrt R`$. Both $`Rt`$ and $`e^2/t`$ equal $`e\sqrt R\le\sqrt\Delta`$. By (5)–(7), for some $`C_2\gt1`$, each tested $G$ on either side obeys
```math
                  G^2\le C\left(\nu^K+C_2^K\sqrt\Delta\right).
```
Choosing $`K=\max(1,\lfloor\log(1/\Delta)/(4\log C_2)\rfloor)`$ gives $`G\le C\Delta^\gamma`$ for some $`\gamma\gt0`$. Interchanging the two stacks handles the other ordering of the lists.

## Returning to the true overlap

On each nonempty support $S$ fix one position $`j(S)`$. Write $`v_{P,S}`$ for the overlap on that support with $P$ applied at the designated position in paired coordinates, leaving all other letters unrestricted. Define $`v_{Q,S}`$ with the **same** position. We need only pay for supports of size at most $L$, an integer chosen below.

For $`S\cap J=\{j(S)\}`$ the [singleton Cauchy estimate](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#one-designated-site-per-support) now gives
```math
 \sum_{S:\,S\cap J=\{j(S)\}}
       \theta^{(|S|-1)/2}\nu^{1-|S|}|v_{P,S}|
     \le C\Delta^{\gamma/2}.
```
In fact the designated letters pair with coefficient one. The other centered positions give $`\nu^{|S|-1}`$ on geometric norms. Put the $`\theta`$ weight on the squared norm of the tested stack only and apply Cauchy over the singleton letters and spectator supports. Their sum there is the sum of the $G$'s. The opposite stack costs at most $C$ by the unsmoothed row and column bounds, without a projection on spectator letters. The same reasoning with the sides reversed handles $Q$.

Keeping each site independently with probability $`1-\nu`$ cancels the $`\nu`$ power up to the constant $`1-\nu`$. Thus the sum of both kinds of absolute marked overlaps on supports of size at most $L$ is at most $`C\theta^{-L/2}\Delta^{\gamma/2}`$. Use the [two projected differences](two-different-projection-tests-on-a-moving-quantum-wire.md#one-position-and-two-payments) there. Explicitly, removing unmatched words costs $`O(e^2)`$ in those overlaps by orthogonality. On the remaining paired vectors the two squared projected differences are each at most $`e^2`$ in total. Expanding them and using $`P+Q\ge gI`$ bounds their combined nonvacuum mass on these supports. Use (2) above $L$, and the original identity-word cost plus both defects at the vacuum. This proves
```math
        d\le C\left(e^2+\nu^L+\theta^{-L/2}\Delta^{\gamma/2}\right).
```
For example take $`L=\max(1,\lfloor\gamma\log(1/\Delta)/(2\log(1/\theta))\rfloor)`$. This yields (1). Exact agreement follows already from the finite position bound at each $n$. When $`\Delta=1`$ use $`d\le4`$.

## A shared selector defeats the influence-only shortcut

Use the density obtained by summing the outer products of the two **unnormalized** pencil vectors for $`x=(1,0),(0,1)`$, then dividing by five. Then
```math
                 a=b=\tfrac15\begin{pmatrix}3&1&0\\1&1&0\\0&0&1\end{pmatrix}.
```
Take the same pure resource $`n^{-1/2}\sum_j|j,j\rangle`$ in both placements. Keep both indices. Controlled by the producer's local index $j$, apply a qubit isometry on physical position $j$ with blocks
```math
 A_0=I-cE_{22},\quad A_1=\sqrt u E_{02},
             \qquad c=1-\sqrt{1-u},\quad 0\lt u\le1/2.
```
The opposite party is idle. The two projectors onto letter $`2`$ cannot both occur on a single physical copy. The lowering matches exactly, so
```math
              e^2=2c^2/5,\qquad d=2u/5+8c^2/25 .
```
The nonidentity mass at each position on either stack is $`(u/5+4c^2/25)/n`$.

Make all positions live. The unit letter $`\sqrt5 E_{02}`$ has dual $`F=E_{20}/\sqrt5`$. The corresponding $N$ reads just that letter and sends it to the column-space representative of the functional $`X\mapsto\alpha`$ on the displayed algebra. Its squared norm is $`5/2`$, since the minimum squared column norm at $`\alpha=1`$ is $`2/5`$. Putting $`p_1=u/5`$, the singleton matrices are $`\sqrt{p_1}|1,j\rangle\langle j|`$. Consequently
```math
 \|V\|_2^2=p_1^2,\qquad
 \sum_j\|(N^{(j)}\otimes B_j)\Theta\|^2=\tfrac52\,p_1^2 .
```
The actual negative term thus exceeds the vacuum square even when the sum of squared position masses goes to zero at fixed $u$. No bound on that loss tending to zero solely with these influences is possible, even at degree one. Taking $`u\to0`$ keeps the ratio but also sends $d$ to zero. The example does not establish a discontinuity.

## Checks and limits

The [replay](../experiments/smoothing_spectators_on_the_three_dimensional_pencil.py) uses two actual three-level pairs, a moving qubit and both original Schmidt lists. On the [earlier two-copy control](where-the-two-square-tests-stop-on-entangled-pencils.md), it obtains
```math
\begin{array}{c|rr}
\text{resource ranks} &e^2&d\\ \hline
1,1&0.0007310768&0.0356132524\\[0pt]
2,3&0.0019043954&0.0367675356
\end{array}
```
The paired gap for the summed form is $`1.2427911`$. With the tilted map in the program, the two contributions on wire coordinate one at the first position are $`-0.068960173`$ and $`0.102889526`$, summing to $`0.033929353`$. The full error includes both wire coordinates. The program checks all three nonempty live sets in both directions, including a list with probability $`2^{-34}`$, and 24 nonnormal fourth moments on one to four sites. It contracts the selector blocks through rank 64 and evaluates the symmetry formula at $`2^{20}`$.

For comparison use the [growing-wire construction](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#an-entangled-input-with-only-the-left-witness) with the lowering $`E_{02}`$ at each position, strength $`1/2`$ and no shared resource. The index of the lowered position is itself in the wire. On the complex physical state used by the two-copy control the wire of dimension 129 gives $`e^2=0.0002258027`$, $`d=0.20285327`$. For this family $`e^2\le1/(8n)`$ and $`d\ge0.20267`$. The dimension restriction matters.

The [Lean checks](../lean/SmoothedSpectatorLoss.lean) prove the scalar fourth moment and its tensorization step, the influence aggregation, the choice of threshold and the exact minimum over retained weights. The operator estimates are mathematical arguments. Even with the qubit fixed, (1) allows a constant bound for two flat Schmidt lists of length at least $`1/e^2`$. Whether arbitrary such resources permit a nonvanishing independent error on this pencil remains open here. This transfer does not decide a complexity class.
