# One-sided agreement tests for a fixed quantum wire

[Two different local tests at the same site](two-different-projection-tests-on-a-moving-quantum-wire.md) also work when each adjoint-closed part is central and the two sites have no common bit.

Consider [two placements](how-many-independent-copies-change-a-moving-wire.md) of a register of dimension $m$ on $n$ copies of a fixed bipartite density $`\rho`$. The left produces the register in $W$, the right in $Y$. Each placement uses local isometries and its own arbitrary finite shared pure resource independent of the input. Include all work in their common output. On the supports of the marginals $`a,b`$, put
```math
 \tau=a\otimes b,\qquad
 e^2=\mathrm{Tr}\big(\rho^{\otimes n}(W-Y)^\dagger(W-Y)\big),\qquad
 d=\mathrm{Tr}\big(\tau^{\otimes n}(W-Y)^\dagger(W-Y)\big).
```
Write $`\mathcal M`$ for the local matrices $X$ on the left admitting a mate $`X'`$ on the right,
```math
                   (X\otimes I-I\otimes X')\sqrt\rho=0.
```
These form a unital algebra, anti-isomorphic to the corresponding right algebra by the [exact matching identity](when-moving-a-wire-preserves-agreement-on-independent-memories.md#what-is-matched-exactly).

**One-sided criterion.** Suppose at least one algebra contains no orthogonal projection except zero and identity. For $`e\le1`$, uniformly in the number of copies and in both resources,
```math
 d\le C_\rho m^{5/8} e^{1/4}.
 \qquad (1)
```
If both algebras have this property, one gets $`d\le C_\rho m^{3/4}\sqrt e`$. Constants below can change from line to line. The eight-dimensional example below is entangled, has noncommuting matched matrices and satisfies the criterion on just one side. Keeping a qubit fixed gives continuity there. A growing wire can defeat it.

The stronger requirement that a projection also have a projection as mate is the [perfect common bit](when-moving-a-wire-preserves-agreement-on-independent-memories.md) obstruction. The two local algebras can contain projections separately. That case lies outside this sufficient test. We grant the [separable comparison](a-fixed-quantum-wire-over-many-separable-memories.md) on its own hypotheses and the [vacuum and Bell calculation](a-qubit-over-many-mixtures-of-vacuum-and-a-bell-pair.md) for one matched lowering.

## From a projection test to a positive form

Choose the qualifying side as the left. The criterion there is equivalent to existence of a Hermitian $H$ such that for $`X\in\mathcal M`$
```math
 \mathrm{Tr}(HX)=0,\qquad
 \mathrm{Tr}(HX^\dagger X)\ge\|X-\mathrm{Tr}(aX) I\|_a^2,\qquad
 \|X\|_a^2=\mathrm{Tr}(aX^\dagger X).
 \qquad (2)
```
A nontrivial orthogonal projection violates (2). For the converse separate the convex hull of $`X^\dagger X`$ for centered members of column norm one from the real subspace of $`D+D^\dagger`$ with $`D\in\mathcal M`$. Strict separation gives (2) by scaling and testing also $`iD`$. Scalar algebras allow $`H=0`$.

An intersection instead gives centered $`X_i`$ with total squared norm one and $`\sum_i X_i^\dagger X_i=D+D^\dagger`$. Since $D$ is accretive, $`V=(I+D)^{-1}`$ exists and belongs to the algebra by Cayley–Hamilton. Take a column consisting of
```math
              (I-D)V,\qquad X_i V,\ X_i V\quad\text{for each }i .
```
The sum of adjoint squares is identity by direct multiplication. This is a nonscalar Kraus column since twice $V$ is identity plus its first entry.

We use [Davidson, Kribs and Shpigel, Theorem 5.15 and proof](https://arxiv.org/pdf/math/0411521v1#page=24) on the row of adjoints of this column. The projection onto the span of minimal invariant spaces of the column entries is in the weakly closed dilation algebra. Compress to the original finite space, where co-invariance gives polynomial compression and the generated algebra is already closed. Taking adjoints puts the nonzero projection in the column algebra. If it is identity the theorem gives a self-adjoint algebra, so a nonscalar Hermitian element gives a nontrivial spectral projection.

Here is a finite check of this step. Take a limit of Cesàro averages of powers of the trace-preserving channel. Its outputs are stationary, and it has Kraus operators $`A_i`$ in the column algebra since the Choi matrices stay supported on its vectorization. Let $`P_0`$ project onto the span of stationary supports. The ranges of the $`A_i`$ lie there by applying the limit to identity. On that span a finite mixture of stationary states is faithful for both channels. Thus the restricted limit algebra is self-adjoint by the [faithful-state argument](when-moving-a-wire-preserves-agreement-on-independent-memories.md#exact-channel-pairs). Lift each restricted adjoint to $`C_i`$ in the algebra of the $`A_i`$. Then $`C_iP_0=P_0 A_i^\dagger P_0`$, so $`\sum_i C_i A_i=P_0`$. If $`P_0=I`$, apply the same faithful-state argument to the original column. This again contradicts the criterion.

## Two correlation norms

Use the [contractions with open resource indices](a-fixed-quantum-wire-over-many-separable-memories.md#which-prior-appears-in-each-sum). The left contraction $T$ maps physical input with resource index $r$ to physical output with wire coordinate $h$ and index $s$. The right contraction $U$ reverses $`r,s`$ and keeps $h$ as output. Write $`\eta_r,\omega_s`$ for their respective input Schmidt probabilities.

Take a column-orthonormal basis $`X_0=I,X_1,\ldots,X_l`$ of $`\mathcal M`$ and the corresponding paired basis on the right. They are the full singular pairs at value one for $`\mathrm{Tr}(\rho(X^\dagger\otimes X'))`$, by [equality in Cauchy](how-many-independent-copies-change-a-moving-wire.md#retaining-the-entire-matched-subspace). Complete the singular bases, padding unmatched directions with zeros if necessary. Remaining singular values are bounded by $`\lambda\lt1`$. Write $`t_z,u_z`$ for coefficients of the two stacks on tensor words $z$ in common index order $`h,s,r`$. Set $`f_z=\sqrt{\eta_r}t_z,\ b_z=\sqrt{\omega_s}u_z`$. With $`\lambda_z`$ the product singular value, let
```math
  z_S=\sum_{\mathrm{supp}(z)=S}\lambda_z\langle f_z,b_z\rangle ,
 \qquad
 e^2=2-2\Re\sum_S z_S,\qquad d=2-2\Re z_\varnothing .
```
Support means the nonidentity sites. Each stack has squared column mass at most one. Both defects plus the nonnegative word costs
```math
     \|f_z\|^2+\|b_z\|^2-2\lambda_z\Re\langle f_z,b_z\rangle
```
sum to $`e^2`$. Hence the total mass of both stacks on words using even one unmatched slot is at most $`e^2/(1-\lambda)`$.

The geometric norm is $`\|a^{1/4}Xa^{1/4}\|_2`$ with Hilbert–Schmidt norm on the right. Use [George and Tomamichel v3, Theorem 50](https://arxiv.org/pdf/2505.15281v3#page=35) as in the [complexification and row estimate](a-fixed-quantum-wire-over-many-separable-memories.md#which-prior-appears-in-each-sum). The [arithmetic and geometric endpoint argument](how-many-independent-copies-change-a-moving-wire.md#where-common-randomness-differs) excludes geometric correlation one since (2) precludes a common bit. We grant that external endpoint without rebuilding its formal proof. Fix $`0\lt\nu\lt1`$ bounding the centered geometric correlation.

Only the decomposition into identity and centered spaces must be orthogonal simultaneously in the column, row and geometric norms. On support $S$ let $`G_{T,S}`$ be the sum of geometric squared norms of its blocks weighted by $`\sqrt{\eta_r\omega_s}`$, and similarly for $U$. Cauchy on the column and row budgets gives $`\sum_S G_{T,S}\le\sqrt m`$, and likewise for $U$. Applying geometric correlation to the centered factors gives
```math
 |z_S|\le\nu^{|S|}\sqrt{G_{T,S}G_{U,S}},
 \qquad \sum_S \nu^{-|S|}|z_S|\le\sqrt m.
 \qquad (3)
```
All singular directions within each support stay in (3). Projecting to matched operators first could increase the geometric norm.

## A norm test for one matched direction

Fix $`1\le i\le l`$. Since $`\mathcal M\cap\mathcal M^\dagger=\mathbb C I`$ by spectral projection, complex trace duality supplies a matrix $F$ with
```math
       \mathrm{Tr}(X_j^\dagger F)=0,\qquad
       \mathrm{Tr}(X_j F)=\mathbf1_{j=i}\qquad(0\le j\le l).
```
On a physical site and its untouched purification label write $`u_j=\mathrm{vec}(X_j\sqrt a)`$, using the matrix row as the physical index. Append a fresh label qubit in state zero to each vector. Denote the matched span projection by $P$. On the original label alone take
```math
 L_0=(a^{-1/2}F a^{-1/2})^{\mathsf T},\qquad
 Q=(a^{-1/2}H a^{-1/2})^{\mathsf T}.
```
The compression $`N=PL_0P`$ obeys $`Nu_0=0`$ and $`\langle u_0|N=\langle u_i|`$. It may mix the other directions. By (2), $`PQP`$ dominates the centered projection inside $P$. Choose $`\gamma`$ with $`\gamma PQP\ge N^\dagger N`$, then $`c\gt0`$ large enough to define
```math
 L_1=(cI+\gamma Q-L_0^\dagger L_0)^{1/2},\qquad
 L=L_0\otimes|0\rangle\langle0|+L_1\otimes|1\rangle\langle0|.
```
Thus $`PLP=N`$, $`\|Lu_0\|^2=c`$, and
```math
                  PL^\dagger(I-P)LP\ge cP.
                  \qquad (4)
```
The extra output pays for directions mixed by $N$. No label or extra qubit is given to either placement.

Take any set $J$ of live sites. Keep all other sites as spectators. Fuse their inputs with $r$ into $R$ and outputs with $s$ into $`S'`$, in eigenbases with weights
```math
             \alpha=a^{\otimes|\bar J|}\otimes\eta,\qquad
             \beta=a^{\otimes|\bar J|}\otimes\omega .
```
For $`j\in J`$ let $`T_{ji}:R\to(h,S')`$ be the coefficient of $T$ with $`X_i`$ at $j$ and identities elsewhere in $J$. Put
```math
 B_j=\overline{T_{ji}},\quad K=\sum_jB_j^\dagger B_j\le I,\quad
 \sum_j B_j B_j^\dagger\le C_\rho I,\quad
 Z=\sum_j L^{(j)}\otimes B_j .
```
For the column bound average $`T^\dagger T`$ over the live marginal. For the row bound average $`TT^\dagger`$. The functional extracting the column coefficient at $i$ has fixed finite dual norm for the row norm squared $`\mathrm{Tr}(aXX^\dagger)`$. Identity extraction has norm one, and different singleton supports are orthogonal also for the row norm. Applying this to each fixed linear combination of output rows gives the asserted operator bound.

Apply $T$ to the local canonical purification of $`a^{\otimes n}\otimes\eta`$, keeping all labels, to get $`\Xi`$. Since $Z$ acts only on untouched labels, contractivity gives
```math
                  \|Z\Xi\|^2\le c\,\mathrm{Tr}(\alpha K).
```
Indeed different single-site changes on the original vector are orthogonal by the zero mean of $L$.

For $`0\lt e\le1`$ take $`k\ge1`$ of order $`1+\log(1/e)`$ with $`\nu^{k+1}\le e^2`$. Project $`\Xi`$ onto live matched words with at most $k$ nonidentity slots, getting $`\Theta=\sum_{\ell=0}^k\Theta_\ell`$ by count. Then
```math
 \delta=\|\Xi-\Theta\|\le C_\rho m^{1/4}e,\qquad
 \sum_{\ell=0}^k(\ell+2)^2\|\Theta_\ell\|^2\le C_\rho\sqrt m .
 \qquad (5)
```
In fact the discarded mass is at most the unmatched mass plus the full column mass on supports larger than $k$. The latter is at most $`e^2+2\sqrt m\,\nu^{k+1}`$ by the word costs and (3). For the moment use weights $`(\min(k,|S|)+2)^2`$ on the full column mass. The costs contribute at most $`(k+2)^2e^2`$ and the overlap contributes at most $`2\sqrt m\sup_{j\ge0}(j+2)^2\nu^j`$.

On vectors with at most $`\ell`$ live sites orthogonal to $`u_0`$, both $`Z,Z^\dagger`$ have norm at most $`C_\rho\sqrt{\ell+1}`$. For terms acting on those sites use the row bound and sum the excitation probabilities. For terms on $`u_0`$ at most $`\ell+1`$ choices contribute to each output support, so apply Cauchy and the column bound. The adjoint interchanges the bounds. Each action changes the count by at most one. Thus in $`Z^\dagger Z\Theta`$ each output count takes contributions from at most five input counts and (5) gives $`\|Z^\dagger Z\Theta\|\le C_\rho m^{1/4}`$.

In $`Z\Theta`$ the components leaving the matched span at distinct sites are orthogonal. Keep these and the within-span coefficient of the all-identity word. By (4) and the first row of $N$,
```math
 \|Z\Theta\|^2\ge c\langle\Theta|K|\Theta\rangle+
       \left\|\sum_{j\in J} T_{ji}\sqrt\alpha\,T_{ji}^\dagger\right\|_2^2 .
```
Only the retained singletons contribute to that matrix. The untouched-index expectation of $K$ drops by at most the column defect $`e^2`$ through $T$ and by at most $`2\delta`$ on projection. Expanding $`\|Z\Xi\|^2`$ about $`\Theta`$ and dropping the positive square bounds the last squared norm by
```math
             c(e^2+2\delta)+2\delta\|Z^\dagger Z\Theta\|
             \le C_\rho\sqrt m\,e.
```
Test against the Hilbert–Schmidt unit vector $`I_m\otimes\sqrt\beta/\sqrt m`$, then sum over the finitely many $i$. This proves
```math
 G_J(T)=\sum_{j,i}\mathrm{Tr}\big((I_m\otimes\sqrt\beta)T_{ji}\sqrt\alpha T_{ji}^\dagger\big)
       \le C_\rho m^{3/4}\sqrt e.
 \qquad (6)
```
With no witness on the right, Cauchy on the two singleton contraction bounds still gives $`G_J(U)\le C_\rho\sqrt m`$ using its own spectator weights and reversed resource indices. If the right meets the criterion use (6) there too.

## One designated site per support

For each nonempty $S$ fix $`j(S)\in S`$. Let $`v_S`$ be the part of $`z_S`$ with a matched letter at $`j(S)`$, leaving every other centered letter unrestricted. By the unmatched column mass bound, $`\sum_S|v_S-z_S|\le C_\rho e^2`$ over these supports.

For any $J$,
```math
 \sum_{S:\,S\cap J=\{j(S)\}}
     \nu^{-(|S|-1)}|v_S|\le\sqrt{G_J(T)G_J(U)} .
```
Indeed the chosen coordinate pairs the two singleton lists at equal $i$ with coefficient one. Each remaining centered site gives geometric correlation at most $`\nu`$. For fixed $`j,i`$ the distinct remaining supports are orthogonal in the geometric spectator norm. Its square, with the open resource weights, is exactly the summand in (6). Cauchy gives the claim. Choose $J$ independently per site with probability $`1-\nu`$. Each displayed support is selected with probability $`(1-\nu)\nu^{|S|-1}`$. Taking expectations bounds $`(1-\nu)\sum_S |v_S|`$ by the uniform right side. Now $`d\le e^2+2\sum_{S\ne\varnothing}|z_S|`$ proves (1) and the two-sided version. At zero error the same proof uses any positive upper bound on $e$ and takes it to zero.

## An entangled input with only the left witness

Take the seven binary words of length at most two and one extra symbol $`*`$ at each site. With $`\epsilon`$ denoting the empty word, use the eight support columns
```math
 D_w=\sum_{uv=w}|u,v\rangle,\qquad
 D_*=(|\epsilon\rangle+|*\rangle)|*\rangle .
```
Take the trace-normalized density proportional to $`D(I+0.3vv^\dagger)D^\dagger`$ with $`v=(1,i,0.3,-1,0.2i,0.7,1,0)^{\mathsf T}`$ in length and then lexicographic order. Both marginals are faithful. The partial transpose has zero diagonal at the pair of words $`11,11`$ and a nonzero entry between that pair and $`\epsilon,\epsilon`$, by the extreme splits of $`11`$.

The six nonempty suffix removals on the left are paired with prefix removals on the right. Each vanishes off its domain. On the original seven words these and identity span all matches. Indeed reading the coefficient with empty right output gives every column of the left matrix from the empty row of its mate, and conversely. The same equations forbid a new output symbol from an old input. The product column $`D_*`$ requires both local factors to be eigenvectors with the same eigenvalue. Thus extending identity and adjoining
```math
 X_*=(|\epsilon\rangle+|*\rangle)\langle *|,\qquad X_*'=|*\rangle\langle *|
```
completes the two bases. The right has a nontrivial projection. On the left take $H$ diagonal with entries $`-7,1,\ldots,1`$ and add entries $`-1`$ in both positions between $`\epsilon`$ and $`*`$. It annihilates the algebra, and the Gram matrix for $`\mathrm{Tr}(HX^\dagger Y)`$ in the listed order starting with identity is diagonal with entries $`0,3,3,1,1,1,1,2`$. A positive scaling gives (2).

For a growing-wire control use the matched partial isometries $`A,B`$ removing the single letter 0. Wire labels $`j=1,\ldots,n`$ have left operators $`\sqrt{\alpha_0/n} A^{(j)}`$, with $`\alpha_0=1/2`$. Label zero uses the positive square root of $`I-\alpha_0\sum_j(A^\dagger A)^{(j)}/n`$. Use the analogous right list with $B$. In each placement the opposite site is idle. On the true state the nonzero labels match exactly. The two counts of domain projections have equal means and difference variance at most $n$ by independence across sites. The scalar square-root derivative gives
```math
 e^2\le \frac{\alpha_0^2}{4(1-\alpha_0)n},\qquad
 d\ge2\alpha_0\big(\mathrm{Tr}(aA^\dagger A)-|\mathrm{Tr}(aA)|^2\big)\gt0.27083 .
```
This uses no shared resource or communication within the placements, only the change of side of a register of $`\lceil\log_2(n+1)\rceil`$ qubits. Physical inputs have dimension $`64^n`$, outputs $`(n+1)64^n`$, with purifying dimensions $`8^n`$ and $`64^n`$ respectively for true and independent inputs.

[Direct contractions](../experiments/one_sided_lowerings_on_a_noncommuting_entangled_input.py) give $`e^2=0.0002423944,\ d=0.2710586`$ at $`n=128`$. For a single qubit over two copies, unequal perturbed Schmidt lists of ranks 2 and 3 give $`e^2=0.00193720,\ d=0.03988402`$. All three nonempty live sets and seven label tests pass. The geometric Gram block between matched and unmatched coordinates has Frobenius norm $`1.37253`$ in the program basis. Omitting the extra output gives minimum outside-square deficit $`-0.47157`$ relative to its vacuum value. [Lean checks](../lean/RecurrentCornerAndSpectatorWeights.lean) cover the Cayley column and recurrent projection identities, designated-site weight and final one-sided Cauchy estimate. The operator bounds and cited inputs above remain mathematical arguments. No circuit synthesis, classification of all entangled states or complexity class conclusion follows here.
