# Where the two square tests stop on entangled pencils

[Testing one common position](when-one-schmidt-list-controls-the-stalled-entangled-pencil.md) gives uniform continuity on the stalled pencil when either shared resource has a sufficiently concentrated Schmidt spectrum. The two bare square tests still stop.

The [repeated square tests](which-matched-directions-survive-another-quantum-wire-test.md) have an exact stopping rule. They can stop on a rank-two density with no perfect common bit, even if we first group arbitrarily many copies and restrict to any nonzero part of their support. Thus a proof of general fixed-wire continuity needs another step. A second rank-two density below passes the tests only after changing the residual space.

Keep the two original placements of an $m$-dimensional wire by local isometries, all output work, and two arbitrary finite shared pure resources independent of the input and possibly different. On $n$ copies of the physical state $`\rho`$ write $e$ for their vector error on a purification and $d$ for their squared error on a purification of the product of the marginals. The question is whether $d$ goes to zero with $e$ uniformly in $n$ and the resources for fixed $m$.

For a coefficient matrix $P$ of a support ket, matching means $`X P=P (X')^{\mathsf T}`$. Impose this on the whole support and restrict the local systems to the supports of their physical marginals. The two matched algebras are anti-isomorphic. Grant [Chitambar, Miller and Shi v1, Lemma 1](https://arxiv.org/pdf/0911.1803v1#page=5) for strict pencil equivalence. Strict equivalence can change the physical adjoint. In contrast, [Sergeichuk v1, Theorem 3.1(b)](https://arxiv.org/pdf/0709.2444v1#page=17) characterizes unitary indecomposability by scalar autometries. For the quiver of two parallel arrows from the conjugate right space to the left, a matched orthogonal projection pair gives such a decomposition and conversely. We check the physical matrices directly.

## Why the residual space can stay an algebra

On either current local algebra $V$ consider a Hermitian $H$ with $`\mathrm{Tr} H=0`$ and positive semidefinite form
```math
              q(X,Y)=\mathrm{Tr}(H X^\dagger Y)\quad(X,Y\in V).
```
Identity is in its kernel $K$, so $`\mathrm{Tr}(H X)=0`$ on $V$. The previous label test retains precisely
```math
                 V\cap\mathrm{span}(V^\dagger K)=K.
```
For the nontrivial inclusion take $`X\in V\setminus K`$. The functional $`Z\mapsto\mathrm{Tr}(H X^\dagger Z)`$ detects $X$ but kills $`Y^\dagger k`$ for $`k\in K`$, since $`Y X\in V`$.

Choose a form of maximum rank. Its kernel lies in every other kernel by adding forms. For $`X\in K`$ the matrix $`X H X^\dagger`$ gives another admissible form, since its square at $Y$ is $`q(YX,YX)`$ and its trace vanishes. Thus $`Y\in K`$ implies $`YX\in K`$. Each kernel is a unital algebra for these choices. Intersecting the two maximal tests in paired coordinates preserves the algebra property, including on the side with reversed multiplication.

There is **no further strict step** precisely when on each side separately there is a spanning list $`A_i`$ in the surviving algebra satisfying
```math
                    \sum_i A_i^\dagger A_i=I . \qquad (1)
```
Indeed an admissible form vanishes on any such list by summing its nonnegative values. Conversely take a basis $`V_i`$ and the real linear image of Hermitian matrices $C$ under $`C\mapsto\sum C_{ij}V_i^\dagger V_j`$. The image of the positive definite cone is relatively open in the range. Its closure contains identity since $`I\in V`$. If identity is outside the open image, separate it by a nonzero real functional on the range, extended to Hermitian trace pairing. Scaling gives trace zero and nonnegativity on all squares. The form is nonzero by polarization, a strict step. Otherwise a positive definite preimage of identity gives (1) by taking its square root.

The lists in (1) can be **different**. [Matched lists satisfying both normalizations at once](when-moving-a-wire-preserves-agreement-on-independent-memories.md#exact-channel-pairs) would force a common bit if nonscalar. [Lean checks](../lean/KernelOfAMatchedSquare.lean) cover the product probe, conjugation, closure under the stated kernel implications, and the vanishing sum for a complete column, using the real part of the trace pairing.

## Opposite minimal indices

Let each local dimension be three with orthonormal basis $`e_0,e_1,e_2`$. Use any density supported on the whole two-dimensional space
```math
         P(x)=\begin{pmatrix}x_1&x^{\mathsf T}\\x&0\end{pmatrix},
                     \quad x=(x_1,x_2)^{\mathsf T} . \qquad (2)
```
Subtracting row 1 from row 0 removes $`x_1`$ in the corner, giving the direct sum up to permutations of a row pencil and its transpose, with both minimal indices one. Every nonzero combination has rank two. The two matched actions in the original metric are exactly
```math
 X=\begin{pmatrix}\alpha&w^{\mathsf T}\\0&\beta I_2\end{pmatrix},
 \qquad
 X'=\begin{pmatrix}\beta&w^{\mathsf T}+(\alpha-\beta)(1,0)\\0&\alpha I_2\end{pmatrix}.
```
Indeed the bottom-right equality says $`c x^{\mathsf T}=x (c')^{\mathsf T}`$ for all $x$, with $`c,c'`$ the two bottom-left columns. Thus both vanish. The first row and column force the two scalar lower blocks, and the corner gives the displayed shift.

Hermitian pairs are scalar, so there is no common bit. Removing the top-left term in (2) removes the shift and makes projection onto the first coordinate match projection onto the last two. Thus the strictly equivalent pencil answers the bit test differently.

Each of the original algebras admits exactly the same **unpaired** spanning list, with $`E_{ij}=e_i e_j^\dagger`$,
```math
 E_{00},\quad (I-E_{00})/\sqrt2,\quad
 E_{01}/\sqrt2,\quad E_{02}/\sqrt2 .
```
Its adjoint squares sum to identity. This blocks every separate square. The joint test is qualitatively different. For $`H=\mathrm{diag}(-1,1/2,1/2)`$ at both ends, the left square equals
```math
               -|\alpha|^2+|\beta|^2+\|w\|^2/2.
```
The right interchanges the two diagonal terms and replaces $w$ by $`w+(\alpha-\beta)(1,0)^{\mathsf T}`$. Their sum is positive off scalars. Neither separate form is positive. The [joint one-copy comparison](when-moving-a-wire-preserves-agreement-on-independent-memories.md#a-finite-witness-for-the-estimate) grants an estimate for a fixed input dimension. Iterating that estimate on growing tensor powers would need control of the constants.

### Grouping and restricting still leave the obstruction

Let $S$ be any nonzero subspace of the tensor power of the support (2) for any positive number of copies. Localize both matched algebras to one slot and use identities elsewhere. They still match on $S$. Each acts invariantly on the corresponding local marginal support of $S$. In fact $`X P=P(X')^{\mathsf T}`$ maps the column space of each coefficient matrix into itself, and similarly after transposition for the other side. Thus the restricted columns still satisfy (1), by preservation of norms on that support.

The restriction is nonscalar. For any nonzero ket choose a nonzero coefficient with local letters in $`\{1,2\}`$ in its expansion in the product basis of the two pencil vectors. The all-left and all-right placements of these letters are nonzero physical amplitudes. Each has that expansion coefficient as its unique contribution. Therefore on each slot the marginal support contains both a nonzero first-coordinate component and a nonzero tail component. It is invariant under $`E_{00}`$, so that projection is nontrivial there.

The matched space for the restricted state could be larger. Nevertheless the two restricted spanning lists are contained in it, so every admissible test vanishes on their entire paired subspace. Both lists stay present at the next step. Inductively the tests never reach scalars. Nor is there a separable component. Undoing the invertible shear site by site preserves Schmidt rank. The resulting coefficient matrix splits into disjoint blocks according to which slots place the nonzero letter on the left, with complementary slots on the right. Every block has a nonzero entry. Thus after grouping $n$ slots the Schmidt rank is at least $`2^n`$ on every nonzero ray. No [hidden support enlargement](changing-hidden-components-of-a-fixed-quantum-wire.md#replacing-a-hidden-part) can start by certifying a smaller piece with these square tests or separability. A piece proved continuous by a different argument could still help.

## Two repeated eigenvalues that do descend

For a comparison in four local dimensions put
```math
 G(s,t)=\begin{pmatrix}I_2&D\\0&\sqrt{I_2-D^2}\end{pmatrix},
 \qquad D=\mathrm{diag}(s,t),\quad 1\gt s\gt t\gt0 .
```
Use $`A=G(4/5,5/13)`$, $`B=G(12/13,3/5)`$ and $`R=\left(\begin{smallmatrix}3&4\\-4&3\end{smallmatrix}\right)/5`$. Take the two coefficient matrices $`A_j (B_j R)^{\mathsf T}`$ where $`A_j,B_j`$ are the first or last two columns. This is a regular pencil with two distinct roots, both repeated twice. Matching gives
```math
 X=A\,\mathrm{diag}(C_1,C_2)A^{-1},\quad
 X'=B\,\mathrm{diag}(R C_1^{\mathsf T} R^{\mathsf T},
                     R C_2^{\mathsf T} R^{\mathsf T}) B^{-1}
```
for arbitrary two-by-two blocks. This follows by matching their invertible sum first, then one summand.

On one side, let $`u,v`$ be the first columns of the two blocks in $G$. They have inner product $s$, the largest possible between unit vectors in the two column spaces. The Hermitian form given by
```math
                 uu^\dagger+vv^\dagger-(uv^\dagger+vu^\dagger)/s
```
has trace zero and evaluates on squares as
```math
 \|Xu\|^2+\|Xv\|^2-2\Re\langle Xu,Xv\rangle/s\ge0 .
```
Equality requires $`Xu=\lambda u,\ Xv=\lambda v`$ since the largest principal cosine is simple. This choice of cosine matters. Using the second columns and divisor $t$ is indefinite since both can be mapped onto the first columns.

These are maximal tests. In the coordinates $`J=G^{-1}H G^{-\dagger}`$, the diagonal blocks of $`J G^\dagger G`$ vanish by annihilation of the algebra. Writing $`Z=J_{12}`$, this forces $`ZD=D Z^\dagger,\ Z^\dagger D=D Z`$. Thus $Z$ commutes with $`D^2`$ and is real diagonal, with the other blocks fixed. Each form is a real combination of the two column tests. Matrices with only their second input columns nonzero force the coefficient of the indefinite test to be zero.

The two first kernels impose $`C_j e=\alpha e`$ and $`C_j^{\mathsf T}w=\beta w`$, where $`e=(1,0)^{\mathsf T}`$ and $`w=(3,4)^{\mathsf T}/5`$. Since $`w^{\mathsf T}e\ne0`$ the scalars agree. The surviving blocks are
```math
 C_j=\alpha I_2+c_j(-4,3)^{\mathsf T}(0,1).
```
Use the left witness
```math
 H=A\,\mathrm{diag}(J_0,J_0)A^\dagger,\qquad
 J_0=\begin{pmatrix}-4&3\\3&4\end{pmatrix}.
```
It has trace zero, annihilates the residual space, and pays $`100(|c_1|^2+|c_2|^2)`$ on squares. Hence two steps suffice. A matched pair of orthogonal projections would have survived, so none exists. By the [all-position estimate (1)](which-matched-directions-survive-another-quantum-wire-test.md) this gives $`d\le C_\rho m^{9/14-1/448} e^{1/32}`$. With $`R=I`$ instead, selecting the first coordinate within each block is an orthogonal projection at both ends because the cross Gram matrix is diagonal.

A single nilpotent Jordan block gives a simpler control. For the span of $`I_3`$ and $`N=E_{01}+E_{12}`$, the left algebra consists of $`\alpha I+\beta N+\gamma N^2`$ by commutation. Taking $`H=\mathrm{diag}(-2,1,1)`$ pays $`2|\beta|^2+|\gamma|^2`$.

[The experiment](../experiments/where_two_local_squares_stop_on_entangled_pencils.py) checks exact rational matching equations and ranks on the two pencils and Jordan block. The first two regular tests have ranks three and three, sum rank five out of eight, then residual rank two out of three. On (2) the separate spanning columns and the indefinite joint test are checked directly. Complex rays on one through four copies have ranks $`2,6,14,42`$ and the restricted columns preserve norms at every site. With a genuine moving qubit, two copies and perturbed prior lists of ranks two and three the direct errors are $`e^2=0.0019043954,\ d=0.0367675356`$. These finite values show no asymptotic discontinuity. The fixed-wire question on (2) remains open, as does the general complexity question.
