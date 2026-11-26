# Quartic Boolean maps with arbitrarily delayed affine obstructions

For every power of two $t\ge2$ there is a binary map of Boolean degree at most **four**, with polynomially many input and output bits in $t$ and polynomial-size sparse coordinate polynomials, whose first obstructing affine-coupled power is exactly $t$. Given a successful PO-SEED and its specified circuit, every system with fewer copies has a deterministic witness algorithm polynomial in $t$ and the complete coupling input. Producing a successful seed deterministically in polynomial time in $t$ is not part of the result. This leaves the corresponding horizon for quadratic and cubic maps with growing output dimension open. Two quadratic outputs already have a complete one-copy criterion. [Two-output classification](quadratic-pair-dichotomy.md)

## QP-SYNDROME. Quadratic realization of a Boolean relation with extra outputs

Let $R\subseteq X\times Y$ have an explicit Boolean circuit of size $g$ testing membership. Use AND, XOR, constant and NOT gates, with visible $x$, and treat a candidate $y$ as private input. Express gate $j$'s Boolean value as an affine function $\ell_j$ of previously available bits plus $a_jb_j$ at its multiplication gates $j\in J$; the product is omitted elsewhere. For ordinary two-input AND, $\ell_j=0$. Each input $a_j,b_j$ is an earlier signal. Ensure $g\ge1$ and make its last result the acceptance bit. Introduce private proposed gate bits $z_j$, private bits $k_j$ and $c$, and one private $w_j$ at each multiplication gate. Build a map $G$ with output $(y,r,d,s)$, where
$$
\begin{aligned}
 r_j &= z_j+\ell_j+[j\in J]a_jb_j, \\
 d_j &= w_j+k_j a_j &&(j\in J),\\
 s &=1+z_g+c z_g+\sum_{j=1}^g k_j(z_j+\ell_j)+\sum_{j\in J} w_j b_j .
\end{aligned}
$$
In these displayed coordinate polynomials the $z_j$ are independent input variables. Each signal from an earlier gate is read as its proposed $z$; gates are not recursively substituted into these polynomials. Thus the maximum degree is two.

Given prescribed $x,y,r,d$, solve all $z_j$ successively from the first equations, before choosing $c,k$. With $w_j=d_j+k_j a_j$, the final output becomes
$$
          s=1+z_g+c z_g+\sum_j k_jr_j+\sum_{j\in J}d_j b_j .
$$
If $r\ne0$ one $k_j$ releases this last bit. If $r=0$ and $(x,y)\in R$, then $z_g=1$ and $c$ releases it. In particular **each allowed $y$ has every ancillary syndrome $(r,d,s)$ in its row image**. On the distinguished slice $r=d=s=0$, feasibility is *exactly* $(x,y)\in R$: with a false relation the honest final gate is zero and the last expression is one. This proves both properties constructively in linear circuit time. Other slices can admit some forbidden $y$; the distinguished slice is the one used to prove a missing target.

Consequently, if $R$ has bad density at most $\alpha$ on every affine graph $X\to Y$, the extended relation of attainable outputs $(y,r,d,s)$ at visible $x$ has bad density at most $\alpha$ on every affine graph into the *entire enlarged output*. Pointwise failure there requires $(x,y)\notin R$. The same bound transfers on each row, and on any family of restrictions where the original graph bound holds.

## QP-DOT. Preserving arbitrary homogeneous private constraints at degree four

Let $h'=\dim Y+g+|J|+1$ be the number of outputs of $G$, $b$ its number of private input bits, and $k=(t-1)h'$. For each private input bit replace it everywhere by a private dot product
$$
             Q(P_i,Q_i)=\sum_{j=1}^{k+1}P_{ij}Q_{ij}
$$
on its own $2(k+1)$ new bits. Keep the visible inputs unchanged. Call the resulting map $F$. Its degree is at most four. It has $\dim X+2b(k+1)$ inputs; substituting the dot products in all these sparse quadratics increases monomial count by at most a factor $O((k+1)^2)$. All sizes are polynomial in $t$ and the circuit description.

For any prescribed list of at most $k$ homogeneous binary constraints on *all* private bits and any desired $b$ private values of the old map, choose each dot block separately in the kernel of the constraints restricted to that block. The dimension of this local kernel is at least $2(k+1)-k=k+2$. It exceeds the maximal dimension $k+1$ of a totally isotropic subspace of the nondegenerate symplectic polar of the dot product. Hence the dot product is not identically zero there, while the origin realizes zero. A value-one vector is found by testing the dot product on a kernel basis and on pairwise sums of basis vectors: if all those values vanished its restriction would be identically zero by the polarization formula. The independently selected local vectors give the prescribed bits and contribute zero to every constraint even after their concatenation. The new map realizes exactly the original row images and, in addition, realizes each such output subject to any $k$ homogeneous private constraints.

## QP-DELAY. The first failing power and its witness cost

Take the seeded relation from PO-DELAY and PO-SEED. Its input symbol $x$ has $r=16(1+\log_2t)$ bits, its output has $h=(t-1)r$ bits, and $q=2^r=(2t)^{16}$. A good seed has a polynomial-size circuit for $R_t$, has bad density at most $\alpha=1/t+1/(2t(t-1))$ on each affine graph and row, and no run of $t$ consecutive good points in the twisted rotation. PO-SEED proves the simultaneous high-probability guarantee for a polynomial-length seed by limited-independence moments. Use this circuit in QP-SYNDROME and QP-DOT. The following claims also hold with any explicitly supplied relation having those conditions. [PO-DELAY and PO-SEED](power-obstruction.md)

Consider an arbitrary $m$-copy affine perturbation with $m<t$ and arbitrary target. Decompose its right-hand sides as affine functions of the visible inputs plus linear functions of the private inputs of all sites. First plan to annihilate the latter. Search one common diagonal $x_1=\cdots=x_m=x$. The visible parts determine desired $(y_i,r_i,d_i,s_i)$ at each site. Each $y_i$ alone is an affine function of this same $x$. The proportion failing any one relation $(x,y_i)\in R_t$ is at most $m\alpha<1$ by the union bound. Scan at most $q$ values of $x$ and retain one with every original relation good. The ancillary syndromes are the actual values demanded by the given coupling; QP-SYNDROME solves for all old private bits at those values. For each site restrict **all** $m h'$ coupled output rows to that site's new private inputs. QP-DOT constructs its assigned private values in the joint kernel. Summing these zero private contributions completes the full original coupling. The search takes at most $mq$ evaluations of the original circuit, followed by polynomial binary linear algebra on the displayed system. Thus bounded degree does not hide an exponential witness procedure on these successful succinct presentations.

At $t$ copies retain PO-DELAY's twisted cyclic prescription for the $y_i$, using only the other visible symbols, and prescribe every auxiliary syndrome as zero. Any solution would put each $(x_i,y_i)$ in $R_t$ by QP-SYNDROME. These $t$ points are consecutive along the twisted rotation, where at least one is forbidden. This is a single allowed affine coupling with a missing target. The upper degree bound and explicit obstruction apply even though the resulting output dimension grows with $t$.

## QP-QUADRATIC. Why a dense incomplete quadratic row cannot have this private property

For any quadratic map $F$ from visible and private binary bits to $h$ outputs, fix its visible row and write $G:\mathbb F_2^N\to\mathbb F_2^h$ for the private map. Suppose $G$ misses one value but $|\operatorname{im}G|>2^{h-1}$. There is a homogeneous system of **at most $h$ private equations** and an allowed output that no longer occurs on its kernel. This bound is independent of the number of private bits.

Put $y$ equal to a missed value. Fourier expansion of the equality indicator gives
$$
 0=1+\sum_{\lambda\ne0}(-1)^{\lambda\cdot y}\mathbb E_z(-1)^{\lambda\cdot G(z)}.
$$
For some nonzero $\lambda$ the absolute bias exceeds $2^{-h}$, since $2^h-1$ terms must cancel 1. A scalar quadratic has zero bias if its zero-at-origin part is nonzero on the radical of its polar, by translation cancellation. Otherwise it descends to the nonsingular polar quotient of even dimension $2r$ and its bias has magnitude $2^{-r}$. This follows directly by squaring the bias and averaging the resulting linear derivatives. Hence $r\le h-1$.

A quadratic form on a nonsingular binary $2r$-space has a totally singular subspace of dimension at least $r-1$. For an elementary proof, select a symplectic basis. Each symplectic pair plane is either hyperbolic, containing a singular line, or anisotropic, taking value one on each of its three nonzero vectors. Disjoint anisotropic pairs of planes have a two-dimensional singular diagonal, using any linear isomorphism between the two planes. Use one singular line from each hyperbolic plane and a singular diagonal from each paired pair of anisotropic planes; there is at most one unmatched plane. Lifting to the radical gives a homogeneous subspace of codimension at most $r+1\le h$ on which $\lambda\cdot G$ is constant. The dense row image contains a value with the opposite $\lambda$-bit, which is lost there.

The PO-DELAY density bound for $t\ge4$ gives red density greater than one half in every row and its obstruction yields an incomplete row. QP-SYNDROME's canonical slice also retains at least one forbidden value whenever the source row is incomplete. A quadratic map cannot simultaneously realize such a dense incomplete row and preserve **all** its allowed outputs under arbitrary homogeneous private constraints even at rank $h$. This rules out that proof mechanism for quadratic maps. It does not rule out robust direct powers of a quadratic map by other mechanisms.

For the literal punctured-spread lift there is an additional elementary degree obstruction. On a visible row with two different allowed outputs its private value at the common origin disagrees with at least one of them. On that output's entire assigned $D$-flat, the scalar component detecting this difference is constant away from the origin and different at the origin. Its multilinear Boolean degree on this flat is $D$, by the indicator of the origin. Restriction cannot increase degree. QP-DOT avoids the punctured-flat requirement.

## QP-CUBIC. Degree four is necessary for unlimited private restrictions at fixed output size

For any cubic map with $h$ binary outputs and a dense incomplete private row, some homogeneous subspace of codimension $O(h^2)$ loses a previously attained output. In contrast a family with just two outputs and degree four can retain its entire dense incomplete row under arbitrarily many homogeneous restrictions. This sharp degree threshold concerns row-image preservation as private dimension grows, independently of the delayed-power conclusion.

Write $V$ for the current homogeneous private subspace, initially the full private space. If its image has already lost an allowed value, stop. Otherwise its row image remains dense and omits the same original value. As in QP-QUADRATIC there is a nonzero output functional $\lambda$ for which $P=(\lambda\cdot F)|_V$ has absolute bias greater than $2^{-h}$. If its degree is at most two, the scalar polarization and Witt argument there gives an additional codimension at most $h$ making $P$ constant; this loses a previously attained output. It suffices to handle genuinely cubic $P$.

Let $T(a,b,c)=\Delta_a\Delta_b\Delta_cP(0)$, a trilinear form over $V$. Repeated Cauchy–Schwarz (the $U^3$ bias bound) gives $\mathbb E(-1)^T\ge |\mathbb E(-1)^P|^8$. Hence its binary analytic rank $r=-\log_2\mathbb E(-1)^T$ is less than $8h$. Lampert's Theorem 1.2, published in *Discrete Analysis* 2025, gives a decomposition of this trilinear form as a sum of at most $5r+4\log_2(r+1)+29$ products of a linear form in one argument and a bilinear form in the other two. It applies over $\mathbb F_2$. Intersect the kernels of all its singleton linear factors in the same copy of $V$, whichever of the three argument positions they occupied. On the resulting $V'$ we have $T|_{(V')^3}=0$, so $P|_{V'}$ has Boolean degree at most two (its cubic coefficients are the third differences in a basis). This costs at most $40h+4\log_2(8h+1)+29$ homogeneous restrictions. The space of output functionals whose restrictions have degree at most two contains all previously reduced functionals and now also $\lambda$, which was outside it. Its dimension therefore increases. After at most $h$ such stages the scalar quadratic case applies, proving the claimed bound. Only the existence of the restrictions is asserted. [Lampert, *Slice rank and analytic rank for trilinear forms*, Theorem 1.2](https://arxiv.org/pdf/2404.19704) · [Published article](https://discreteanalysisjournal.com/article/145198-slice-rank-and-analytic-rank-for-trilinear-forms)

Conversely, take independent high-rank private dot products $u,v$ as in QP-DOT and output $(u,1+uv)$. Its image consists of three points in the four-point output space. Every one remains attainable on every homogeneous subspace of codimension $k$ if each dot product uses $k+1$ pairs. This quartic comparison keeps $h=2$ fixed while increasing $k$. The cubic obstruction by itself does not bound the first failing direct power for a growing-output cubic map.

### Finite checks

Run `PYTHONDONTWRITEBYTECODE=1 python experiments/quartic_delayed_powers.py`. It compares every visible/output pattern with complete private-tape enumeration on 26 small circuits (3,216 cases), verifies the zero slice on an inconsistent two-copy system, and constructs complete quartic witnesses for 32 dense affine couplings on a two-visible-bit test relation. The latter tests include 146 constrained nonzero dot products and verify each original coupled equation using all private contributions. All 256 one-row restrictions of the two-output quartic with two dot pairs and 60 two-row restrictions with three dot pairs preserve the three-point image; its exhibited four-coordinate derivative is nonzero in both tests.
