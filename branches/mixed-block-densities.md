# A uniform sign-density estimator for unions of unrelated binary affine flats

Iteration 27. Given the equations of at most $q$ affine subspaces of the same Boolean cube and a positive rational tolerance $`\epsilon`$, the uniform binary determinant-sign density of their union has a deterministic additive-$`\epsilon`$ estimator in $`f(q,1/\epsilon)\mathop{\mathrm{poly}}\nolimits(L)`$ bit operations, with a computable parameter function. The spaces may overlap and have arbitrary dimension, distinct bases, and arbitrary codimension. The all-affine estimator controls a block that acts through equality or through parity. A block can act through both when different components use different bases. Its cap follows from quadratic uniformity for functions of random binary column spaces. [High-rank isolation and simultaneous types](syndrome-filtered-signs.md) · [Normalization and one-kind cap formulas](affine-sign-estimator.md)

## MB-SHEAR. Quadratic uniformity of a random span

Let $`V=\mathbb F_2^N`$ and $D=V^j$. Suppose $`f:D\to[-1,1]`$ is invariant under invertible column operations on its ordered $j$ vectors and has mean zero. For every $`\eta>0`$ there is a computable $`J(\eta)`$ such that $`\lVert f\rVert_{U^3}\le\eta`$ whenever $`j\ge J(\eta)`$, uniformly in $N$ and $f$. No restriction on the rank of the sampled columns is imposed.

First consider correlation with $(-1)^Q$ for a binary quadratic polynomial $Q$ on $D$. Let $s$ be the rank of its polar bilinear form $L$. The Walsh transform of the phase has support at most $2^s$ and $`\ell^1`$ norm at most $`2^{s/2}`$. Indeed, on each translate of the radical the phase is a fixed character times a constant, which confines its transform to a coset of the annihilator of the radical. Parseval gives the norm bound. The Walsh coefficients of $f$ are constant on column-operation orbits. Every nonzero frequency has orbit size at least $2^j-1$, as one nonzero row of its frequency matrix can be sent to any nonzero row. Hence Parseval and the zero mean bound the low-rank correlation by $`2^{s/2}/\sqrt{2^j-1}`$.

When $`s\ge R`$, choose a nonsingular $`R\times R`$ minor in the coordinate matrix of $L$. Its row and column indices use a set of at most $2R$ of the physical column positions; denote its size by $`\ell`$. Retain these columns as $Y$, and denote the other $`j-\ell`$ columns by $X$. The chosen rows and columns in the minor are vectors $`v_a\otimes e_{k_a}`$ and $`v'_b\otimes e_{k'_b}`$, where the $`v`$'s are standard vectors of $V$ and all the $`k`$'s lie in the $Y$ indices. Apply all shears $`Y\mapsto Y+XG`$ with an arbitrary $`(j-\ell)\times\ell`$ binary matrix $G$. The function $f$ is unchanged pointwise. At fixed $X,Y$, the polar form of $Q(X,Y+XG)$ on $G$ is the pullback of the $`Y\times Y`$ restriction of $L$ under $`G\mapsto XG`$.

Take $2R$ fresh columns $`z_1,\ldots,z_R,z'_1,\ldots,z'_R`$ of $X$. The minor obtained by replacing $`v_a,v'_b`$ by $`z_a,z'_b`$ in the preceding display is a polynomial of degree at most $2R$ in their independent binary entries, since each entry in the minor is bilinear. It has a nonzero evaluation at the original standard vectors. A nonzero binary Boolean polynomial of degree $d$ is one with probability at least $`2^{-d}`$: split on a variable of a highest-degree monomial and induct on the derivative. Therefore this block of $2R$ columns gives rank at least $R$ on the shear variables with probability at least $`2^{-2R}`$. In fact each matrix entry tested is the polar form evaluated on two individual elementary variables of $G$. The tests on disjoint column blocks of $X$ are independent.

A binary quadratic phase on a space with polar rank $a$ has absolute mean at most $`2^{-a/2}`$, by squaring the mean and averaging its first derivatives. Averaging over the uniform columns and then over all shears proves
```math
  |\mathbb E f(-1)^Q|
  \le 2^{-R/2}+
      (1-2^{-2R})^{\lfloor (j-2R)/(2R)\rfloor}
    \quad(s\ge R,\ j\ge2R).
```
The proof even permits nonzero mean for this high-rank bound.

The global binary inverse theorem for $U^3$ gives an effective $`c(\eta)>0`$ such that any one-bounded function with $U^3$ norm at least $`\eta`$ has absolute correlation at least $`c(\eta)`$ with a quadratic phase. One may take $`\exp(-O(\eta^{-C}))`$, for absolute constants from the quantitative proof. Choose $R$ with $`2^{-R/2}\lt c(\eta)/3`$, then increase $j$ until both displayed correlation bounds are strictly below $`c(\eta)`$. This supplies the claimed computable modulus. This is the only inverse-theorem input. We use its bounded-function version since centering a sign need not give another sign. [Samorodnitsky, Theorem 2.3 and Appendix A](https://arxiv.org/pdf/math/0604353) · [Tulsiani and Wolf, bounded-function statement, Theorem 2.6](https://arxiv.org/pdf/1105.4372)

## MB-DECOUPLE. Two bases and a linear phase with arbitrary slope

For real $`F,G:D\to[-1,1]`$, arbitrary $`h:D\to[-1,1]`$, and an arbitrary function $`K:D\to D^*`$,
```math
 |\mathbb E_{A,Y} F(Y+A)G(Y)h(A)(-1)^{\langle K(A),Y\rangle}|
 \le \lVert F\rVert_{U^3}\lVert G\rVert_{U^3}.
```
Indeed the Fourier coefficient in $Y$ at fixed $A$ is bounded by
$`\lVert F(\cdot+A)G(\cdot)\rVert_{U^2}`$. Average its fourth power. Writing $`\Delta_a F(x)=F(x)F(x+a)`$, independence of $Y$ and $Y+A$ gives exactly
```math
  \mathbb E_{a,b}
   (\mathbb E_z\Delta_a\Delta_bF(z))
   (\mathbb E_y\Delta_a\Delta_bG(y)).
```
By Cauchy–Schwarz this is at most $`\lVert F\rVert_{U^3}^4\lVert G\rVert_{U^3}^4`$. If $F,G$ are invariant under column operations, telescope by replacing each with its own mean. Apply the inequality to the centered function divided by two, using MB-SHEAR on that factor. The error in the signed expectation is at most $`4\eta`$ for $`j\ge J(\eta)`$, uniformly in $h,K$.

## MB-CAP. One block may affect everything else by parity and monochromatic status

Take $`j\ge3`$ sites and $m$ others, with $N=m+j$. At each fixed value of the other bits, allow any Boolean dependence on the parity of the block and the two events that all its bits are zero or all one. For either fixed parity of the multiplicity $j$, the truth function has a unique expression
```math
 w(x,z)=c(z)+d(z)\sum_{i=1}^j x_i+a(z)\mathbf1_{x=0^j}+b(z)\mathbf1_{x=1^j}
```
over $`\mathbb F_2`$. Both nonmonochromatic parities occur for $`j\ge3`$. This expression includes ORs of any number of constraints on the displayed events. Interpret the four coefficient tables as accepting tensors on the other sites.

Condition on the uniform $`N\times2m`$ query columns $H$ of all the other sites. Denote the zero and one columns of the block by $X,Y$ and set $A=X+Y$. The two monochromatic evaluations are signs $F(X)$ and $G(Y)$ from $a,b$, invariant under invertible column transformations, since their $j$ columns enter only through the joint exterior product. The $c$ evaluation uses only $A$. The $d$ evaluation replaces one of the $A$ columns at a time by $`Y_i`$ and sums; it is a linear form on the whole matrix $Y$ at fixed $A,H$. This follows by expanding the sum of exterior products weighted by the Boolean polynomial above. In signed convention the full evaluation is precisely
```math
   F(Y+A)G(Y)h(A)(-1)^{\langle K(A),Y\rangle}.
```
Thus MB-DECOUPLE applies separately at every $H$.

Put $`p_i=\prod_{t=1}^i(1-2^{-t})`$, $`p_0=1`$, $`p_*=\lim p_i>9/32`$, and $`d_a=D(a)/p_m`$, $`d_b=D(b)/p_m`$. For the conditional means $`M_a(H)=\mathbb E_X F(X)`$ and $`M_b(H)=\mathbb E_Y G(Y)`$, AE-AVERAGE gives
```math
 \mathbb E M_a=1-2p_Nd_a,\qquad \mathop{\mathrm{Var}}\nolimits(M_a)\le2^{-j},
```
and likewise for $b$. Indeed a rank-deficient block contributes zero to the binary evaluation and full rank gives the random quotient on the $m$ remaining rows. Replacing both means with their unconditional constants costs at most $`2\cdot2^{-j/2}`$ in the bias by Cauchy–Schwarz, even when multiplied by the remaining conditional series bias. Therefore the total bias $`B_j=1-2D_j`$ differs by at most $`4\eta+2\cdot2^{-j/2}`$ from
```math
    (1-2p_Nd_a)(1-2p_Nd_b)(1-2D_{\mathrm{series},j}(c,c+d)).
```
The last density is that of a single pure parity block with residual tables $c,c+d$.

All three factors have limits as $j$ grows with the same four residual tables; each convergence bound is uniform in $m$ and those tables. The first two differ by at most $`2\cdot2^{-j}/p_*`$ from their limits because $`|p_N-p_*|\le2^{-j}`$. For the last, AE-SERIES gives a limit for $`D_{\mathrm{series},j}/p_N`$ within $`8\cdot2^{-j}`$ and all normalized densities are bounded by $`1/p_*`$. Thus its bias differs from its limit by at most $`2(8+1/p_*)2^{-j}`$. Multiplying uses bounded factors. Converting the bias back to $`D_j/p_N`$ costs at most $`1/(2p_*)`$ on the bias error, plus $`2^{-j}/p_*^2`$ for the changed denominator. In particular replacing any $`j,j'\ge J\ge\max(3,J(\eta))`$ of the same parity changes normalized density by at most $`400(\eta+2^{-J/2})`$. The arbitrary correlations between the rest of the inputs and the block have all been included. [Random quotient variance and series limit](affine-sign-estimator.md)

## MB-UNION. Uniform algorithm

Use SS-ISOLATE to remove redundant components and to return $1/2$ whenever a surviving component has a sufficiently large systematic off-diagonal rank, with the threshold determined by $`q,\epsilon`$. If none survive, return zero. Otherwise use the common refinement of the components' systematic/nonsystematic types and translation bits in SS-TYPES. The number $h$ of nonempty blocks is bounded by a computable function of $`q,\epsilon`$. For each block a given component depends on it through the two monochromatic events or only through parity. Changing a multiplicity while retaining its parity and at least three entries therefore keeps the same boundary relation evaluated on these three events, hence the same four coefficient tables on the other sites. This remains true after shrinking other blocks, since all row and column types were refined simultaneously. For example, if every offset bit on a series block is one, its offset parity is precisely the retained parity of the multiplicity. The equations for the small template can alternatively be evaluated by repeating one chosen site an even number of extra times to restore each old size: the parity, monochromatic status, and all component answers agree.

For $`h>0`$ take $`\eta`$ and $`J\ge\max(3,J(\eta))`$ with $`400h(\eta+2^{-J/2})\le\epsilon`$. Replace every size above $J+1$ by $J$ or $J+1$ of the same parity. MB-CAP and telescoping give normalized error at most $`\epsilon`$. Enumerate the sign density of the resulting relation on at most $h(J+1)$ sites exactly. Return the exact capped density times $`p_n/p_{n'}`$ to restore the original arity. With zero sites, evaluate the empty word directly. All linear elimination, redundancy, template construction, and rational rescaling have parameter times polynomial input cost. The finite exact computation depends only on $`q,\epsilon`$. This also covers existential projections of a supplied bounded union of affine systems by projecting each system before taking the union. It does not recognize a short affine-union presentation hidden in an unrestricted Boolean circuit.

[Finite shear, decoupling, and mixed-sign checks](../experiments/mixed_block_densities.py) · [Filtered affine inputs and isolation checks](syndrome-filtered-signs.md)
