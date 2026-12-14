# The exact cost of a false source clause in the two-qubit square

In the guarded Mermin–Peres reduction, each old clause has 192 signed NAE tests. For each of a test's two monochromatic words, choose the best two sites on which to detect it. Sum the resulting joint probabilities over the 384 corners. When all three old literals are false, the compiler truth tables give the following function of the four-dimensional square state $`\rho`$:
```math
 B(\rho)=\sum_{c=1}^6 \big(3p_{c,(1)}+p_{c,(2)}\big).
```
Here $`p_{c,(j)}`$ is the $j$-th smallest of the four probabilities in square context $c$. A true old clause with scalar old variables contributes zero. The two-qubit square can be shared by all the blocks. [Derivation from the printed clauses](measurement-type-construction.md) · [Guard and native soundness](contextual-plane-relaxation.md)

The exact minimum over all density matrices is
```math
 \boxed{\displaystyle
 \beta=\frac{12-3\sqrt2-\sqrt{(4+\sqrt2)^2+4}}{2}
       =0.992778215859\ldots .}
```
A single real product state attains it on every false clause, independently of the literals and the original formula. For scalar old word $w$, the least normalized pair cost over all square states is therefore $`\beta V_F(w)/(2N)`$, where $N$ is the total number of native tests and $`V_F`$ the original number of failed clauses. For globally commuting old observables on a separate factor, the minimum over all joint states is $`\beta\min_{w\ {\rm in\ joint\ spectrum}}V_F(w)/(2N)`$. At any state the same normalized cost is at least $`\beta\,\mathbb E[V_F(w)]/(2N)`$ for the actual old spectral word. The inequality follows by projecting onto old word sectors and using concavity of each minimum, and equality in the minimum is attained using one minimizing word sector and the fixed product state below. Thus optimizing the private square state is fully discharged in this class; the remaining minimization is the original word problem. The class with commutation only inside each old test has a different comparison with old pair costs. [Sector and context-local statements](measurement-type-construction.md)

## Why a single real matrix suffices

All square outcome projectors are real. Only the real part of $`\rho`$ affects the probabilities. It is a real positive semidefinite trace-one matrix and is a mixture of real unit vectors. The function $`3p_{(1)}+p_{(2)}=\min_{a\ne b}(3p_a+p_b)`$ is concave. Consequently the minimum is attained on a real pure state.

The six contexts consist of the following 24 unoriented eigenrays in $`\mathbb R^4`$, with each vector normalized before probabilities are taken.

* The four coordinate axes are one orthonormal basis. The eight lines $`(\pm1,\pm1,\pm1,\pm1)`$, modulo overall sign, form two more bases according to the parity of the number of minus signs.
* The twelve lines $`e_i\pm e_j`$, $`i\lt j`$, form three bases, one for each perfect matching of the four coordinates. Each basis contains the sum and difference on both edges of the matching.

These are the four simultaneous eigenlines in each of the three square rows and three columns, respectively, up to reordering. The relation between the two sets of twelve lines and the 24-cell is classical. The calculation below uses the printed six bases and their individual probabilities. [Aravind, *How Reye's configuration helps in proving the Bell–Kochen–Specker theorem*](https://users.wpi.edu/~paravind/Publications/REYE.pdf)

Use the arrangement of real hyperplanes orthogonal to the 24 lines. All ties between two outcome probabilities in a single basis occur on these hyperplanes: for normalized orthogonal rays $a,b$, equality is the union of $`(a+b)^\perp`$ and $`(a-b)^\perp`$, and both normals are among the 24 directions. On each open region of the arrangement the two selected projectors in each basis are therefore fixed, so $`B(v)=v^\top H v`$ there for one matrix $H$.

Reflection in **every** arrangement hyperplane permutes the six bases. Coordinate and pair normals give signed coordinate permutations. Up to such permutations all other normals are $u=(1,1,1,1)/2$. Reflection $`v\mapsto v-2(u^\top v)u`$ sends a coordinate axis to a four-sign line. A normalized four-sign vector has inner product $`0,\pm1/2`$, or $`\pm1`$ with $u$, so its reflected line is unchanged or becomes an axis. A two-coordinate line is fixed or maps to the complementary two-coordinate line. For the first twelve lines the partition into bases is intrinsic: an axis is orthogonal only to the other axes within this set, and a four-sign line only to the three other lines of its parity. For the second twelve, a line is orthogonal precisely to its partner on the same support and the two lines on the complementary support. Thus reflection preserves the six bases and their summed cost.

Every two open regions can be joined across successive walls by a generic path avoiding intersections of two distinct hyperplanes. The reflection in a shared wall maps one adjacent region to the other, since it preserves the whole arrangement and swaps the sides locally. Hence all region matrices are orthogonally conjugate. This is the real $`F_4`$ reflection arrangement; the argument needs no tabulation of its chambers. On chamber boundaries take limits by continuity. Consequently $`B(v)\ge\lambda_{\min}(H_0)`$ for every unit vector, for any one region matrix $`H_0`$. Conversely $`B(v)\le v^\top H_0v`$ everywhere by the independent minimum defining each summand. Taking a bottom eigenvector proves equality. In particular there is no need to check which chamber contains that eigenvector.

## The minimizing product and the effect of reweighting

At $v=(8,4,2,1)$, normalizing its length has no effect on the choices. Summing three times the least projector and once the next gives
```math
 H_0=\begin{pmatrix}
 2&-2&-1&0\\-2&6&0&-1\\-1&0&7&-1\\0&-1&-1&9
 \end{pmatrix}
 =\begin{pmatrix}4I+2K&-I\\-I&8I+K\end{pmatrix},
 \qquad K=\begin{pmatrix}-1&-1\\-1&1\end{pmatrix}.
```
The two eigenvalues of $K$ are $`\pm\sqrt2`$. On the corresponding two-dimensional factors the remaining matrix is $`\bigl(\begin{smallmatrix}4+2a&-1\\-1&8+a\end{smallmatrix}\bigr)`$. Its smaller eigenvalue increases with $a$, since the difference of the two blocks is positive definite. Taking $`a=-\sqrt2`$ gives the boxed expression. In the printed qubit basis one minimizing unit state is proportional to
```math
      (1,\ 4-2\sqrt2-\beta)\ \otimes\ (1,\ \sqrt2-1).
```
No entangled state of the two square qubits improves this cost.

The region argument extends to any nonincreasing four coefficients multiplying ascending probabilities, since their weighted sum is a minimum over permutations. One may use different coefficient lists on the group of three short-ray bases and the group of three long-ray bases if each group is treated uniformly. In particular the optimum with row multiplier $`u\ge0`$ and column multiplier $`v\ge0`$ is the least eigenvalue of $`u H_{\rm row}+vH_{\rm col}`$, with the two matrices obtained from the same chamber.

Even for six arbitrary nonnegative context weights with fixed total, **uniform weights maximize the minimum block cost**. The minimum is a concave function of the weights. The base-permuting symmetries act transitively on the six bases: coordinate permutations permute the matchings, a four-sign reflection sends the coordinate basis to a diagonal-sign basis, and a coordinate sign change exchanges the two diagonal-sign bases. Finally the block diagonal transformation $`\mathop{\mathrm{diag}}\nolimits(H_2,H_2)`$, $`H_2`$ the normalized two-dimensional Walsh transform, exchanges the two groups. It maps axes to two-coordinate lines, four-sign lines to two-coordinate lines with one nonzero per pair, and the reverse inclusions follow by involution. Orthogonality and the intrinsic partitions preserve the bases. Average a weight vector over the resulting finite permutation action to obtain equal weights. Concavity and invariance give the claim. This optimizes this particular local statistic at fixed total weight. A reweighted reduction's classical soundness budget must be derived for its own printed tests.

The exact control constructs the bases from the square projectors, checks every tied-pair normal and every reflecting permutation, and follows the region matrices from the indicated test vector. It independently checks their characteristic polynomials and selects the lower two-dimensional block. [Square calculation](../experiments/contextual_block_optimum.py)
