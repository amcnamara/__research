# Quadratic shifts separate typical cubic Fourier accuracy from worst-case SAT

Iteration 17. The top homogeneous cubic can be fixed at each input length in the $`P`$ versus NP reformulation. All data of a SAT instance enter only through a quadratic shift of precisely controlled rank. On the other hand an input-independent number gives a constant-factor approximation with high probability under random quadratic shifts of *any* Boolean function. The next norm determines its exact variance. A finite-field family reproduces every fixed number $`k`$ of shift moments with kN random bits, within $`k(k+1)/2`$ bits of a support lower bound for general weighted plane sums. [Fourth moment accuracy and its affine tag construction](cubic-fourier-accuracy.md)

## QT-SHIFT. A fixed third derivative suffices for hardness

At each input length fix a bounded-fan-in circuit verifying a SAT instance $`x`$ and its assignment. Use common variables $`w`$ for its inputs, private witnesses and gate values. The equations $`Q_{i}(w)=0`$ for the gates are fixed; add pins $`w_{i}=x_{i}`$ on the public input bits. In FA-FIBER choose the vector $`L_{i}`$ for this pin to have first component $`w_{i}+x_{i}`$ and all others zero. The only dependence of the resulting cubic on $`x`$ is the quadratic
```math
                  Q_x=\sum_{j=1}^r z_{j,0}\sum_i x_i u_{ij},
```
where the displayed $`u`$ variables are the duals of the pin equations. In particular every pair of distinct $`x,x'`$ gives polar rank exactly $`2r`$ for the difference $`Q_{x}+Q_{x}'`$. At each copy there is a product of two independent linear forms and the variable groups at different copies are disjoint. The input length parameter fixes the entire cubic part, all dimensions and all other coefficients in polynomial time. The varying lower coefficients alone still encode the same nearly exponential multiplicative gap. This shows why an invariant of the third derivative alone cannot decide the required affine query, even if unlimited time is available for that invariant.

There is a sharp general disturbance bound. For a quadratic $`Q`$ of polar $`\mathrm{rank} k`$ and any $`f`$, the fourth moment ratio $`Z(f+Q)/Z(f)`$ lies between $`2^{(-k)}`$ and $`2^{k}`$. In normalized Walsh space multiplication by its phase is a unitary convolution supported on an affine translate of the $`k`$-dimensional image of its polar. Support containment follows by translating along the radical; on that radical $`Q`$ is affine. Therefore the transformation carries the coefficients of each coset of the image into one translated coset with the same squared Euclidean mass. Within a $`2^{k}`$-point coset of squared mass $`M`$ the fourth-power sum lies between $`M^{2}/2^{k}`$ and $`M^{2}`$. Compare cosets and sum. A constant $`f`$ and a quadratic of $`\mathrm{rank} k`$ give equality at the lower end, and reversing their roles gives the upper end. In QT-SHIFT contrasting a no instance and one with at least one witness changes $`\log_{2}Z`$ by at least $`2r-m-1`$. Taking $`r`$ much larger than $`m`$ approaches the largest possible change per unit of rank in this computational reduction.

## QT-PLANE. The exact shift mean and variance

Let $`D=2^{N}`$ and $`\mu=(3D-2)/D^{2}`$. For any Boolean $`f`$ and each two-dimensional linear subspace $`L`$ define $`c_{f}(L)`$ to be the mean, over the translates of $`L`$, of the product of the four values of $`(-1)^{f}`$ on that translate. Write $`p_{L}=a\land b`$ for any basis $`a,b`$ of $`L`$. It is well-defined because every invertible binary two-by-two matrix has determinant one. Distinct planes give distinct exterior vectors since $`p_{L}`$ determines its two-dimensional support. A uniform quadratic $`Q`$ corresponds, up to irrelevant affine terms, to a uniform alternating form $`B`$. Then
```math
        Z(f+Q)=\mu+\frac6{D^2}\sum_{L} c_f(L)(-1)^{\langle B,p_L\rangle}.
```
Indeed $`3D-2`$ ordered direction pairs of a square are dependent and contribute one. There are six ordered bases for each other direction plane. Distinct nontrivial characters of uniform $`B`$ are orthogonal. It follows that
```math
 \mathbb E_Q Z(f+Q)=\mu,\qquad
 \mathop{\mathrm{Var}}\nolimits_Q Z(f+Q)=\frac6{D^2}
                    \left(\|(-1)^f\|_{U^3}^8-\mu\right).
```
For the variance identity use the cube derivative definition: the $`U^{3}`$ eighth power is the mean over $`a,b`$ of the square of the mean signed square in those directions. This gives $`\mu+6D^{(-2)}`$ times the sum of squared $`c_{f}(L)`$. For a cubic each such coefficient is zero or a sign, according as its second derivative has a nonzero linear part or is constant. Its $`U^{3}`$ eighth power depends only on the homogeneous third derivative.

Every Boolean phase has $`Z\ge 1/D`$ by Parseval and Cauchy–Schwarz. Thus the fixed value $`\mu`$ overestimates by a factor at most three, and by Markov the probability it underestimates by a factor exceeding $`C`$ is at most $`1/C`$. For example factor ten succeeds on at least 90 percent of all shifts of every $`f`$. The variance gives further concentration when $`U^{3}`$ is small. This average-case guarantee costs no evaluations of the presented rule. An oracle promised only such average multiplicative accuracy could always give that fixed answer. A reduction extracting SAT solely from that promise would have to work with this uninformative oracle as well.

## QT-DESIGN. Short seeds for all fixed moments

A distribution on quadratic shifts has the same first $`k`$ moments as full uniformity for *every* weighted sum of plane characters if and only if it has zero mean on every nonzero alternating tensor $`p`$ of rank at most $`2k`$. Indeed a product of at most $`k`$ such characters pairs $`B`$ against a sum of at most $`k`$ decomposable tensors. Conversely an alternating tensor of rank $`2r`$ decomposes into $`r`$ wedges of independent pairs by alternating elimination; expand moments with arbitrary real weights, or polarize to extract mixed terms. Use the moments of orders one through $`k`$.

Identify binary input vectors with the field $`K`$ of size $`2^{N}`$. Take $`a_{1},\ldots,a_{k}`$ independently uniform in $`K`$ and use
```math
                      Q(X)=\mathop{\mathrm{Tr}}\nolimits\sum_{j=1}^k a_j X^{1+2^j}.
```
These trace-quadratic families are related to classical Delsarte–Goethals constructions; the application here is to moments of a shifted fourth Walsh norm. [Trace-form constructions and prior work](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3DF812E10C72BD690518513652DAFBD6/S0017089520000191a.pdf/nonbinary_delsartegoethals_codes_and_finite_semifields.pdf)

For $`p=\sum_{i=1}^{r}`$ $`u_{i}\land v_{i}`$ of rank $`2r\le 2k`$ take the $`2r`$ field entries independent over the binary field. Its $`j`$-th response is $`\sum_{i}(u_{i} v_{i}^{(2^j)}+v_{i} u_{i}^{(2^j)})`$. At least one response for $`1\le j\le k`$ is nonzero. Otherwise the same vanishing holds at $`j=0`$ by alternation and at $`-k,\ldots,-1`$ by inverse Frobenius and symmetry. Take the $`2r`$ consecutive exponents $`-r,\ldots,r-1`$. The resulting Moore matrix on the $`2r`$ independent entries is nonsingular: after a common Frobenius change the exponents are $`0,\ldots,2r-1`$, and a nonzero linearized polynomial of ordinary degree at most $`2^{(2r-1)}`$ cannot vanish on the entire $`2r`$-dimensional span. The response equations would force all coefficients (the interchanged $`v_{i},u_{i}`$) to be zero. Nondegeneracy of the trace pairing now cancels the mean of the $`p`$ character over its nonzero response coordinate. Thus the kN-bit family has all required moments. For $`k=1`$ the response for a plane is simply $`xy(x+y)\ne 0`$. For $`k=2`$ the two responses give $`xy(x+y)`$ and its product with $`x^{2}+xy+y^{2}`$, determining the subspace polynomial of that plane.

For $`k\le N`$ take a fixed $`k`$-dimensional space A inside the input vector space. Every alternating tensor in $`A\land V`$ has rank at most $`2k`$. This space has dimension $`kN-k(k+1)/2`$, by counting elementary wedges involving at least one of the first $`k`$ basis vectors. Vanishing of all its nontrivial character means forces the dual projection of the shift distribution to be exactly uniform. Its support must therefore have at least $`2^{(kN-k(k+1)/2)}`$ elements. This lower bound concerns exact moments for all weighted plane sums. It does not assert that every weight system occurs as the plane correlations of a single Boolean function.

The [checker](../experiments/quadratic_twist_moments.py) compares all quadratic shifts in small dimensions with the variance formula, checks rank-distortion inequalities and verifies trace responses on bounded-rank exterior tensors. It tests the fixed-top encoding on explicit private assignments. None of the average-case facts supplies the worst-case estimate required for $`P`$ versus NP.
