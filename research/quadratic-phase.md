# Which interference sums can a classical algorithm evaluate exactly?

Twelve Boolean variables have 4,096 assignments. For the phase $q=x_0x_1+x_2x_3+\cdots+x_{10}x_{11}$, the executable counter returns **$+64$ in 1,713 coefficient and control operations**, including conversion of the six input monomials. It accounts for every positive and negative contribution symbolically. The general input is a list of constant, linear and quadratic monomials, added modulo two. Repeated terms cancel, and a repeated variable in a product obeys $x_i^2=x_i$. [Lean solver](../PhysicalPnp/QuadraticPhase.lean)

Write the phase as $q(x,y)=xL(y)+R(y)$, where $L$ is affine and $R$ is quadratic. For each fixed $y$, the two signs from $x=0,1$ cancel when $L(y)=1$. When $L(y)=0$ they give $2(-1)^{R(y)}$. A constant $L$ therefore either ends the calculation at zero or doubles the answer for $R$. Otherwise the solver selects the first variable with coefficient one in $L$, solves for it in terms of the remaining variables and substitutes into $R$. Substitution introduces products of affine forms, which remain quadratic. The zero-dimensional base case supplies the sign. Each recursive step either stops or makes exactly one smaller call. See `classify_correct`, `Cut.quad_eval` and `solve_correct`. [Lean proof](../PhysicalPnp/QuadraticPhase.lean)

This gives the exact integer $\sum_x(-1)^{q(x)}$ as zero or a signed power of two. For example, $x$ on two bits gives zero, $xy$ gives $+2$, and $xy+x+y$ gives $-2$. The constant one on zero bits gives $-1$, since there is one empty assignment. The representation stores $1+n(n+1)/2$ Boolean coefficients, and the magnitude of the answer is at most $2^n$. Its expanded binary magnitude fits in $n+1$ bits. [Correctness](../PhysicalPnp/QuadraticPhase.lean) · [Coefficient and output bounds](../PhysicalPnp/QuadraticPhaseCost.lean)

For $s$ sparse input terms and $n$ declared variables, the checked end-to-end work bound is

$$
6(s+1)(n+1)^2+n\bigl(2(n+1)^2+n+6\bigr)+2.
$$

The meter charges traversals and construction of coefficient cells, variable-index steps and elimination control. Each coefficient operation uses a fixed number of Boolean gates. Each intermediate polynomial uses Boolean coefficients. The algorithm stores the growing multiplier as a sign and an exponent at most $n$. The bound is for the executable logical operations on a declared $n$-variable workspace. A physical time estimate would also require a memory and arithmetic implementation. See `evaluate_work` and `magnitude_bound`. [Lean work proof](../PhysicalPnp/QuadraticPhaseCost.lean)

Montanaro gives the quantum circuit correspondence for low-degree phases and explicitly analyzes conditioning a set that meets every cubic term in Proposition 13. Each assignment to that set leaves one quadratic sum, giving $2^k$ branches for $k$ fixed bits. An arbitrary list of cubic terms can require a large such set. The tractable case identifies a concrete physical representation where exact interference can be computed classically, even when the formula for the amplitude has exponentially many summands. [Montanaro’s paper, Sections 2 and 4](https://people.maths.bris.ac.uk/~csxam/papers/lowdegree.pdf)
