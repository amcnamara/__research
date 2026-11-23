# Which interference sums can a classical algorithm evaluate exactly?

Twelve Boolean variables have 4,096 assignments. For the phase $q=x_0x_1+x_2x_3+\cdots+x_{10}x_{11}$, the executable counter returns **$+64$ in 1,713 coefficient and control operations**, including conversion of the six input monomials. It accounts for every positive and negative contribution symbolically. The general input is a list of constant, linear and quadratic monomials, added modulo two. Repeated terms cancel, and a repeated variable in a product obeys $x_i^2=x_i$. [Lean solver](../PhysicalPnp/QuadraticPhase.lean)

Write the phase as $q(x,y)=xL(y)+R(y)$, where $L$ is affine and $R$ is quadratic. For each fixed $y$, the two signs from $x=0,1$ cancel when $L(y)=1$. When $L(y)=0$ they give $2(-1)^{R(y)}$. A constant $L$ therefore either ends the calculation at zero or doubles the answer for $R$. Otherwise the solver selects the first variable with coefficient one in $L$, solves for it in terms of the remaining variables and substitutes into $R$. Substitution introduces products of affine forms, which remain quadratic. The zero-dimensional base case supplies the sign. Each recursive step either stops or makes exactly one smaller call. See `classify_correct`, `Cut.quad_eval` and `solve_correct`. [Lean proof](../PhysicalPnp/QuadraticPhase.lean)

This gives the exact integer $\sum_x(-1)^{q(x)}$ as zero or a signed power of two. For example, $x$ on two bits gives zero, $xy$ gives $+2$, and $xy+x+y$ gives $-2$. The constant one on zero bits gives $-1$, since there is one empty assignment. The representation stores $1+n(n+1)/2$ Boolean coefficients, and the magnitude of the answer is at most $2^n$. Its expanded binary magnitude fits in $n+1$ bits. [Correctness](../PhysicalPnp/QuadraticPhase.lean) · [Coefficient and output bounds](../PhysicalPnp/QuadraticPhaseCost.lean)

The exponent also has a lower bound. Each surviving factor of two accounts for removing at most two variables. Starting from $n$ variables therefore gives an integer divisible by $2^{\lceil n/2\rceil}$, including when the gap is zero. The twelve-variable example attains this minimum nonzero magnitude exactly. This is a constraint on the *integer itself* that survives any bijective renaming of assignments. See `nonzero_exponent` and `quadratic_divisibility`. [Lean divisibility proof](../PhysicalPnp/QuadraticPhaseCost.lean)

For $s$ sparse input terms and $n$ declared variables, the checked end-to-end work bound is

$$
6(s+1)(n+1)^2+n\bigl(2(n+1)^2+n+6\bigr)+2.
$$

The meter charges traversals and construction of coefficient cells, variable-index steps and elimination control. Each coefficient operation uses a fixed number of Boolean gates. Each intermediate polynomial uses Boolean coefficients. The algorithm stores the growing multiplier as a sign and an exponent at most $n$. The bound is for the executable logical operations on a declared $n$-variable workspace. A physical time estimate would also require a memory and arithmetic implementation. See `evaluate_work` and `magnitude_bound`. [Lean work proof](../PhysicalPnp/QuadraticPhaseCost.lean)

Montanaro gives the quantum circuit correspondence for low-degree phases and explicitly analyzes conditioning a set that meets every cubic term in Proposition 13. Each assignment to that set leaves one quadratic sum, giving $2^k$ branches for $k$ fixed bits. An arbitrary list of cubic terms can require a large such set. The tractable case identifies a concrete physical representation where exact interference can be computed classically, even when the formula for the amplitude has exponentially many summands. [Montanaro’s paper, Sections 2 and 4](https://people.maths.bris.ac.uk/~csxam/papers/lowdegree.pdf)

## Checked cubic slices

`PhaseSplit.checked` takes the sparse monomials and a permutation that divides the declared variables into $k$ fixed positions and $r$ free ones. It verifies that each input monomial has at most two free factors. A false fixed factor removes a term. Every true fixed factor can be deleted from that term. The solver adds the signed answers of all $2^k$ resulting quadratic phases. A failed cover check returns `none` before branching. The test counts written factors, so a caller can simplify $x^2=x$ first if repeated indices conceal a smaller cover. [Slice and validation proofs](../PhysicalPnp/PhaseSplit.lean)

For $s$ monomials, put $V=2s+\sum_m |m|$ and $B=V+6(s+1)(r+1)^2+r(2(r+1)^2+r+6)+r+7$. The complete charge, including relabeling, checking coverage, preparing the quadratic inputs and summing their answers, is at most $2(V+1)+2^k(B+1)+1$. A logarithmic $k$ in the declared input size gives polynomial logical work. The meter charges one supplied permutation lookup per variable occurrence. The branch magnitude proof bounds a sum over $2^j$ leaves by $2^{r+j}$, so binary addition throughout uses at most $r+k+1$ magnitude bits. The implementation builds each assignment as a stack of Boolean values. An indexed request to that stack can cost up to $k+1$ ordinary traversal steps. See `checked_work`, `logarithmic_work` and `branches_magnitude`. [Lean work and bit bounds](../PhysicalPnp/PhaseSplit.lean)

For the repository’s CNF compiler, every emitted monomial begins with a gate or output multiplier. Choosing these $g+1$ positions gives an explicit valid cover for every compiled formula with $g$ gate records, including every bounded verifier instance. The algorithm returns $2^{g+1}$ times the exact number of satisfying assignments. On a total bounded verifier, that count equals the number of accepting certificates. The number of branches for this generic choice grows as $2^{g+1}$. Smaller covers can be tested against the emitted clauses. [Compiler and verifier theorems](../PhysicalPnp/PhaseSplit.lean)

| Compiled input | Chosen cover | Exact gap | Complete logical operations |
| --- | --- | ---: | ---: |
| $x_0\lor x_1$ | Original variable 0 among 9 phase variables | 48 | 2,409 |
| $x_0\land\neg x_0$ | Variable 1 among 10 phase variables | 0 | 3,131 |

Both examples use two quadratic branches. For the first, three satisfying assignments and the compiler multiplier $16$ account for the observed $48$. For the second, the exact cancellation gives zero. [Executable examples and compiler transfer](../PhysicalPnp/PhaseSplit.lean)
