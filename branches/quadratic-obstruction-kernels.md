# Localizing missing quadratic targets and vanishing exterior products

Iteration 10. Fix a quadratic map $`f:V\to\mathbb F_2^h`$ with $`p=\dim V`$. Write $`B_\lambda`$ for the alternating polar of $`\lambda f`$. The essential quadratic dimension of a subsystem is the codimension of the common radical of its polar forms. Choose a complement of that radical. Subtracting affine terms makes every output depend only on the complementary variables. We price two different obstructions. The first is exact for one copy; the second applies to an exterior relation in any input dimension. [Coupled model](quadratic-pair-dichotomy.md) · [Why the one-copy distinction matters](power-obstruction.md)

## QK-HOLE. A missing affine target has a bounded core

If some $f+L$ misses an output, there are $`k\le h`$ independent output combinations with essential quadratic dimension at most $3k(k-1)$ that already exhibit a missing target after an affine perturbation. In particular the existence of any one-block hole is decidable in $`2^{O(h^3)}\mathop{\mathrm{poly}}\nolimits(p,\text{input size})`$, constructively in both the output combinations and a rejecting perturbation when one exists. Conversely a hole on projected outputs lifts to one on the full block.

For a fixed missed target and perturbation restrict to an inclusion-minimal dual output subspace whose projected target is missed, and call its dimension k. Each proper subsystem has some solution for its own projected target. Consider a j-dimensional subspace U in this minimal system. Its joint Boolean indicator has degree at most 2j. Every nonzero degree-d Boolean polynomial has density at least $`2^{-d}`$. One proof chooses a maximum-degree monomial, fixes all other variables arbitrarily and notes that the restricted assignment table has odd total weight. When j=0 the empty conjunction has density one. In the Fourier formula for $2^k$ times the full target density, the U part therefore contributes at least $`2^j2^{-2j}=2^{-j}`$.

Each remaining term has absolute size at most $`2^{-\mathop{\mathrm{rank}}\nolimits(B_\lambda)/2}`$. To see this, square its normalized sign average and sum first in one input after writing the other as its translate. The inner linear character sum is zero outside the radical; its magnitude there is at most one. Since the full target density is zero,
```math
      (2^k-2^j)\,2^{-r/2}\ \ge\ 2^{-j},
      \qquad r=\min_{\lambda\notin U}\mathop{\mathrm{rank}}\nolimits B_\lambda .
```
Consequently $`r\le 2(k+j-1)`$, using evenness of r and $`2^k-2^j<2^k`$. Greedily take a minimizing combination outside the current span, starting at j=0. The sum of the ranks in this basis is at most $3k(k-1)$ and bounds the essential dimension.

For the algorithm enumerate output subspaces, compute their common radical by elimination and keep those satisfying the bound at their dimension. On the chosen complement evaluate the quadratic parts and try every affine perturbation. Any globally missed target remains missed on the complement under its restricted perturbation. Conversely a rejecting perturbation on the complement extends after cancelling all affine dependence on the radical. Arbitrary other output rows may be assigned any perturbation. There are $`2^{O(h^2)}`$ subspaces and at most $`2^{O(k^3)}`$ perturbations and test points at each, giving the stated cost. The Walsh identity also permits direct counting of a *supplied* perturbation in $`2^h\mathop{\mathrm{poly}}\nolimits(p)`$ operations. Here the problem includes finding an unknown perturbation. The density estimate is the classical binary Reed–Muller minimum distance. [Reed–Muller theorem and proof](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/ada-coding-book.pdf)

## QK-WEDGE. A minimal vanishing exterior product lives on finitely many covectors

Suppose $`B_1,\dots,B_k`$ are the polar forms of a k-dimensional output subsystem, their product in $`\Lambda^{2k}V^*`$ vanishes, and the product for every proper independent subpencil is nonzero (an independent output subpencil refers to independence of the chosen output coordinates). Then their common essential quadratic dimension is at most $2k^2(k-1)$. The statement includes a vanishing one-row polar, which costs zero quadratic variables. One can find a minimum-dimensional vanishing subpencil by enumerating output subspaces and computing exterior products. For fixed h all calculations use polynomial time in p. In particular any three-output zero-wedge pencil either contains a vanishing proper subpencil, or has essential dimension at most 36.

Write $`T_i=\bigwedge_{j\ne i}B_j`$. These k forms are linearly independent. The map taking a wedge of output covectors to the product of their two-forms is alternating and multilinear in characteristic two: every two-form squares to zero. Every nonzero (k−1)-vector in a k-space is decomposable, since it is a coordinate wedge in a basis adapted to its dual functional. A dependence would therefore exhibit a vanishing proper subpencil. For k=1 the complementary wedge is the scalar one.

In any fixed input basis choose k coordinate tuples $W$ of size $2(k-1)$ whose row vectors $`(T_i(W))_i`$ are independent. This is possible by the preceding independence. For each tuple form
```math
     B_W=\sum_i T_i(W) B_i,\qquad
     K_W=\{v: B_i(v,w)=0\ \text{for every }i,\ w\in W\}.
```
Evaluating the vanishing full product on $W,v,u$ for $`v\in K_W`$ and arbitrary u pairs v only with u in any surviving term. The result is $`B_W(v,u)=0`$. Equivalently this follows by contracting the zero exterior form and using the exterior product rule. Thus $`K_W\subseteq\mathop{\mathrm{rad}}\nolimits B_W`$ and the rank of $`B_W`$ is at most $2k(k-1)$. The k independent coefficient combinations span the original system, so their rank sum bounds its essential dimension.

For a genuinely nonlinear three-output pencil, a proper zero-wedge subsystem has a one-copy hole by the two-output classification, including the possibility of an affine output row which can be cancelled. All zero-wedge three-output cases with essential dimension greater than 36 therefore give NP-complete coupled feasibility. This bound requires no promise on the number or rank of cross-site affine interactions. Inside dimension 36 it does not supply a finite bound on the number of *copies* needed for a hole. A separate six-variable example passes all one- and two-copy tests despite a zero triple product. [Two-output theorem](quadratic-pair-dichotomy.md) · [Finite verification](../experiments/quadratic_triple_holes.cpp)

The [checker](../experiments/quadratic_obstruction_kernels.py) tests the contraction identity and both kernel constructions on characteristic-two forms. The two arguments prove the bounds for arbitrary dimensions, beyond the sizes of the finite checks.
