# Fourier moment tests for all constant-degree XOR extensions

For ordinary signed 3-CNF, a polynomial circuit of reusable binary XOR gates can make a fixed-degree Boolean sum-of-squares relaxation infeasible exactly when a polynomial set of input characters makes an explicit Fourier moment system infeasible. The correspondence allows **arbitrary new raw moments**. A canonical circuit can realize the reverse test at **degree four**, even if the original circuit refuted at a larger fixed degree. Its inputs are the actual source bits. It adds binary XOR definitions only and has depth at most $`\lceil\log_2 q\rceil`$ for $`q\ge1`$ source sites. This strengthens the earlier single-dependency calculation, which excluded zero-loss solutions retaining the old fair marginals. [Four-wire Gram identity](a-degree-four-test-of-shared-xor-gates-on-the-ordinary-gap.md) · [Unrestricted gate extension through degree three](three-moment-extensions-through-arbitrary-reused-xor-gates.md)

Sparse Fourier sums of squares on finite abelian groups and their chordal-cover criteria are established in the work of Fawzi, Saunderson and Parrilo (preprint v1, March 2015, subsequently published in *Mathematical Programming*). Here the additional issue is compiling a moment test into a circuit with one legitimate definition per wire while preserving the localized ordinary SAT predicate. The argument below does not assume a chordal cover. [Primary paper](https://arxiv.org/abs/1503.01207)

## The finite test

Index a Walsh character $`\chi_a(x)=(-1)^{a\cdot x}`$ by $`a\in\mathbb F_2^q`$. Take a set $T$ of such masks containing zero and every singleton $`e_j`$. Let $kT$ consist of all sums of $k$ elements, allowing repetitions, with $`0T=\{0\}`$. For an even total degree $`D=2d\ge4`$, introduce real numbers $`m_a`$ for $`a\in DT`$. Require

```math
 m_0=1,\qquad K_{u,v}=m_{u+v}\quad(u,v\in dT),\qquad K\succeq0 .
```

A source clause $C$ has three distinct sites and forbidden corner $`f_C`$. Set $`\chi_B=\prod_{j\in B}X_j`$ in spin notation and identify $B$ with its mask. For every original clause and every $`\tau\in(D-3)T`$ require

```math
 L_C(\tau)=\frac18\sum_{B\subseteq C}(-1)^{f_C\cdot B}m_{\tau+B}=0 .
```

All these entries belong to $DT$. This is the literal failed-corner indicator multiplied by a character, including its one- and two-site terms. The signed parity syndrome alone does not determine the system. For fixed $D$ the number of entries, matrix indices and equations are polynomial in $q$, $`|T|`$ and the number of ordinary clauses.

**From a circuit to a test.** Given an acyclic affine XOR circuit, compute each wire's sign and input mask bottom-up. Take $T$ to contain these masks as well as the singleton and zero masks. Any feasible Fourier data give a degree-$`D`$ functional on every named spin monomial: multiply its wire signs and read the moment at the sum of the participating masks. For a polynomial of degree at most $d$, aggregate its coefficients at matching masks in $dT$. The value of its square is the quadratic form of $K$ at the aggregated coefficients. Normalization and Boolean reduction hold, and every gate equation maps identically to zero.

Each ordinary row localization through degree $D$ follows from the displayed equations. For the usual total-degree test its multiplier has degree at most $D-3$. In the square-free quotient, a multiplier involving some of the clause's own names takes a fixed sign on the forbidden corner. The remaining outside names number at most $D-3$ whenever the product fits. More generally the eight Fourier terms belonging to different outside supports are disjoint, so cancellation cannot create an additional obligation from a larger outside support. Gate constraints also hold when written as the four clauses forbidding the wrong parity. Thus infeasibility of the original extended circuit implies infeasibility of its induced dictionary test. This direction imposes no restriction on the source moments.

## Compiling a dictionary at degree four

For each $`a\in DT`$ build a wire $`W_a`$ for $`\chi_a`$ by multiplying the corresponding source spins along a fixed balanced binary interval tree on the $q$ sites. The empty product is the scalar one. A one-child interval uses its child's name. A leaf uses its actual source variable. Each two-child merge uses a single new XOR gate. Identical canonical subtrees can reuse their outputs. This makes at most $`(q-1)|DT|`$ gates for $`q\ge1`$. It does not require any extra clause asserting that two different computations agree.

For a positive degree-four named functional, let $`A\sim B`$ mean that two monomials of named degree at most two have the same Gram vector. Each has norm one. Whenever $a,b,c=a+b$ are all named,

```math
                         W_a W_b\sim W_c .
```

At a leaf the two occurrences of the same raw variable cancel, and the assertion holds literally. At an internal interval write the child wires of $a$ as $u,v$ and those of $b$ as $w,z$. The parent wires for $a,b$ are equivalent to $uv,wz$ by their actual gate definitions. By induction the child wires for $c$ are equivalent to $uw,vz$. Applying the four-wire Gram identity gives $`W_aW_b`$ equivalent to the product of the two child wires for $c$, and this equals the parent wire for $c$ in the Gram space. Empty children use the same argument with one as the missing entry. The induction applies at every interval even when several requested masks have overlapping supports. [Product-identity compiler and verifier](../experiments/fourier_moments_on_canonical_xor_trees.py)

Extract $`m_a=M(W_a)`$. For $`u,v\in dT`$ the matrix entry $`m_{u+v}`$ equals $`M(W_uW_v)`$. Positivity of the singleton Gram vectors therefore gives $`K\succeq0`$. For a clause and a shift $`\tau\in(D-3)T`$, use its original named constraint with the *single wire* $`W_\tau`$ as multiplier. Each of its at most four factors in a moment can be grouped into two pairs. Replace each pair by its canonical sum wire in the Gram inner product, then apply the identity to the two resulting singleton wires and test against the constant. This gives exactly $`L_C(\tau)=0`$ in the extracted dictionary. The needed masks contain at most $D$ dictionary summands even when the source shift is dense. Consequently infeasibility of the dictionary implies infeasibility of this particular degree-four circuit extension.

For a fixed $D$, the two implications give a polynomial transformation in each direction between the **existence of an infeasible gate extension** and the **existence of an infeasible dictionary**. The circuits in the two directions may differ. In particular, if an input family has polynomial XOR extensions refuting at any fixed degree at least four, it also has polynomial XOR extensions refuting at degree four. For an odd starting degree one may first increase to the next even degree. The transformations preserve uniform constructibility when the original masks or gates are computed from the input in polynomial time. General Boolean circuits can compute nonlinear functions. No lower bound against unrestricted SAT deciders follows from an obstruction for these character tests.

## Complete dictionary and the hard input

For $`T=\mathbb F_2^q`$, normalized positive semidefiniteness gives an actual distribution. The Walsh vectors diagonalize $`[m_{u+v}]`$, with eigenvalues $`\lambda_x=\sum_a(-1)^{a\cdot x}m_a`$. Thus $`\lambda_x/2^q`$ are nonnegative and sum to one. Fourier inversion recovers every $`m_a`$ as its true expectation. The unshifted constraint on each ordinary row gives zero probability to its forbidden corner. Feasibility is exactly satisfiability. This test uses exponentially many masks in general.

The connected high-girth ordinary NO and its equal-syndrome YES admit the same original low-degree moment table. The quartic circuit on one contradictory dependency excludes its fair pairs. The finite criterion here identifies the remaining question for **all** possible quartic source moments. One must find an input-derived polynomial dictionary infeasible on the original NO, or prove that every polynomial dictionary has a feasible completion on an appropriate negative family. A robust, uniformly chosen dictionary would also need an adequate quantitative infeasibility margin to yield an efficient decision procedure. Neither exact enumeration of the whole group nor refutation of a four-corner parity reprint discharges that obligation.

## How much numerical error survives compilation?

Keep normalization and square-free Boolean indexing exact. Suppose the named quartic Gram matrix has least eigenvalue at least $`-\eta`$, each gate has $`|1-M(XYZ)|\le\epsilon`$, and the absolute error of each source localization with a single named multiplier is at most $`\epsilon`$. For a gate printed with four forbidden atoms, absolute error $`\epsilon_0`$ per unshifted atom suffices with gate error $`8\epsilon_0`$. Set $`B=\sqrt{1+\eta}`$, $`g=\sqrt{2(\epsilon+\eta)}`$, and $E=3(q-1)g$ when $`q\ge1`$. The extracted system satisfies

```math
 \lambda_{\min}(K)\ \ge\ -\eta-|dT|(BE+\eta),\qquad
 |L_C(\tau)|\ \le\ \epsilon+3BE+2\eta .
```

Indeed $`G+\eta I`$ supplies real vectors of norm $B$. The squared distance between indices $P,Q$ is $`2[1-M(P\mathbin{\triangle}Q)]+2\eta\,1_{P\ne Q}`$, so refactoring the same symmetric difference preserves distance. A declared gate in any rotation has distance at most $g$. At a canonical merge name the four children $a,b,c,d$ in row order, the two row parents $A,B'$ and the two column sums $C,D'$. The distance from $AC$ to $bc$ equals that from $Ab$ to $Cc$. Passing through $a$ bounds it by the error of the first row merge plus the left recursive error. The distance from $B'D'$ to $bc$ is bounded by the second row merge plus the right recursive error, passing through $d$. The distance between $AB'$ and $CD'$ equals that between $AC$ and $B'D'$. Including the final output merge costs at most three actual gate errors at this source-tree vertex. Identity merges cost zero. The fixed interval tree on the nonempty union has at most $q-1$ branching vertices. This proves the bound $E$ without a multiplicative loss at each level.

Testing the product identity against the constant changes its raw moment by at most $`BE+\eta`$, where the last term accounts for a changed diagonal entry of the regularization. The extracted matrix is entrywise this close to the principal named singleton matrix, which proves its eigenvalue bound. In a localized term replace each of two pairs inside their inner product and then replace the resulting product against the constant. This costs at most $`3BE+2\eta`$. The eight Fourier coefficients of a failed corner have absolute sum one.

In the other direction, a Fourier matrix with least eigenvalue at least $`-\eta`$ induces a named Gram matrix with least eigenvalue at least $`-N\eta`$, where $N$ counts the named monomials of degree at most $d$. Its quadratic form first aggregates equal masks with signed coefficients, and the squared norm of this aggregation is at most $N$. The gate identities remain exact and the error on each original monomial localization is bounded by the largest error on a shifted row. For polynomial input sizes and fixed degree these estimates transfer inverse-polynomial feasibility tolerances after polynomial rescaling. They provide no lower bound on the infeasibility gap of a given NO.

The exact checker built 1,892 actual XOR gates over five systems through degree eight. It checked 62,320 literal wire values, 11,321 upper-triangular moment entries, 44,072 localized products and 18,686 transfers of genuine degree four. Signed weights with a negative atom gave the predicted negative Walsh eigenvalue; the exact signed-corner and localization comparisons each numbered 13,376. On a separate satisfying source with affine offsets and reused inputs, 480 named polynomial squares agreed with direct evaluation and all 2,112 shifted row expectations vanished. [Reproduce the finite checks](../experiments/check_fourier_moments_on_canonical_xor_trees.py)
