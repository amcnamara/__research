# The degree of a restored SAT observation on the actual product fiber

Family 001, December 13 UTC. Working result for `compressing-a-restored-sat-readout-modulo-the-actual-product-fiber`. [Reader](../experiments/compressing_restored_observations_on_a_signed_product_fiber.py) · [Original clause controls](../experiments/check_restored_observations_on_the_signed_product_fiber.py) · [Lean chain calculation](../lean/RestoredProductChain.lean)

**Result.** A signed join can lose its observed variable altogether under radical elimination. The [earlier scalar pullback](isolating-a-measured-word-in-coupled-binary-sat-pairs.md) requires the query to annihilate each of the removed directions. Here we compute an affine basis of *actual complete satisfying assignments* when the intermediate coordinates of the inverse have bounded degree on the residual solutions. The degree condition is decided from the input. Arbitrary individual XOR queries on original boundary **and private** names can then be answered deterministically, with a full Boolean witness for every attainable sign. A missing sign on this list is impossible. This answers one query at a time. The basis need not realize a specified vector of answers to simultaneous queries.

The degree used here is minimum degree over \(\mathbb F_2\) on a specified, generally nonlinear, set. Polynomials can differ off that set. [Gate degree on a cube](which-characteristics-certify-the-degree-of-every-named-gate.md) and [degree on a linear sketch fiber](the-gate-degrees-of-a-sketch-on-one-specified-syndrome.md) use related notions. [PR-COMP](product-readout.md#pr-comp-degree-preserving-composition-and-deterministic-witnesses) already gives real representatives spanning bounded-degree tests on product charts with small dependency components. The extra test here certifies compressibility of successive recovered coordinates before further nonlinear operations, including on cyclic low-cut cores.

## What the algorithm checks

Grant the [private section and hidden factor reader](hidden-quadratic-factors-in-a-shared-sat-sign.md), the signed blocks with one shared boundary list, and the [two-direction cut tables](linear-coupling-between-recovered-quadratic-sat-factors.md). The tree can be supplied or the program uses the measured order. The current code requires each leaf's input and output dimensions and each two-way cut width at most the bit length of the number of names plus triples. It checks these dimensions before tabulation. It also handles the purely affine remainder. A failed interface or width test leaves the question unresolved.

Let \(X\) consist of the solutions \(z\) on the reduced core followed by unrestricted bits for **every** free radical and private choice. Give these bits the order of the [original backtrace](../experiments/centroid_factors_of_refactored_sat_joins.py). They include private choices even when a query mentions only boundary names. The old parametrization is exact, so every point gives one true assignment, and every assignment is represented. If the core is inconsistent, return the empty basis.

For \(x\in X\), let \(E_k(x)\) list all squarefree monomials of degree at most \(k\), including the constant. Fix \(d\ge1\) and obtain points \(R\subset X\) spanning all rows \(E_{2d}(X)\). This uses the following transfer.

* On a leaf take the genuine words in each cell of the count table, in their reduced input coordinates, and keep an independent set of their evaluation rows. Always retain the witnesses generating the chosen rows.
* At a merge each compatible pair of child cells contributes the sums \(x+y\) from the Cartesian product of their lists. Each true pair is compatible because the cells include both input and output syndromes. For fixed \(y\) a degree-\(2d\) polynomial of \(x+y\) has degree at most \(2d\) in \(x\). A polynomial vanishing on the retained sums thus vanishes first on all left points with retained right points and then on every pair. Taking unions and reducing again preserves precisely the same linear equations on evaluation vectors. This proof does not require positions from different factors to be disjoint in the recovered coordinates.
* Take the root cell and cross with each additional free bit, reducing by the same test. In a full affine cube the vectors of weight at most \(2d\) suffice by triangular evaluation on subsets.

Apply each inverse radical step to all the retained points. The initial embedding of \(z\) in the boundary is affine. Each remaining step has the form
\[
 w\ \longmapsto\ w+D\big(J\,\pi Q(w)+H\lambda\big),
\]
where \(Q\) is the quadratic summary, \(\pi\) selects the active equations, \(D\) contains the eliminated directions, \(J\) is the linear section on the relevant image and \(\lambda\) is the current free digit. A section defined only on its image extends linearly to the whole codomain. Every actual point uses the original section. The image extension need never be computed.

Suppose the preceding boundary coordinates have degree at most \(d\) on \(X\). The new ones have degree at most \(2d\) there. On \(R\), test whether every new coordinate column belongs to the column span of the degree-\(d\) evaluation matrix. This is equivalent to testing each dependency among its rows against the packed new words. A successful interpolation agrees everywhere on \(X\), since the difference has degree at most \(2d\) there and \(R\) spans those evaluations. This proves the induction through every step independently of how large the degree would become under formal substitution. At the first failure the program returns a layer, a coordinate and actual parameter points. Their sum kills every degree-\(d\) monomial and detects the stated coordinate. This is a certificate for that degree test, without any assertion about satisfiability of the requested sign.

At the end each private section supplies an affine expression in the boundary, a linear section of a quadratic residue, and linear free choices. Thus every private name has degree at most \(2d\) on \(X\). Restore the full words at \(R\) and check all original signed clauses. Every affine equation on all named bits holding there holds everywhere. Select independent rows after prepending one constant bit. This gives at most one plus the number of names in the answer list, with both inclusions of its affine span proved by actual assignments and the vanishing test.

At input length \(L\) and fixed \(d\) all lists have size \(L^{O(d)}\) before final compression. This includes one Cartesian product of two reduced lists per compatible child entry. The number of cells and merge choices before this enlargement is polynomial by the width check, leaf enumeration costs at most a polynomial under the dimension bounds, and all indices and counts have polynomial bit length. Elimination and literal backtraces give deterministic \(L^{O(d)}\) total work including recognition. The same inverse test applies if a different proved procedure supplies \(E_{2d}\) representatives, for example PR-COMP. The current implementation uses the cut tables. Neither a counting algorithm for filtered words nor a general feasibility algorithm follows.

## A growing difference from ambient degree

Take \(n+1\) independent pairs \(a_i,b_i\), with \(a_i b_i=0\) for \(0\le i\le n\), and start \(x_0=a_0\). For \(1\le i\le n\) introduce
\[
 v_i=x_{i-1}a_i,\qquad x_i=x_{i-1}+v_i b_i+a_i .
\]
The natural circuit on the unrestricted cube has term \(x_0\prod_i a_i b_i\) in \(x_n\). No other term contributes this monomial. The exact ambient degree is \(2n+1\). On every true word \(x_i=x_0+\sum_{j\le i}a_j\), so \(x_i\) has degree one and \(v_i\) degree at most two. [RestoredProductChain.compress and top](../lean/RestoredProductChain.lean) verify the fold on valid pairs and the odd XOR on the \(2n+1\) input cube for all \(n\). Only the full monomial has odd sum on a cube. Lean 4.19.0 at trust zero and warnings as errors reports propext for each theorem. These declarations concern the chain, with the general interpolation argument above.

The signed printer makes an invertible binary change of all \(4n+2\) named coordinates, using private XORs for the old bits. It supplies the scrambled boundary, clauses and queries. Extra products are functional private names. The quadratic parts of the displayed equations and buddy constraints are independent, witnessed by distinct monomials. The pair polars force all \(a_i,b_i\) coordinates of a radical direction to be zero. Each equation for \(v_i\) forces the preceding \(x_{i-1}\) component to be zero and each for \(x_i\) forces the \(v_i\) component to be zero. This leaves only \(x_n\). Elimination drops its defining equation and exposes \(v_n\), then \(x_{n-1}\), and so on. On reversal the still unconstructed tail is a linear section of the constructed prefix, because the quotient by those tail coordinates is exactly that prefix. This remains true under the invertible input change. Consequently the actual intermediate names pass the degree-two test even if the elimination chooses other basis representatives. The old scalar observation reader rejects both the \(x_n\) tap and the tap adding \(a_0+\cdots+a_n\) to it. The first tap attains both signs, the second only zero.

With \(n\ge3\), include a private product \(v_1v_3=a_0a_1a_2a_3\) on the independent-pair fiber. A genuine four-cube with all \(b_i=0\) witnesses degree four. At \(n=3\) the 65 allowed base vectors of Hamming weight at most three span all degree-three tests on the base by subset inversion. They miss every word where this private bit is one. Degree four recovers it. This prices the factor two in this particular final degree bound.

## Checks and limitations

For a cyclic variation retain \(a_0b_0=0\), require \(a_i b_i=a_{i-1}\) on a separate cycle of indices \(1,\ldots,n\) with predecessor of 1 equal to \(n\), and add \(x_{i-1}a_{\mathrm{pred}(i)}\) to the expression for \(x_i\). Cancellation is restored. The unique monomials \(v_i b_i\) remain. The cycle forces either all \(a_i=0\) with all \(b_i\) free, or all \(a_i=b_i=1\). The optional free test adds two independent equalities, one between two private names and one from an extra boundary name to a private copy.

| Steps | Core | Extra free choices | Signed triples | Width | All words | Retained points | Final basis |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | Independent | 2 | 378 | 0 | 324 | 244 | 15 |
| 5 | Independent | 0 | 988 | 0 | 729 | 473 | 19 |
| 5 | Cycle | 2 | 1,057 | 2 | 396 | 239 | 12 |
| 7 | Independent | 0 | 1,774 | 0 | 6,561 | 1,697 | 25 |
| 10 | Cycle | 0 | 3,581 | 2 | 3,075 | 741 | 15 |

The [checker](../experiments/check_restored_observations_on_the_signed_product_fiber.py) independently enumerates the pair choices through five steps, matches all words against the original unranking, compares full named affine spans and tests 64 extra XORs for each of those three controls. Perturbing the first update to use \(v_1 b_2\) instead of \(v_1 b_1\) gives degree three on the subcube in \(a_0,a_1,b_2\). At three and six steps, layer two fails with eight retained witnesses, directly checked by XORing their degree-two evaluations and restoring their literal names.

The earlier [unrestricted restored marker](isolating-a-measured-word-in-coupled-binary-sat-pairs.md) can encode coloring at cut width zero. At degree two its triangle and four-clique both fail in layer two. Their exact sign sets are respectively both signs and zero only. This explains why exceeding the chosen cap leaves a separate decision.
