# A degree-four test of shared XOR gates on the ordinary signed gap

The original zero-loss moment table has a sharp threshold under reusable binary XOR gates. Degree three survives every finite circuit. At degree four, a uniformly constructed circuit of $`O(s\log s)`$ gates and logarithmic depth prevents any zero-loss functional from retaining even the original first and second source moments. The source is the connected, bounded-occurrence, logarithmic-incidence-girth ordinary 3-CNF family, before either physical printer. The construction retains every original clause and adds only deterministic gate definitions. On the paired YES a genuine satisfying assignment extends through the identical circuit. On the ordinary NO, feasibility at degree four with different source moments remains open. [Degree-three extension for arbitrary XOR circuits](three-moment-extensions-through-arbitrary-reused-xor-gates.md) · [Original moments and equal-syndrome opposite promises](linear-degree-zero-loss-on-the-printed-five-row-gap.md#opposite-promises-with-the-entire-source-moment-fixed)

## An input-derived parity computation

Write $`X_j=(-1)^{x_j}`$ for a variable spin. On ordinary row $e$ the odd-literal equation is $`\prod_{j\in e}X_j=\sigma_e`$, where $`\sigma_e=(-1)^{1+\#\text{ negative literals}}`$. A negative source has no solution to these stronger equations. Gaussian elimination with row provenance finds rows $D$ with even multiplicity at every variable and $`\prod_{e\in D}\sigma_e=-1`$. The elimination basis gives $`r=|D|\le q+1`$ for $q$ used sites. The source expansion implies $`r>\lfloor\beta n\rfloor`$ on the growing hard family. The paired perfect signing has exactly the same scopes and parity right-hand sides. Thus the same elimination and the same circuit apply to both signed inputs.

Make two balanced binary interval trees, one on the selected rows and one on their used columns, padding with empty leaves to powers of two. Denote their heights by $`h_R,h_C`$. For a pair of intervals $I,J$ compute the product of the raw spins on the incidences of $`I\times J`$ in two orders. $H(I,J)$ splits the row interval until it is a singleton, then splits the columns. $V(I,J)$ splits columns first, then rows. An occupied singleton cell reads its actual input spin. An empty rectangle has constant product one. A split with an empty child reuses the other wire. Each remaining multiplication is one binary XOR gate on the two named child spins. A pair of identical inputs is permitted. Both child wires always precede their output. Products can be shared when their unordered input names agree. The construction uses no semantic identifications of different evaluations.

Only occupied rectangles need records. Their number is at most $`3r(h_R+1)(h_C+1)`$, by charging an incidence to pairs of ancestors. For each fixed column interval, row merges with two nonempty children number at most the number of its occupied row leaves. Summed over column intervals this is at most $`3r(h_C+1)`$. Completing the three leaves separately within each row takes at most $2r$ further gates. Transposing the bound gives at most $`3r(h_R+1)`$ horizontal merges and at most $3r$ bottom gates on column fibers. The combined number of distinct gates is therefore at most $`3r(h_R+h_C+4)`$ and their depth is at most $`h_R+h_C`$. This includes every intermediate computation. An ordered dictionary, the two trees and ordinary Gaussian elimination give a deterministic polynomial-time compiler. The optional two gates per unselected source row described below fit the same full-input bound.

## A degree-four identity on named wires

For a normalized degree-four Boolean pseudoexpectation $M$ write $`a\sim b`$ when the degree-at-most-two spin monomials $a,b$ have identical Gram vectors. These vectors have norm one because each Boolean spin squares to one. Thus $`a\sim b`$ exactly when $M(ab)=1$. In particular we can transfer a known equality to **any other factorization of the same square-free inner product** with both indices of degree at most two. Each step is a consequence of degree-four positivity and the equality of moment entries in the Boolean quotient.

An actual gate $z=xy$ gives $M(zxy)=1$ by multiplying its equation by $z$. It yields $`z\sim xy`$, $`zx\sim y`$, and $`zy\sim x`$. Encoding the gate by the four ordinary parity clauses gives the same identity when these clauses are satisfied. If singleton or constant wires $x,x'$ have equal vectors, then $`xy\sim x'y`$, since their inner product reduces to $M(xx')$. Changing both factors one at a time allows multiplication of two known equalities between singleton wires. This accounts for arbitrary reuse and empty children.

The only remaining internal comparison takes four quadrant wires $a,b,c,d$. Suppose

```math
 A\sim ab,\quad B\sim cd,\quad C\sim ac,\quad D\sim bd .
```

Then $`Ab\sim a\sim Cc`$, so $`AC\sim bc`$ by taking the same inner product with the factors interchanged. Likewise $`Bc\sim d\sim Db`$, whence $`BD\sim bc`$. Finally $`AC\sim BD`$ gives $`AB\sim CD`$. Each of these Gram indices uses at most two wire names. The largest single moment involves four names, regardless of the supports of the wires as input functions.

Induct on the sum of the two interval heights. If either interval is a leaf, both orders use the same split and multiplication of the two previous equivalences suffices. In the interior, agreement on each half and quadrant identifies the two horizontal child wires with $A,B$ and the vertical child wires with $C,D$ as above. The four-wire calculation identifies their parents. Thus $`H(I,J)\sim V(I,J)`$ everywhere. At a fixed column all actual input leaves have the same name. Along its row splits, each partial product is equivalent to that name or to one according to its multiplicity modulo two. Every column has even multiplicity on $D$. The column-first root is equivalent to one, hence so is the row-first root.

This calculation has a direct computational proof trace. It stores equalities of Gram indices by transitive closure. Every transfer checks that the two square-free products are identical and that its premise is already in the closure. It uses only the gate list and its reversed port equations as initial equalities. For the odd dependency the degree-three functional gives the row-first root mean $-1$ and the column-first root mean $+1$. Thus its failure at degree four is visible at actual named outputs. [Circuit compiler and Gram verifier](../experiments/degree_four_xor_rectangle_circuits.py)

## What this forces on the ordinary clauses

Let $`W_e`$ be the row-first wire for the three incidences of row $e$. The gate equations imply $`M(W_e)=M(\prod_{j\in e}X_j)`$ at degree four. Indeed the only nontrivial bottom operations multiply two inputs into a wire, then multiply by the third. Test the first equality of Gram vectors against the third input. Put $`p_e=(1-\sigma_e M(W_e))/2`$. For a product of two child wires with desired signs $u,v$, the parent's probability of a sign error is at most the sum of the two child error probabilities. In moment notation the difference is twice the mean of the joint error indicator $(1-uX)(1-vY)/4$. This is a nonnegative mean since the degree-two indicator is its own square in the quotient. The actual row-first root is pinned to one and its desired sign is minus one. Summing the child bounds therefore gives

```math
                          \sum_{e\in D}p_e\ge1 .
```

Write $`S_{e,j}`$ for the spin of the **signed truth bit** on a row, with $+1$ on false, and let $`\ell_e=M\bigl(\prod_{j\in e}(1+S_{e,j})/8\bigr)`$ be its ordinary failed-clause moment. The exact expansion is

```math
  8\ell_e=2p_e+\sum_{j\in e}M(S_{e,j})
                        +\sum_{\{i,j\}\subset e}M(S_{e,i}S_{e,j}).
```

Consequently any degree-four functional satisfying every original ordinary clause must have some signed unary or pair moment of magnitude at least $1/(3r)$. Indeed the sum of the six lower-order terms over the dependency is at most $-2$. This rules out all zero-loss extensions keeping the old fair independent pairs. Conversely, if those moments are kept, the sum of ordinary loss on these $r$ actual rows is at least $1/4$. Naming the parity of each remaining row with at most two gates ensures $`p_e\ge0`$ everywhere. With the fair source marginals this gives total relaxed ordinary loss at least $1/4$ even when the objective merely sums row losses. These are absolute bounds. A refutation of all ordinary zero-loss points on the negative source would need further information about their possible lower-order moments.

On a four-clause encoding that explicitly forbids every wrong parity corner, zero loss on each of the four clauses directly forces $`p_e=0`$. The same circuit then refutes the entire degree-four feasibility problem on an inconsistent parity system. The hard source above has **one** ordinary forbidden corner per scope. Its paired YES has real assignments with different unary or pair moments and satisfies every added definition. Elimination alone cannot distinguish the two promised inputs.

There is also a quantitative limit on adding just the scalar dependency inequalities. Let $g$ be the minimum cardinality of a contradictory dependency. Uniform numbers $`p_e=1/g`$ obey the inequality for *every* such dependency. On each row use total weight $1/g$ uniformly over the even-truth corners and the remaining weight uniformly over the odd ones. Every signed singleton and pair stays fair, the row loss is $1/(4g)$, and the local tables agree on shared sites. Since $`g>\lfloor\beta n\rfloor`$, the total ordinary loss allowed by these scalar inequalities and row tables is $O(1)$ on the growing family, where the true gap is at least $116s/1025$. This example establishes a limit for those projected tests. Feasibility of their numbers as one extended degree-four Gram matrix is a separate obligation.

The circuit reaches the logarithmic depth order necessary to disrupt the old degree-linear functional at constant degree. It supplies a counterexample to carrying that functional unchanged through polynomial gate definitions. A separation of P from NP would require an argument against unrestricted polynomial-time deciders for an NP language. Neither the surviving degree-three table nor the degree-four refutation for a parity encoding gives that transfer.

## Reproduction

The checker tests 1,184 signed eliminations and validates 108,265,472 rectangle equalities on original input assignments. It checks the explicit degree-three root discrepancy and degree-four Gram trace on odd dependencies of 4 to 24 rows of the 651-clause ordinary negative control. The 384-row prism control uses 10,235 distinct gates, including 2,656 with multiple consumers. Its depth is 11 and its largest wire depends on 132 original sites. The four growing controls require 472,847 checked Gram transfers, of which 11,104 use four distinct names. These prism sizes test the circuit and the mathematical certificate. The growing gap claim uses the published high-girth source. [Exact finite and growing controls](../experiments/check_degree_four_xor_rectangle_circuits.py)
