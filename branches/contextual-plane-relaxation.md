# A gap-SAT reduction whose local convex plane tests always pass

There is an explicit polynomial-time transformation of ordinary SAT into bounded-occurrence, signed not-all-equal triples with the following properties, for an absolute $`g>0`$.

1. A YES input has a Boolean word satisfying every triple. On a NO input every word fails at least a fraction $g$ of the triples.
2. On **every** input one can print a real positive-semidefinite correlation matrix of rank at most ten whose restriction to each signed triple is a convex combination of the rank-one sign matrices of satisfying triple assignments.
3. For the same triples, the minimum product objective over correlation matrices, defined below, is zero on YES and at least $g^4$ on NO.

Thus requiring a single global Gram matrix and the *exact local convex hull* of the two zero-cost plane choices cannot distinguish the two cases on this reduction image. The product objective retains the distinction. Existing results already give Boolean constraint systems with a satisfying operator assignment and no satisfying classical assignment, and establish general reductions preserving such gaps. Here a guard on each clause preserves the classical **minimum violation count** while supplying an explicit four-dimensional operator assignment throughout an NP-hard promise image. [Atserias, Kolaitis and Severini on operator assignments](https://arxiv.org/abs/1704.01736) · [Two-plane verifier and its soundness accounting](two-plane-projection-choice.md)

## The guard and the classical loss

Start with the project's bounded-occurrence, perfect-completeness gap-3SAT formula $F$, normalized to $`m\ge1`$ nonempty clauses on three distinct variables. On NO its minimum number of failed clauses is at least $`\gamma m`$ for fixed $`\gamma>0`$. For each clause $C$, introduce nine fresh bits in a $`3\times3`$ square. The six parity requirements have sign product $+1$ on each row and on the first two columns, and $-1$ on the last column, with a Boolean bit $x$ represented by the sign $(-1)^x$. Multiplying the required signs gives $-1$, whereas multiplying the six products of any classical assignment gives one because each entry appears twice. The all-zero bit word fails exactly the last requirement. [Gap construction and normalization](two-plane-projection-choice.md#a-bounded-degree-reduction-preserving-the-raw-minimum)

For each of the four disallowed triples in each context, form the three-literal clause $P$ excluding that triple. Print the 24 clauses $`C\lor P`$. For a fixed assignment of the old variables, a true $C$ incurs zero violations. A false $C$ incurs at least one, with equality attainable by assigning its private square all zeros. Optimizing the private squares therefore reproduces the old loss exactly.

For each resulting six-literal clause $`d_1\lor\cdots\lor d_6`$, introduce three private bits $`h_1,h_2,h_3`$ and print
```math
 (d_1\lor d_2\lor h_1),\quad
 (\neg h_1\lor d_3\lor h_2),\quad
 (\neg h_2\lor d_4\lor h_3),\quad
 (\neg h_3\lor d_5\lor d_6).
```
If all six literals are false, satisfying the first three clauses forces $`h_3=1`$, which fails the last clause. Set $`h_j=\neg(d_1\lor\cdots\lor d_{j+1})`$ to achieve exactly one failure in this case and zero whenever any literal is true. The new 3SAT system has $m'=96m$ distinct-port clauses, bounded occurrences and the same minimum loss.

Apply the existing signed NAE transformation to these $m'$ clauses. For each $`a\lor b\lor c`$ print $`\mathop{\mathrm{NAE}}\nolimits(a,b,s)`$ and $`\mathop{\mathrm{NAE}}\nolimits(\neg s,c,r)`$ with private $s$ and a clause reference $r$. Use the bounded-degree expander on at most $4m'$ reference vertices, with $J$ copies per edge of the complementary NAE pair enforcing equality and $`Jh\ge1`$ for its edge expansion $h$. Each reference that differs from its majority can save at most one clause-gadget failure. The equality tests pay at least one failure per minority reference. For a common reference, complement every bit when the reference is one and optimize the private $`s`$'s. Their minimum loss is then the number of failed 3SAT clauses. Conversely any 3SAT assignment extends at reference zero with its original loss. If $`\Delta`$ is the expander maximum degree, the number of emitted triples satisfies $`N\le(2+4J\Delta)m'`$. Hence one may take $`g=\gamma/[96(2+4J\Delta)]`$. All stages have linear size in $m$ and maintain bounded occurrence. [Reference-gadget proof](two-plane-projection-choice.md#a-bounded-degree-reduction-preserving-the-raw-minimum)

## One explicit matrix on all inputs

In this Mermin–Peres square, adjacent letters denote a tensor product of two entries from the identity and the Pauli matrices $X,Y,Z$.
```math
 \begin{array}{ccc}
 XI& IX& XX\\[0pt]
 IZ& ZI& ZZ\\[0pt]
 XZ& ZX& YY .
 \end{array}
```
These are real symmetric $`4\times4`$ involutions, including $`Y\otimes Y`$. The operators within each row and within each column commute. The product of the first two entries in a row or column equals the third, except in the last column, where $`(X\otimes X)(Z\otimes Z)=-Y\otimes Y`$. The square thus obeys all six parity constraints as operator identities. This is the established contextual parity construction. [Mermin, Physical Review Letters 65, 3373 (1990)](https://doi.org/10.1103/PhysRevLett.65.3373) · [Peres, Physics Letters A 151, 107 (1990)](https://doi.org/10.1016/0375-9601(90)90172-K)

Assign $+I$ to every old variable, independently of its clauses. Give every fresh square the nine displayed observables on the **same** two qubits. For a commuting list of observables, any Boolean function of its bits defines another involution by applying the function to simultaneous sign eigenvalues. Negating a literal negates its observable. Explicitly, the projector for a joint sign string $`\xi`$ is $`\prod_j[(I+\xi_j A_j)/2]`$. The sum of these projectors weighted by the desired output signs computes the new observable exactly.

The six literals of each guarded $`C\lor P`$ commute because the old literals are scalar and the remaining three lie in one row or column. Every joint eigenword satisfies $P$, since the Boolean tuple forbidden by $P$ has the wrong parity in that context. Compute the three prefix bits by the Boolean functions above within this same commuting algebra. All four resulting three-literal clauses thus hold on every joint eigenword of the context. For each one, take the reference observable to be $+I$ (bit zero) and set $`s=\neg(a\lor b)`$ by the same functional calculus. The two NAE tests hold on each eigenword because $`a\lor b\lor c`$ holds there. Assign zero bits to the reference synchronization auxiliaries as well. Each synchronization triple then contains opposite reference literals. This completes the assignment even on a classical NO. Different contexts may use noncommuting operators, while each final triple consists of commuting ones.

For each final variable $i$ with assigned observable $`A_i`$, print the Gram matrix
```math
                 G_{ij}=\tfrac14\mathop{\mathrm{tr}}\nolimits(A_i A_j).
```
This is the Gram matrix of real symmetric $`4\times4`$ matrices $`A_i/2`$ in the Frobenius inner product. It has unit diagonal, is positive semidefinite and has rank at most ten. The displayed matrices have integer entries and the spectral projector formulas use only a bounded number of dyadic operations per auxiliary variable in this construction. The $O(N^2)$ entries are exactly computable with polynomial bit work. For any final signed triple use its three signed observables. The corresponding signed principal matrix equals $`\sum_\xi p_\xi \xi\xi^\top`$, where $`p_\xi=\mathop{\mathrm{tr}}\nolimits(P_\xi)/4`$ is the rank of its joint projector divided by four. The $`p_\xi`$'s sum to one and vanish on monochromatic sign triples. Each local witness is therefore a convex combination of at most four satisfying sign matrices. If unbiased one-bit marginals are also desired, simultaneously flip all three signs with a shared independent fair bit in the local distributions. This preserves every Gram entry and the NAE predicate.

In fact, each triple $e$ admits a convex decomposition of the **whole** global matrix. For every $`P_\xi\ne0`$ of that triple put
```math
        G^{e,\xi}_{jk}
        =\frac{\langle A_jP_\xi,A_kP_\xi\rangle_F}{\mathop{\mathrm{tr}}\nolimits P_\xi}
        =\frac{\mathop{\mathrm{tr}}\nolimits(P_\xi A_j A_k)}{\mathop{\mathrm{tr}}\nolimits P_\xi}.
```
These are real correlation matrices on all variables because $`A_j^2=I`$. Within the signed triple the vectors are the signed multiples $`\xi_j P_\xi`$, giving rank-one matrix $`\xi\xi^\top`$. Averaging with $`p_\xi`$ gives $G$ on every entry by $`\sum_\xi P_\xi=I`$. Choose a simultaneous real orthonormal eigenbasis $`b_1,\ldots,b_4`$. The four equally weighted global Gram matrices of the vectors $`A_i b_\ell\in\mathbb R^4`$ then each have rank at most four and satisfy the local condition. Consequently $G$ belongs to the intersection, over triples $e$, of the convex hulls of the global correlation matrices having one of the two selected costs zero at $e$. The decompositions depend on the measured triple. A decomposition supported on matrices that satisfy every zero-product constraint simultaneously would contradict the NO bound below.

## What convexification loses

For an ordered triple $e=(i,j,k)$, use its literal-signed entries and put
```math
 u_e=(1+G^{\rm lit}_{ij})/2,\qquad v_e=(1+G^{\rm lit}_{ik})/2,\qquad
 Q(G)=N^{-1}\sum_e u_e v_e .
```
On a Boolean rank-one matrix, the two costs are indicators that the indicated pair of literals agrees. Their product is exactly the indicator that all three literals agree. The two zero planes in bit coordinates are $`t_1\oplus t_2=1`$ and $`t_1\oplus t_3=1`$. In three-coordinate correlation space the first zero face has two opposite unit vectors and the free third vector has inner product in $`[-1,1]`$ with the first. This entire segment is the convex hull of the two rank-one sign matrices in that plane. The second zero face has the same description with the roles exchanged. Their joint convex hull is exactly the hull used above. At each triple the convex combination may choose its plane using the outcome of the local joint measurement.

On YES a satisfying rank-one matrix gives $Q=0$. Conversely take any feasible global Gram on a NO, with no local convex restrictions needed. At each triple select the pair with the smaller cost $`w_e=\min(u_e,v_e)`$. A random hyperplane through the origin, applied globally to the vector realization of the Gram, rounds each selected pair to agreement with probability at most $`\sqrt{w_e}`$ by the signed-edge angle bound. Failure of the NAE test implies agreement of that pair. Averaging and applying concavity gives
```math
 g\ \le\ \mathbb E[V_{\rm NAE}/N]
   \ \le\ N^{-1}\sum_e\sqrt{w_e}
   \ \le\ N^{-1}\sum_e(u_e v_e)^{1/4}
   \ \le\ Q(G)^{1/4}.
```
Thus even the explicit globally feasible contextual Gram has $`Q(G)\ge g^4`$ on NO. A uniform procedure finding a correlation matrix below this bound with a certified inverse-polynomial margin on every YES would decide the underlying gap problem if its output and objective are available at that precision. The construction gives an efficient witness for the **local convex** tests on all outputs. Constructing a low-product witness on every YES remains open. [Signed-edge angle bound and finite precision](two-plane-projection-choice.md#an-approximate-selector-and-its-decision-consequence)

**A rounding obstruction on every YES output.** Before guarding, append $m$ all-positive three-literal clauses on private, mutually disjoint sets of fresh variables to the $m$ clauses of $F$. Every original assignment extends to satisfy these clauses, so the absolute minimum is unchanged and the promised NO fraction becomes $`\gamma/2`$ among $2m$ clauses. Construct the contextual Gram as above. All variables of this padded source and all final clause references have the same observable $+I$. Their vectors are identical in **every** representation of this Gram, since their mutual Gram entries are one. Apply any shared bit-valued function to the vectors, allowing the function to depend on the entire instance, the Gram, or shared random bits. The resulting source bits and references all equal some $r$. Relative to the common reference, the decoded source word is identically zero. It fails all $m$ new clauses. By the guard and prefix lower bounds, the rounded NAE word loses at least $m$ triples even with all remaining bits optimized at these fixed source and reference values. This misses the required strict threshold $`\gamma m`$ on every output, including YES. The conclusion covers every hyperplane of the supplied Gram using a common rule for ties. Rounding that assigns distinct outputs to identical vectors using variable-specific information has a different hypothesis.

A commuting measurement of one triple gives an ordinary joint distribution for that triple. The inconsistent parity product prevents combining the six square distributions into one classical word satisfying all six contexts. For the usual two-party constraint-versus-variable consistency check, the maximally entangled state of local dimension four lets one party measure a requested commuting context and the other measure the transposed observable for the requested variable. Their answers on that variable agree with probability one, by the normalized trace identity for this state. This strategy is explicit on both outcomes of the SAT reduction. It establishes no distinction between them as a bounded-error quantum decision procedure. A classical word satisfying many contexts simultaneously is precisely the global object measured by the gap. [Cleve and Mittal on binary constraint system games](https://arxiv.org/abs/1209.2729)

The determinant of each triple Gram provides a separate rounding test on local rank. The finite checker verifies all six square-context measurement laws, 24,576 local Gram entries, all 64 prefix-gadget minima, and 4,096 classical guard costs. Among the 512 square bit assignments, exactly 96 fail one parity requirement, 320 fail three and 96 fail five. [Local Gram rank and rounding](local-gram-rank-rounding.md) · [Exact finite checks](../experiments/contextual_plane_relaxation.py)
