# Comparing determinants to decide exceptional affine offsets

Iteration 6. Fix a strict binary-affine core of m sites of joint normal rank $r=m-1$. It may have any positive clause widths. Choose r assignment coordinates. Let $L_i x+b_i\in T_i$ be the local word, required to be nonzero. Give each bit in $T_i$ an independent formal weight, the coordinates of $u_i\in T_i^*$. For $u=(u_i)$ write $R_{ij}=u_i(L_i e_j)$, $B_i=u_i(b_i)$ and
$$
 T_b(u)=\sum_{x\in\mathbb F_2^r}\prod_i u_i(L_i x+b_i).
$$
Polynomials are over the binary field. Every entry of row i in the matrices below is linear in the private variables $u_i$, so the coefficient of every individual variable in each matrix has rank at most one.

## OD-TRANSLATE. All offset changes have determinantal differences

The formal identity for any two offsets is
$$
             T_b+T_c=\det[\,R\mid B+C\,].
$$
Indeed sum the product of the m linear factors over $(x,t)\in\mathbb F_2^{r+1}$ with offset $b+t(b+c)$. A surviving monomial must involve all $r+1=m$ variables and hence each exactly once. Its coefficient is the determinant in characteristic two; all constant contributions disappear. The two slices of t give the left side.

Moreover $T_b=0$ exactly when the offset rejects. For any feasible x, at each site the binary covectors taking value one on $L_ix+b_i$ span the entire local dual. Rado's formula gives a choice, one per site, whose selected normals have rank r. Their good equations have x as their unique solution. At those binary covectors x contributes one and every other assignment contributes zero. This argument also isolates x within any subset of the feasible assignments. Conversely the zero local word contributes the zero polynomial. Thus the tensors from individual feasible assignments are linearly independent. The identity transports information about a *reference offset*, whose witnesses can be very different from those of the queried offset.

Specifically, suppose for one offset c a polynomial-size rank-one-coefficient determinantal representation of $T_c$ is obtained. Then **all offsets on the same normals** admit deterministic polynomial decision and witness search, including the candidate from AO-CORE. Compare the supplied determinant with $\det[R\mid B+C]$ by Theorem 1.3 of Chatterjee, Ghosh, Gurjar and Raj. Pad with identity blocks to equal matrix sizes if necessary. The algorithm applies over any field and uses a polynomially constructible extension when needed. The formal difference is multilinear in every weight variable. After a nonidentity test, successively specialize each variable to 0 or 1, retaining an unequal pair at each step. Restrictions preserve the rank-one coefficient condition. At the final evaluation the parity of the solutions of one affine system (one selected good equation per site) is one. It therefore has a unique solution, computable by elimination and directly verifiable. No multivariate polynomial is expanded in this algorithm. [STOC 2025 theorem, Section 5](https://www.cse.iitb.ac.in/~rgurjar/papers/PMESTOC25.pdf) · [Offset candidate and known exceptions](affine-offsets.md)

One usable reference is a complete description by independent groups of sites, each giving at most two possible full tuples of local values. Distinct compatible choices give distinct assignments because the joint site map has full column rank. A group with two patterns has tensor $\prod_i a_i+\prod_i c_i$ with $a_i,c_i$ linear in the different site weights. It is the determinant of a matrix with $a_i$ on the diagonal and $c_i$ on the cyclic superdiagonal. The only permutations supported are the diagonal and the full cycle. A one-element group uses the single entry $a_i+c_i$. A singleton pattern uses a diagonal product, and disjoint groups combine by block diagonal sum. Thus reference sets can be exponentially large. If the description is supplied as a promise, correctness requires both inclusion directions. For square zero-deficiency systems a stronger check below verifies completeness without such a promise.

**Square escape test.** Suppose both the joint normal rank and the independent-transversal rank on m sites equal m. After discarding invisible free variables there are exactly m independent assignment coordinates. The full $T_b$ is just $\det R$. Suppose a known subfamily S of feasible local tuples has an explicit rank-one-coefficient determinant for its tensor; one example is the group product just described. Then its equality to the full feasible family is deterministically testable by the same theorem. If unequal, a binary specialization produces an affine fiber with an odd number of members outside S. For the group product S is an affine flat of tuples. It is trivial to check containment of S in the feasible family by testing each local pattern for nonzero values and its entire affine span for membership in $b+\mathrm{im}\,L$. Applying elimination to the specialized affine fiber finds an outside member: if its origin is in S, test its basis translates until one leaves. This gives a polynomial escape algorithm even for exponentially many already accounted-for witnesses. Merely being able to evaluate a proposed reference determinant at a few inputs does not prove it represents the necessary tensor.

## OD-PAIRS. Detecting a determinantal reference from the input coefficients

For each assignment coordinate k form a graph $G_k$ on rows i with $R_{ik}\not\equiv0$. Join distinct i,j when the square cofactor
$$
             M_{ij,k}=\det R_{[m]\setminus\{i,j\},[r]\setminus\{k\}}
$$
is not identically zero. The convention for the empty determinant is one. Each test is a linear/partition matroid intersection: a nonzero cofactor is equivalent to choosing independent normal rows at those sites after deleting coordinate k. This equivalence follows by expanding in disjoint row weights. Over their rational function field, $R$ has column rank r by core matching. Dropping column k leaves rank $r-1$, so the dual of the row matroid of the remaining matrix has rank two. Precisely its two-element bases have nonzero displayed cofactor. Consequently $G_k$ is a complete multipartite graph on its nonloops, with any loops isolated. Its classes, and the minimum number of colors needed for the edge conditions, follow in polynomial time from these pair tests. No factorization over the rational function field is needed.

The zero-offset contribution has the following expansion:
$$
 T_0=\sum_{k=1}^r\sum_{i<j}R_{ik}R_{jk}M_{ij,k}.
$$
A degree $r+1$ monomial surviving binary summation must use every assignment variable, one of them exactly twice. Selecting the repeated variable and its unordered two rows gives the formula without division by two. A constant column g with row-dependent linear entries $g_i=\sum_k t_{ik}R_{ik}$ has determinant with R equal to the same expression weighted by $t_{ik}+t_{jk}$ in each pair. Here “constant column” means constant with respect to x, while the site weights remain formal.

If every $G_k$ is bipartite, give its rows binary colors $t_{ik}$. The expansion now gives $T_b=\det[R\mid B+g]$. In particular the directions admit a genuinely rejecting offset whose site values are $b_i^*=\sum_k t_{ik}L_i e_k$. This also constructs a determinant from the normals alone.

More generally, suppose all but one of the $G_k$ are bipartite and the remaining $G_h$ has at most four parts after removing isolated vertices. Assign its parts distinct labels
$$
          (t_i,a_i,c_i)\in\{(1,0,0),(0,1,0),(0,0,1),(0,1,1)\}.
$$
For every edge, $t_i+t_j+a_ic_j+a_jc_i=1$. Use $t_i$ for the h term of g. The uncovered component of $T_b$ is now the determinant
$$
 D'=\det[\,R_{[r]\setminus\{h\}}\mid (a_iR_{ih})_i\mid(c_iR_{ih})_i\,],
$$
where the first block retains all rows and the indicated columns. Its two final columns expand on unordered row pairs with exactly the missing weight. Hence
$$
                       T_b=\det[R\mid B+g]+D' .
$$
Both matrices have rank-one coefficients. This proves deterministic polynomial-time search in this class, with no prior offset witness, sparsity promise on the solution set, or upper bound on the number of rows touching h. The condition is recognizable relative to the chosen assignment basis, which can be replaced by any supplied invertible change before testing. A raw occurrence bound of two per coordinate except one occurring at up to four sites suffices. Algebraically zero complementary minors may permit many more incidences. In the bipartite case ordinary determinant nonvanishing already suffices.

There is an explicit accounting beyond that threshold. For a graph with p≥2 nonloop parts choose an odd-sized first class of *parts* and put the rest in the other half of a cut (for example take one part first). The remaining intra-half edge weights on the p labels form two clique adjacency matrices. Over $\mathbb F_2$ the rank of a clique adjacency of order s is s for even s and s−1 for odd s. Thus the residual alternating matrix has rank $2\lfloor(p-1)/2\rfloor$. Symplectic elimination writes it as that many divided by two terms $a c^T+c a^T$. Pull each label back to its row class and build one $D'$ as above. Empty graphs require no terms. For a coordinate basis with part counts $p_k$ this gives a sum of one plus $\sum_k\max(0,\lfloor(p_k-1)/2\rfloor)$ explicit rank-one-coefficient determinants for arbitrary $T_b$. A general deterministic identity test for the resulting many-term expression is still required. The count is an upper bound for this construction, without any minimality assertion about other representations.

**Obstruction on the remaining tight-split leaves.** On an unsplit strict core of m≥3 sites, every nonempty set of at most $m-2$ sites has rank at least its size plus one. For any two distinct sites, their complement already has full rank $m-1$. Thus every nonzero assignment variation changes at least three site words, in every basis. Also, on that same complementary set dropping one assignment coordinate lowers every subfamily rank by at most one, so Rado's theorem makes $M_{ij,k}$ nonzero for every pair and coordinate k. Each $G_k$ is therefore a clique on at least three touched rows. The displayed pair expansion has at least $1+r=m$ determinants even after a coordinate change. In particular its two-determinant special case cannot settle any unsplit core of this size. The reference-offset representation is a separate sufficient condition. This explains why reducing the correction count one coordinate at a time does not solve the general residual problem. [Tight-split recursion](tight-core-splits.md)

**Beyond one surplus.** With $m=r+d$, the same cube sum shows that the tensor coefficients as functions of all the offsets have Boolean degree at most d. For any d offset variations $v_1,\ldots,v_d$, the sum of the tensors at all $2^d$ affine combinations is the single determinant whose columns are R followed by the d weighted variations. Sum over the r assignment bits and d switch bits jointly. There are exactly m necessary variables for m factors. At an indexed core whose normal rank is matched by independent representatives this again takes formal zero tensors exactly to rejecting inputs. The upper Boolean degree does not alone give an algorithm to compute the common zero set of the tensor coefficients. In particular the equality algorithm for two determinants is sensitive to the separate site weights: the [two-pass pencil reduction](witness-pencils.md) gives NP-completeness even for two occurrences of each *witness* variable, and its determinant is formally nonzero on every reduced instance.

All statements concern decision over the original binary cube. The algebraic comparison uses a larger field internally but produces checked binary assignments. The [finite experiment](../experiments/offset_determinants.py) compares the decompositions with direct binary evaluation and checks the tight-subset recursion independently.
