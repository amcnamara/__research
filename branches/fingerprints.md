# Additive fingerprints for unions of parallel affine spaces

## Question and model

Can a fixed, short characteristic-two sum detect whether a structured Boolean solution set is empty? Represent the assignment space as an additive hyperplane H of the field K of order 2^(n+1), and fix t outside H. Input sets may be empty or unions of at most r distinct cosets of a common binary subspace V of H. The weights are fixed before seeing V, which can change with the input. Assume n,r ≥ 1. All sums below are in K.

## FP1. A terminal decision fingerprint

For each odd j ≤ r retain the moment

    M_j(S) = ∑_{x∈S} (t+x)^(-j).

Their joint value vanishes exactly on the empty set in the stated family. The fingerprint occupies (n+1)⌈r/2⌉ bits. For r=1 this is optimal among all fixed sums with values in a binary vector space. Every singleton must have nonzero weight and every distinct pair is a binary affine line, so the 2^n weights must be distinct and nonzero.

**Proof.** The subspace polynomial L(X)=∏_{v∈V}(X+v) is additive and has constant derivative c≠0. To see this, start with L(X)=X. Extending the basis by w replaces L by L(X)^2+L(w)L(X), where L(w)≠0. For a nonempty union of s ≤ r distinct cosets with representatives a, put B={L(a)} and Q(Z)=∏_{b∈B}(Z+b). The elements of B are distinct because L has kernel V. The root polynomial of S is Q(L(X)). Taking the logarithmic derivative gives the identity

    ∑_{x∈S} 1/(X+x) = c Q'(L(X)) / Q(L(X)).

At X=t+y the denominator has nonzero constant coefficient. The square-free Q has nonzero derivative of degree at most s−1. The series L(t+y)−L(t) has order one because c≠0. Thus substitution preserves the multiplicity of the root of Q' at L(t), and the series on the left has order at most s−1. Its coefficient of y^(j−1) is M_j. Some M_j with j ≤ s is nonzero. Since M_(2j) = M_j², an odd-indexed such moment is nonzero. The empty sum gives zero in every coordinate.

**Size lower bound.** Write h=⌊r/2⌋, and take V={0}. All subsets of H of size ≤h have pairwise distinct syndromes in any such binary additive fingerprint: a collision would give a nonempty set of at most 2h points with zero syndrome, via symmetric difference. Thus one needs at least log₂(∑_{j=0}^{min(h,2ⁿ)} binom(2ⁿ,j)) bits. For fixed even r this matches the leading coefficient of n. The single-flat lower bound above works even though this counting argument is trivial at r=1.

**Computational ledger.** Given a field presentation, an explicit basis of V and s distinct coset representatives, one can compute the moments in polynomially many bit operations in n+r. Form L by the recurrence, storing its at most n+1 Frobenius monomials. Form Q densely, compose modulo y^r at X=t+y, and divide power series modulo y^r by an element with invertible constant term. This only addresses evaluation from an explicit coset description. Even the promise of zero or one witness in a succinct formula leaves a computational obligation. On a single witness x the first moment determines x=t+1/M₁. A polynomial-time total algorithm correct under just this promise would imply NP=RP by VV86.

**Instrument and provenance.** FP1 combines affine sum-freedom of reciprocals with truncated power series and binary power sums. The affine base case follows from established work. The parallel-coset multiplicity argument and associated resource comparison were derived here. Priority for the general statement has not been established.

- CARLET24 (ESTABLISHED). In a finite binary field the sum of inverses over each nonempty binary affine subspace avoiding zero is nonzero. Claude Carlet reviews this previous result in the peer-reviewed version of record of December 27, 2024. [Designs, Codes and Cryptography](https://doi.org/10.1007/s10623-024-01531-6)
- VV86 (ESTABLISHED). A polynomial-time algorithm distinguishing formulas with zero and one satisfying assignment, with arbitrary output on the other cases, yields a randomized polynomial-time one-sided-error SAT algorithm. Valiant and Vazirani, journal version, 1986. [Theoretical Computer Science](https://doi.org/10.1016/0304-3975(86)90135-0)

## FP2. One more equation changes the information requirement

Suppose a deterministic summary of an affine k-flat A must answer whether A intersects any supplied affine hyperplane. For distinct affine k-flats A,B choose y∈A outside B. Some linear functional vanishing on the direction of B takes different values at y and a point of B, by extending a basis. The hyperplane through y for this functional intersects A and misses B. Thus every k-flat needs a different summary, regardless of the update algorithm or any additivity of the summary. Counting cosets of k-dimensional linear spaces requires at least

    log₂( 2^(n−k) ∏_{i=0}^{k−1} (2^n−2^i)/(2^k−2^i) )

bits in a fixed-width encoding, which is at least (k+1)(n−k). The product counts ordered independent k-tuples divided by ordered bases per space. Enumeration of k-flats gives the corresponding information-theoretic upper bound up to rounding. This distinguishes a terminal test from a reusable state already on linear systems, where Gaussian elimination does run in polynomial time.

## FP3. Tensor contraction of the weights

Fix H=U⊕W with dimensions a,b. The first-moment weight table, indexed by u∈U and w∈W, has entries 1/(t+u+w). Its rank over K is min(2^a,2^b). For any square submatrix of size d, a left null vector would give R(X)=∑_u λ_u/(t+u+X) vanishing on its d selected columns. The numerator with common denominator has degree at most d−1, so it vanishes identically. The residues at its distinct poles give λ_u=0. No pole is a selected column since t∉H. Thus a sum of separable weights representing this table needs at least 2^min(a,b) terms. This also bounds bilinear reconstruction from field-linear left/right summary coordinates: evaluating on singleton inputs factors the table through the summary dimensions. General nonlinear decoding on singletons admits inexpensive reconstruction by field inversion. FP3 bounds the cost of one specific type of contraction.

## Checks and remaining obligation

Run `python3 experiments/fingerprints.py` to enumerate all representations on four input bits with one through five parallel cosets. The five counts are 307, 765, 1540, 2905 and 5208. In K with modulus X⁵+X²+1, use integer bit patterns for field polynomials and t=16. The set {0,1,13} has M₁=0 and M₃=8. The set {0,1,3,10,15} has M₁=M₃=0 and M₅=20. These examples exclude truncating to j=1 or j=3 at the corresponding values of r.

## FP4. An explicit rank-one alternative from a coordinate matroid

Label the n coordinates from 1 to n. For any solution set S put

    W(x) = ∏_{i:x_i=1} (1+T^i),     Z(S) = ∑_{x∈S} W(x) ∈ F₂[T].

Each weight factors over each variable cut. The degree of the output is at most n(n+1)/2. For a nonempty affine flat A=a+V, the initial exponent of Z(A) equals the sum of the labels in the greedy minimum-weight basis of the coordinate functionals on V. In particular Z(A) is nonzero, with rank-one weights and polynomially many output bits.

**Proof.** Temporarily use distinct indeterminates z_i in place of T^i. The coefficient for a subset I is the parity of the number of x∈A with x_i=1 for every i∈I. Every nonempty fiber of that projection has cardinality 2^(dim V−rank I), where rank I is the dimension of the span of the coordinate functionals indexed by I on V. Thus each contributing I spans the coordinate matroid. Every basis contributes, because a basis projects A bijectively onto all bit strings of its dimension. Let the greedy basis use labels b_1<⋯<b_d, selecting a label whenever its prefix increases rank. Any basis j_1<⋯<j_d satisfies j_h ≥ b_h for all h by the ranks of the prefixes, with strict inequality somewhere if it is a different basis. A proper spanning superset has strictly greater weight than any basis it contains. Hence exactly one contributing monomial has the minimum total weight and its term survives specialization. The empty basis gives the same conclusion for singleton A. This leading exponent depends only on V. Therefore it also survives an odd number of parallel cosets. Two distinct parallel cosets comprise an affine flat over F₂. These two facts prove nonvanishing on every nonempty union of up to three parallel cosets.

**Four-point obstruction.** Pick i<j with k=i+j≤n. A coordinate 2-flat on i,j through zero has weight sum T^(i+j). The line through zero on k has sum T^k. Their symmetric difference {e_i,e_j,e_i+e_j,e_k} gives zero. This example fixes the limit of the one-probe guarantee for arbitrary four singleton cosets.

**FP5. A family of rank-one probes for unions.** Use one output for each J⊆[n] of size ≤h,

    Z_J(S) = ∑_{x∈S} W(x) ∏_{j∈J} x_j.

The coefficients are computed in F₂[T]. Each probe has separable rank one in F₂(T) across any coordinate cut. If S is a nonempty union of ≤r parallel cosets, at least one probe is nonzero for h=⌊log₂ r⌋. If S is a nonempty union of ≤r affine flats in arbitrary directions, h=r−1 suffices. These probes are fixed independently of S, its representation, and the directions of its flats.

For parallel cosets, work with the s distinct points in the quotient by V. If s>1 choose an affine equation splitting the remaining points, and retain the smaller nonempty side. This terminates with one point after at most ⌊log₂ s⌋ choices. The product q of the affine indicator functions lifted to the original space cuts S down to one full coset. For arbitrary flats, prune redundant members from the cover and choose a private point y of a remaining member A. For each other flat, select an affine indicator vanishing there with value one at y, as in FP2. The simultaneous value-one set is an affine space. Its intersection with S is a nonempty affine subspace of A. In either case the product q has Boolean degree ≤h and ∑_{x∈S} W(x)q(x)≠0 by FP4. Expanding q in square-free Boolean monomials implies the required nonzero probe.

The number of probes is ∑_{j=0}^{min(n,h)} binom(n,j), each with degree at most n(n+1)/2. For a disjoint product of variable blocks and a factorized indicator, each probe contracts as the product of block outputs. A general gate joining overlapping variables falls outside this calculation. Computing the aggregate from succinct CNF still includes the zero-or-one-witness decision promise.

**Empirical check.** The same four-bit enumeration tests FP4 for odd s and s=2, and FP5 for every listed parallel-coset union. This adds no reliance on the finite check to the proofs.

**Open transfer.** Can one exploit branch decompositions with explicitly supplied small bases for the spaces of residual functions to compute these rank-one probes, while avoiding full coefficient-space enumeration when the continuation family is restricted? General SAT needs a polynomial bound on the entire contraction work or a different mechanism. No such bound follows from FP4 or FP5. A separate quantitative question is whether polynomially many rank-one probes of polynomial degree in n,r suffice for all unions of r parallel cosets.

## FP6. Removing a four-point collision with degree separation

There is a one-probe improvement for at most five parallel cosets. Put D=n(n+1)/2 and replace each coordinate label i in FP4 by D+1+i. The least weight first minimizes subset cardinality and then the sum of coordinate indices. The degree stays O(n³). The four-point collision in FP4 disappears. The argument also gives a criterion for an arbitrary even number of parallel cosets.

Use the binary group algebra of the additive assignment cube, with basis elements [x] and [x][z]=[x+z]. Write y_i=1+[e_i]. Its elements have unique square-free expansions in the y_i, with y_i²=0, since [x]=∏_{i:x_i=1}(1+y_i) gives the triangular change of basis and dimension 2^n. For a flat A with direction V put C(A)=∑_{x∈A}[x]. If v_1,…,v_d is a basis of V then C(A)=[a]∏_j(1+[v_j]). Its lowest-degree homogeneous term has degree d. In this degree it is the product of the linear forms ∑_i (v_j)_i y_i. The coefficient on any d-subset is the corresponding minor determinant since repeated indices vanish and permanent equals determinant in characteristic two. These nonzero minors are precisely the coordinate bases used in FP4.

For a union S of s parallel V-cosets with representatives a_j, one has C(S)=C(V)∑_j[a_j]. For odd s the lowest homogeneous part equals that of V. For even s, the constant part of the second factor vanishes, and its linear part is the form attached to w=∑_j a_j. If w lies outside V, the lowest homogeneous part of C(S) is the product of d+1 independent linear forms for V and w. Its monomials are exactly the coordinate bases of V+span(w). The condition w∉V is independent of the representatives. The new integer weights first select this lowest homogeneous degree and then select a unique coordinate basis by the FP4 proof. This specialization is a linear map on square-free expansions. It does not assert that substituting powers of T into the group algebra is a ring homomorphism.

It remains to handle even s≤5 with w∈V. Two distinct quotient points have nonzero sum. Four distinct quotient points with zero sum constitute an affine plane: subtract one point, and the other three become two independent vectors and their sum. In the latter case S is itself a flat. This exhausts all cases up to five. For s=6 the lowest homogeneous component can already have more general alternating coefficients. Higher-order probes in FP5 handle that case.

**Characteristic matters.** If the coefficient field can be chosen freely, a prime p>r with p odd gives the constant weight 1: the size of a nonempty union of s≤r parallel V-cosets is s·2^dim V, nonzero modulo p. Even arbitrary sets have exact counts in n+1 bits. FP1–FP6 address the stricter situation in which the surrounding computation supplies characteristic-two sums, possibly with tensor-factorized weights. They have algorithmic relevance only with an efficient way to evaluate this supplied operation. Where a solver already computes positive counts or suitable odd-modulus counts, use those directly.

## FP7. Exact complexity of a single product probe on CNF

For either FP4 or FP6, the language of explicitly encoded CNF formulas G with Z(Sat(G)) nonzero is ⊕P-complete under deterministic polynomial-time many-one reductions. Here the variables are consecutively numbered and their count is polynomial in the formula length.

**Hardness.** Reduce the parity of the number of satisfying assignments of a CNF F. Replace each variable by four consecutive coordinates a,b,c,d. One truth value uses all three nonzero patterns supported on {a,d} and the other uses the three nonzero patterns supported on {b,c}. A four-literal positive clause requires some active coordinate, and four binary negative clauses forbid mixed pairs. Replace each occurrence of an original literal by the two-variable disjunction for its truth value, keeping a CNF of linear size. Write e_i=i for FP4 and e_i=D+1+i for FP6, with D computed for the output variable count. Either truth value in a block has exactly the same weighted sum, since

    (1+T^e_a)+(1+T^e_d)+(1+T^e_a)(1+T^e_d) = 1+T^(e_a+e_d)

and e_a+e_d=e_b+e_c. Call this nonzero polynomial C_i. By factorization across disjoint blocks, the constructed formula G has Z(Sat(G))=(#Sat(F) mod 2)·∏_i C_i. Parity-SAT is ⊕P-complete: the deterministic verifier for a parity machine's witness has a polynomial Boolean circuit, and a CNF encoding of every gate's equivalence gives exactly one auxiliary extension per accepting witness.

**Membership.** The degree of Z is polynomial in the input length. Given an assignment x and a coefficient position j, the coefficient of T^j in W(x) is computable in polynomial time by multiplying the short binomials. The corresponding output bit of Z is the parity of the satisfying x for which the coefficient equals one. To test whether any output bit b_j is one, use the expression 1+∏_j(1+b_j) over F₂. Parity machines implement each sum by choosing a summand and each product by independent successive nondeterministic runs accepting only when every factor accepts. Polynomially many such factors keep each branch polynomial time. This proves the claimed upper bound.

This reduction makes the role of the geometric promise concrete. Four-coordinate gadgets can preserve arbitrary Boolean constraints while making every original solution contribute exactly the same nonzero weight. Their aggregate detects parity. Obtaining even its zero test uniformly in polynomial time on unrestricted CNF would put ⊕P in P.

## FP8. Tensoring zero sums defeats all probes through a prescribed degree

The reduction extends to the simultaneous family of FP5 monomial probes. Fix an integer h≥0 (or supply h in unary). Deciding whether any Z_J(Sat(G)), |J|≤h, is nonzero is ⊕P-hard on unrestricted CNF for FP4 and FP6 weights. For fixed h the language is ⊕P-complete by the membership argument for FP7 with polynomially many coefficient positions and probes.

**Erasure lemma.** Suppose on each of h+1 disjoint blocks a nonempty local domain D_b has zero total weight and individual weights multiply across blocks. Every Boolean monomial of degree ≤h misses a block. Thus its weighted sum over the product D=∏ D_b is zero by factorization. Over a binary coefficient ring, the weighted sums over any subset A⊆D and over D∖A consequently agree for every such monomial. By linearity they agree for every polynomial of Boolean degree ≤h.

**Reduction.** Use as each D_b the six supported patterns from FP7, three per pair. Consecutive quadruples satisfy Z(D_b)=0 at any coordinate offset. For each source variable take h+1 independent such quadruples. Let its true encodings consist of a single distinguished product point p (one particular allowed singleton pattern in each quadruple), and let the false encodings consist of all remaining valid points. Their local weighted sums agree on each monomial of degree ≤h by the lemma. Their common constant signature is W(p)≠0. To translate a source 3-CNF use the local validity clauses from FP7, and replace positive literals by equality to p (a conjunction of coordinate literals), negative ones by inequality (a disjunction). Distributing each resulting source clause into CNF produces O((h+1)³) clauses per source clause and polynomial total bit length. No auxiliary-variable weights enter this translation. Parity-3SAT is complete by using the gate equivalence clauses for fan-in-two Boolean circuits in FP7.

For each query J split its indices among the source-variable blocks. Every local query has degree ≤h and the local contribution is independent of the original truth value. Therefore the whole output vector is the parity of the number of source solutions times the moment vector of the product of the distinguished singleton points. The latter has a nonzero constant coordinate. Size grows polynomially in the number of source variables, input length, and h. If h is varied, the reduction establishes hardness for the problem with h given as a parameter; the upper bound above was only claimed for fixed h. The erasure argument itself uses only bounded-degree probes, independent blocks, characteristic two, and a local weight cancellation.

## FP9. An unconditionally hard scalar bit on the read-twice monotone class

Restrict the inputs of FP4 or FP6 to monotone CNFs with nonempty clauses of width ≤3 and at most two occurrences per variable. Nonvanishing becomes immediate: the all-ones assignment gives the unique term of largest degree, since every weight label is strictly positive. Nevertheless computing the constant coefficient is ⊕P-complete. That coefficient is the parity of the number of models, as W(x) has constant coefficient one.

First reduce parity-3SAT to parity independent set. For each variable introduce a triangle with one vertex for each literal and one slack vertex. Add one vertex per clause, adjacent to the literal vertices that satisfy it. Given the chosen literal vertices, no independent set contains both literals of the same variable. Each slack vertex has two choices if neither literal is chosen, giving cancellation, and one choice otherwise. Each clause vertex has two choices if the clause is unsatisfied and one otherwise. The surviving parity equals the source parity.

Make this graph subcubic. Replace each vertex of positive degree d by d copies in a chain, with one original incident edge per copy. Join consecutive copies by internally disjoint paths of length three. For endpoints assigned bits specifying independent-set membership, a single edge has interaction matrix E with rows (1,1) and (1,0). Over F₂, E³ is the identity, so summing internal assignments implements equality modulo two. The new graph has maximum degree three and the same independent-set parity. Source instances with an empty clause can be mapped directly to a fixed even case, so the graphs used in the construction can be taken to have no isolated vertices.

Finally assign one Boolean variable to each edge and take a positive clause for each vertex containing its incident edge variables. The models are exactly the edge covers. Modulo two, inclusion-exclusion gives the edge-cover parity as a sum over subsets U of vertices forbidden to be covered. For fixed U the eligible edge subsets number 2^k where k counts edges with both endpoints outside U. The term survives exactly when the complement of U is independent. This preserves parity and gives width at most three and at most two occurrences per input. The trivial upper bound for the scalar bit is membership in ⊕P. This proof connects the unconditional numerical problem to the syntactic class of TENSOR-2READ; it uses no arithmetic circuit lower bound. All three reductions are elementary and priority for these modular counting equivalences is not claimed.
