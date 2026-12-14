# A Pfaffian slice of the cyclotomic sign queries

A single affine family of binary matrices, described by m(m+1)/2 random bits, tests every SAT formula on m Boolean variables with success probability greater than 5/12 if satisfiable. On this family a nonconstant sign has density between 5/12 and 7/12. Computing or approximating the density never requires that an algorithm answer an individual sign query. Exact polynomial-time density algorithms below handle one or two supplied binary spinor signatures even after an arbitrary fixed affine congruence restriction. A four-site equality family gives an exponential lower bound for Pfaffian-sum evaluators allowed an average error on the actual queries. The finite statements are unconditional. Interpretation as a sign at 3/4 inherits AZ-DIR. [Cyclotomic scheme, determinant test and analytic hypothesis](cyclotomic-sign-density.md)

## PF-SLICE. The smallest congruence dimension that retains every truth table

For an alternating binary N by N matrix A write p_S(A) for the Pfaffian on principal set S, put p_empty=1 and set odd Pfaffians to zero. A symmetric zero-diagonal binary matrix is alternating. On a binary point its even principal determinant equals its Pfaffian (the determinant is its square). The Pfaffian is the sum of monomials of perfect matchings on S. Distinct even sets have disjoint monomial supports, and all these monomials are multilinear in the independent upper-triangular entries. Consequently the p_S for even S are linearly independent as binary functions.

Duplicate each variable of an ordinary m-variable formula F with an equality clause pair. In the enlarged AZ query matrix use the identity columns for zero choices and the columns of an alternating A for one choices. Expanding a transversal determinant on its identity columns leaves det A[T]. For each original support S, the doubled selection T consists of the e_i and f_i for i∈S. Therefore the actual sign bit becomes the sum of p_T(A) over the satisfying words. In particular for the unrestricted family of duplicated words (equality alone) the answer is Pf(A+J), where J is the fixed perfect matching e_i f_i. In the Pfaffian addition law an omitted index set contributes Pf J equal to one exactly when it consists of whole pairs.

Compress further using an alternating R on m+1 names, the original names and one distinguished name *. Define
```math
 A=A_0+URU^{\mathsf T},\qquad
 U_{e_i}=\mathbf e_i,\quad U_{f_i}=\mathbf e_*,
```
and let A₀ have every off-diagonal entry among f names one, all others zero. In the expansion of p_T(A), the R part must cover every e_i in T and at most one f_i, since any two f rows on that part are identical. The Pfaffian of A₀ on any even collection of f names equals one, as the number of perfect matchings on an even complete graph is odd. For even |S| the only possible shared part uses no f; for odd |S| its one f can be chosen in |S| ways. Thus
```math
 p_T(A)=p_{\tau(S)}(R),\qquad
 \tau(S)=\begin{cases} S,&|S|\text{ even},\\ S\cup\{*\},&|S|\text{ odd}.\end{cases}
```
The map τ is a bijection onto all even subsets of the m+1 names. In particular every arbitrary truth table is preserved without coefficient loss under this *one* affine restriction. The entire H, including all equality clauses, is built with polynomial length from the original formula. Taking R to be a suitable single fixed matrix still gives a parity-hard query: with all off-diagonal entries one every even principal Pfaffian equals one.

The dimension m+1 is optimal in this specified class of compressions. Every substitution A=A₀+URUᵀ with R alternating of order r sends each principal Pfaffian into the span of the 2^(r−1) even principal Pfaffians of R (for r≥1). Indeed the matching expansion splits a Pfaffian of a sum by the subset using each summand. The remaining identity Pf((URUᵀ)[T])=Σ_{|I|=|T|}det U[T,I] p_I(R) follows by expanding the alternating multilinear Pfaffian on the chosen row vectors of U in the standard basis. Thus r≤m leaves a kernel on the 2ᵐ independent source truth bits. A nonzero element of that kernel is a nonempty family that the entire slice misses. Here arbitrary truth tables are allowed for the dimension converse; the result is not a lower bound on instance-dependent SAT algorithms.

## PF-WEIGHT. A sharp minimum distance and a density-only equivalence

Put
```math
                 q_k=\prod_{i=1}^{k}(1-2^{1-2i}),\qquad q_0=1.
```
If f is a nonzero binary sum of principal Pfaffians with largest occurring support size 2k, its probability of returning one on a uniform alternating matrix is at least q_k. To prove this, first fix all entries outside a chosen top 2k by 2k principal block. Expand matchings according to the pairs using block-internal entries. The restricted expression is still a sum of principal Pfaffians of the block, and its top coefficient is one for every outside assignment: a competing term containing this entire block would exceed the chosen maximum. It suffices to handle that block.

Expose its first row v and let B denote the remaining alternating matrix, of order 2k−1. Expansion gives c(B)+v·d(B). For k≥1 every nonzero fixed combination of the 2k−1 entries of d has maximum support size 2k−2 and is a nonzero Pfaffian sum. The top Pfaffian supplies one distinct deletion of B to each derivative, and the lower terms have strictly smaller support (for k=1 the single derivative is one). By induction each such combination is nonzero with probability at least q_{k−1}. Averaging over all combinations, including zero, also gives Pr[d≠0]/2, by orthogonality. Conditional on d≠0 the v average is exactly one half. This proves the factor 1−2^{1−2k}. For the top Pfaffian alone equality holds: choose a first nonzero row, pair its first basis vector to it, and use congruence to expose a uniform alternating block of order 2k−2. The first row is nonzero with probability 1−2^{1−2k}. This also proves the exact density of the equality-only example above. The product through i=3 times 1 minus the sum of the tail is (217/512)(95/96)>5/12, so q_k>5/12 for all k.

In particular the sign on the compressed slice is zero on an unsatisfiable input and has weight at least q_floor((m+1)/2) otherwise. Unless the sign is constant, its complement also satisfies the same bound, giving |density−1/2|<1/12. The two constants correspond exactly to no witnesses and only the all-zero witness, respectively. A deterministic polynomial-time additive 1/8 estimate is equivalent to P=NP, and a randomized polynomial-time such estimate with success probability at least 2/3 is equivalent to NP=RP. For the forward direction compare to 1/4 to decide SAT. In the randomized case amplify BPP decisions on successive prefix restrictions and check the final witness, obtaining RP. For the converse a SAT decider tests existence of a nonzero witness (append a disjunction). If there is one output 1/2; otherwise output the literal truth value F(0). With an RP SAT decider amplify that single decision to the stated success probability. This uses only the requested density, without estimating pointwise labels. As in AZ-BASE the arithmetic interpretation requires AZ-DIR.

## PF-CHART. Exact density for an entire spinor on every affine congruence slice

For even supports, a nonzero binary pure spinor is a signature g with a feasible pivot P (g_P=1) and a binary alternating chart B such that g_S=p_{S△P}(B). The standard pivot change at any other feasible coordinate follows directly by the Pfaffian Schur complement on its invertible principal block, or by swapping occupied and unoccupied axes there. More explicitly, with T=P△P' and blocks B[T]=D, B[T,Tᶜ]=E, B[Tᶜ]=G, replace B by the alternating matrix with diagonal blocks D⁻¹, G+EᵀD⁻¹E and off-diagonal blocks D⁻¹E and its transpose. Principal pivot gives det B'[K]=det B[K△T]/det D (Gaussian elimination), hence the binary Pfaffians agree. The new entries are also uniquely fixed as B'_{ij}=g_{P'△{i,j}} for i≠j. This is the Pfaffian coordinate form of the Grassmann–Plücker conditions. [Orthogonal Grassmann–Plücker coordinates](https://arxiv.org/abs/2601.19830)

Grow a feasible U from P by feasible two-element additions until no such addition exists. In the resulting chart the outside-outside block is zero, so a contributing matching can use no more outside names than deleted U names. Thus this U is a maximum-cardinality feasible set and can be found with polynomially many Pfaffian evaluations. Write C=B'[U], D=B'[U,Uᶜ] and V=[I D] in these coordinates. On any alternating A the single spinor's sign polynomial is exactly
```math
                  \sum_S g_S p_S(A)=\mathop{\mathrm{Pf}}\nolimits(C+VAV^{\mathsf T}).
```
Indeed for S=(U minus I)∪J the coefficient g_S is the sum over K⊆I, |K|=|J|, of p_{I minus K}(C) det D[K,J], by cross matchings to J. This is exactly the coefficient obtained by expanding the right-hand side using Pfaffian addition and the congruence minor formula. Since V has full row rank, VAVᵀ is uniform alternating on U for uniform A. The density is exactly q_{|U|/2}, at any feasible rank, irrespective of how many basis states are supported. The empty signature has density zero.

Now allow an arbitrary given affine congruence restriction A=Ω+P R Pᵀ where R is uniform alternating with otherwise unrestricted order. The resulting event has form Pf(B+W R Wᵀ)=1. On the n-dimensional argument space let F=ker Wᵀ, e=n−dim F, and N=rad(B restricted to F), t=dim N. If N meets rad B nontrivially, that direction is in the radical for every R and the answer is zero. Otherwise the density is
```math
                               q_{(e-t)/2}.
```
To see this, split a nonsingular complement to N in F and eliminate it by Pfaffian Schur complement; all changes to the free block are *fixed* as the perturbation is zero on F. The remaining t radical rows have full-rank fixed pairing to the e freely perturbed directions. Choose bases putting this pairing in the form [I 0]. Those t rows must pair with their t designated partners in every perfect matching. The only remaining matrix is a constant alternating block plus an unrestricted alternating perturbation on e−t independent directions. The eliminated fixed nonzero factors are all one in the binary field. The same elimination constructs for each nonzero slice event a residual subspace W' of the parameter space and a constant form C' such that the event is nonsingularity of R restricted to W' plus C'. It may give W'=0, an identically one event.

**Obtaining a chart from clauses.** On the uncompressed doubled names a single spinor realizes exactly the nonempty subcubes of the original witness words. At any feasible paired pivot, every two-name flip except an entire designated pair has coefficient zero. The binary chart is therefore a disjoint union of pair edges, and its Pfaffians allow precisely independent choices on those active pairs. On the compressed names this restriction is relaxed. For instance imposing disjoint pair equalities on the original bits has spinor coefficient vector ∏(1+e_i∧e_j) with the new apex unused. More generally, given any feasible word w of F, recover the unique candidate chart on the compressed names by testing F only at the single- and double-bit flips of w, namely τ⁻¹(τ(w)△{i,j}). Globally it succeeds exactly when its residual Pfaffian formulas equal F at all inputs. A violating word is a polynomially checkable certificate. Even with the given feasible word, accepting this succinct chart promise is coNP-complete. Add four equal marker bits; at marker zero force all other bits zero, and at marker one require an unrestricted source formula to accept. This is a polynomial CNF for a CNF source. The zero word is always feasible, and all radius-two chart entries there vanish. The candidate is the vacuum; it fails exactly when the source is satisfiable. Thus the cheap local measurements specify a candidate but are insufficient to certify arbitrary SAT by this method.

## PF-TWO. Exact two-spinor density without constructing the exponentially long table

Given two explicit spinors, first perform the preceding reduction on the specified congruence slice. Ignore identically zero terms. A remaining event f_i is nonsingularity of R on a known even-dimensional subspace W_i of dimension n_i after adding a fixed alternating form C_i there. Compute c=dim(W₁∩W₂) and 2d=rank of C₁+C₂ on that intersection. These data and n₁,n₂ suffice for the joint probability.

For alternating forms on an l-space define
```math
 K_l(r,s)=\sum_{\mathrm{rk}(A)=2r}(-1)^{\langle A,Y\rangle},
 \qquad \mathrm{rk}(Y)=2s,
 \qquad \kappa_l(s)=2^{-\binom l2}K_l(l/2,s)\quad(l\text{ even}).
```
Here Y is a dual bivector and the pairing is on the independent upper-triangular coordinates. Change of basis makes the value independent of the representative Y. The normalized Fourier transform of f_i vanishes off ∧²W_i, by summing on the translation kernel. On that subspace it equals the rank coefficient κ_{n_i}(s) times the sign of the fixed translate. Since ∧²W₁∩∧²W₂=∧²(W₁∩W₂) in a simultaneous basis, Parseval yields
```math
  \Pr[f_1=f_2=1]=\sum_{s=0}^{\lfloor c/2\rfloor}
          K_c(s,d)\,\kappa_{n_1}(s)\kappa_{n_2}(s).
```
Therefore the density of the XOR is q_{n₁/2}+q_{n₂/2} minus twice this sum, exactly. Constants are included by dimension zero.

For an elementary polynomial-time computation of the Fourier coefficients let [u choose j]₂ be the Gaussian binomial coefficient, zero for j>u. Sum the characters over pairs consisting of A and a j-dimensional space in its radical. Grouping first by rank, or first by radical containment and then using character orthogonality on the quotient, gives
```math
 \sum_r {l-2r\brack j}_2 K_l(r,s)
       =2^{\binom{l-j}{2}} I_{l-j}(l,s),
```
where I_b(l,s) counts totally isotropic b-spaces of a rank-2s alternating form on the dual l-space. In the second count the annihilator of the proposed j-space must be totally isotropic under Y. Iterate j=l,l−2,… to recover the K_l(r,s) by triangular inversion with leading coefficient one. For t=l−2s sum over the intersection dimension a with the radical:
```math
 I_b(l,s)=\sum_a{t\brack a}_2\,2^{(b-a)(t-a)}
          \prod_{j=0}^{b-a-1}\frac{2^{2s-j}-2^j}{2^{b-a}-2^j},
 \qquad 0\le a\le\min(b,t),\quad b-a\le s.
```
Choose the intersection, then an isotropic space in the nondegenerate quotient by counting ordered orthogonal independent bases, then its lift modulo the chosen radical portion. These integer and rational quantities have polynomial bit length. All the inputs to the two-event formula are obtained by binary elimination on the supplied representations. This exact scalar computation can be used even when the two signatures disagree on an exponential number of words.

The same Fourier coefficients give exact density for arbitrarily many supplied spinors when their *bivector* dependencies have small boundary. For leaf i put L_i=∧²W_i in the single bivector space of the random parameter R. For any index set J compute
```math
 T_J=(\sum_{i\in J}L_i)\cap(\sum_{i\notin J}L_i)
```
by elimination. On a supplied binary tree on the summands, let b be the largest dimension of T_J among its edge cuts. The attainable Fourier excess of any partial tuple in a global zero sum must belong to T_J. For each leaf its bias function (−1)^f has Fourier coefficient δ_{Y,0} minus twice the preceding translated κ at Y∈L_i. Enumerate it only on T_{\{i\}}. At an internal node convolve the child tables, keeping only sums in T_J. At the root the entry at zero is the true overall bias; subtract it from one and divide by two for the density. Character orthogonality proves the recurrence, and it uses at most 4^b polynomially many bit operations per tree node. Explicit denominators are powers of two of total bit length O(Σ_i n_i²); all accumulated integer products and sums have polynomial bit length. A supplied tree and every boundary can be checked on the original matrices. In particular if the L_i form an internal direct sum as a family, elimination detects this without a tree and the bias is exactly ∏_i(1−2q_{n_i/2}). Directness is on bivectors, not on the physical W_i. The two-event algorithm above also covers the case where its single interface has arbitrarily large dimension.

## PF-FOUR. Approximate representation of actual signs needs exponentially many spinors

Keep all work here over F₂. On N names write the vector with coordinates g_S in its exterior basis e_S. The local creation and annihilation operators c_i,a_i insert or remove i when possible and annihilate the other basis states. In characteristic two they act without signs. For any vector g let D_j(g) be the dimension spanned by all operator words of length at most j applied to g, including the empty word. This dimension is subadditive under sums because it is the rank of a linear function of g.

For the vacuum the filtered increments have generating polynomial (1+t)^N. The same holds for every pure-spinor chart. To produce its unshifted vector from the vacuum use the invertible product of 1+B_{ij}c_i c_j for i<j; its expansion is the Pfaffian matching expansion. Each factor conjugates any c or a into their linear span (for instance it adds B_{ij}c_j to a_i), and pivot toggles exchange a_i with c_i. Hence filtered dimensions are preserved. Independent local invertible two-by-two changes on all N occupation bits also preserve these filtered dimensions in characteristic two: I,c_i,a_i span the local trace-zero matrices, which are conjugation-invariant in both directions. Such a local basis change need not preserve parity. For the four-name vector g=1+e_{1234}, first-order operators give eight independent odd basis vectors. Second-order operators supply all six two-name states and can distinguish vacuum from the full state. Its filtered increments are therefore 1,8,7. On tensor products the increments convolve, using bases adapted to each local filtration and the independent operators on separate blocks.

Take the linear-size 2-CNF requiring equality of four source bits in each of m blocks. On the optimal compressed slice its coefficient signature is g^⊗m with an unused vacuum apex. On the uncompressed doubled slice the smaller source of disjoint *pair* equalities already gives g^⊗m. Let r pure even spinors sum to this signature. Subadditivity of all D_j gives the cumulative coefficient inequalities between (1+8t+7t²)^m and r(1+t)^(4m); the common optional vacuum factor (1+t) cancels. Multiply these inequalities by t^j and sum for 0<t<1; summing the filtered dimensions multiplies each generating polynomial by 1/(1−t). Therefore
```math
          r\ge\left(\frac{1+7t}{(1+t)^3}\right)^m .
```
Taking t=2/7 gives (343/243)^m. Allowing arbitrary odd components from locally basis-changed spinors, the observed coefficient vector is their even projection. In characteristic two the projector is I+Σ_i c_i a_i, an operator of filtered degree at most two. Accordingly D_j(Π_even h)≤D_{j+2}(h). The same generating inequality now loses only a factor t², giving r≥(4/49)(343/243)^m even with those independent local changes on every summand.

If a candidate short sum gave different even coefficients, PF-WEIGHT would force its binary query answer to disagree on at least q_floor(N/2)>5/12 of the full uniform alternating queries. Hence the same lower bounds hold for candidate sums with disagreement smaller than that distance, including when they are allowed to ignore the odd component. This concerns computation of individual answers with error averaged over queries. A scalar density estimate does not identify those answers: on this very satisfiable family 1/2 is already an accurate estimate.

Two October preprints independently prove exponential complex Gaussian-rank bounds for this four-site input. Wei–Wu–Liu–Liu, October 1 v1, Proposition 3 and Theorem 12, give c(1−δ²)(343/243)^m for approximate border rank at complex Hilbert-space norm error δ<1. Reardon-Smith, October 2 v1, Theorem 1 gives 8/(9(m+1)) times (27(8+2√7)/256)^m for exact rank, with a norm-approximate extension. Status EXTERNAL-PREPRINT, provided here as antecedents of the operator-rank instrument. Their norm hypotheses do not give the query Hamming-distance claim over F₂. The binary computations above give an independent proof and a bound for arbitrary local binary basis changes. The project's three-site COPY calculation treats a different full-signature task. [Wei et al., Proposition 3](https://arxiv.org/html/2610.02172v1#S1) · [Reardon-Smith, Theorems 1–2](https://arxiv.org/html/2610.03699v1#S1) · [Three-site gauged COPY](gauged-fanout-signatures.md)

Run `python3 experiments/pfaffian_sign_density.py`. It exhausts every nonzero Pfaffian-sum word through dimension five, 16,932 compressed-support identities, 72 explicit spinor restrictions and exact density predictions, all 1,024 four-mode pivot charts for the filtration, and 63 exact joint-event Fourier predictions against exhaustive ambient parameters. [Executable checks](../experiments/pfaffian_sign_density.py)
