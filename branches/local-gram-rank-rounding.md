# What the rank of a local NAE Gram matrix certifies

Use the bounded-degree signed not-all-equal reduction on $N$ triples, with perfect completeness and at least $gN$ failed triples on NO. Suppose an algorithm supplies a real positive semidefinite matrix $X$ with diagonal one, indexed by all shared Boolean variables. For each triple attach its literal signs to its three rows and columns to obtain its signed principal matrix $`G_e`$. Require that $`G_e`$ lies in the convex hull of the rank-one sign Gram matrices of satisfying triples. All convex combinations here refer to the local triple. A common source word would satisfy all triples at once. [Reduction and gap units](two-plane-projection-choice.md)

The contextual construction gives a rational $X$ of rank at most ten satisfying these local convex requirements on **every** output of an explicit classical SAT gap reduction, including NO inputs. It comes from real four-dimensional observables commuting within each tested context. The following rank test quantifies an additional global requirement. [Construction](contextual-plane-relaxation.md)

## A local determinant and a classical word

Let $`p_{ij}=(1+G_{ij})/2`$ for the three unordered pairs in one signed triple. On any satisfying Boolean pattern exactly one pair is equal. The local convex requirement is precisely $`p_{ij}\ge0,\ \sum p_{ij}=1`$: the $`p`$'s are the weights on the three rank-one Gram matrices (a pattern and its complement have identical Gram). Expanding the determinant, or conjugating the diagonal mixture by the matrix of the three distinct sign columns, gives
```math
                     \det G=16p_{12}p_{13}p_{23}.
```
If this determinant is zero, some signed pair has $`G_{ij}=-1`$. The two corresponding literal vectors in the common Gram matrix are exact negatives. If this happens on every triple, choose one such pair on each. The resulting signed graph equations are simultaneously consistent because following their edges transports nonzero unit vectors as exact equals or negatives. A graph traversal recovers a Boolean assignment satisfying every selected pair and hence every triple. More generally, if fewer than $gN$ triples have positive determinant, this same algorithm satisfies every zero-determinant triple and beats the NO budget.

For a numerical margin, factor the common Gram into unit vectors and choose the signs of their scalar products with one random hyperplane normal. If all three rounded signs are equal, then every pair is equal. The hyperplane probability of equality for a pair with parameter $p$ is $`2\arcsin(\sqrt p)/\pi\le\sqrt p`$. Sorting $`p_1\le p_2\le p_3`$ gives $`p_3\ge1/3`$ and $`p_1^2/3\le p_1p_2p_3`$. Thus
```math
 \Pr[e\text{ fails}]\le\sqrt{p_1}\le (3\det G_e/16)^{1/4}.
```
By concavity of the fourth root, the average expected failure fraction is at most $`(3\overline{\det G}/16)^{1/4}`$. On NO every hyperplane word fails a fraction at least $g$, so **every locally admissible common Gram** obeys
```math
                         \overline{\det G}\ \ge\ \tfrac{16}{3}g^4 .
```
On YES a witness Gram has every determinant zero. A uniform polynomial-time constructor of an explicitly verifiable rational Gram below that bound on every YES would therefore decide SAT deterministically, including when the constructor only supplies a matrix and no rounding procedure. Check the global matrix, all local faces and the determinant threshold by rational arithmetic, and impose the polynomial runtime bound on both outcomes. The test permits each triple to choose any of its three pairs. [Hyperplane rounding](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf)

The fourth-root scaling in the local rounding inequality is necessary. The number of equal pairs of rounded signs is one on a satisfied triple and three on a failed triple. The exact failure probability is therefore $`\sum_i\arcsin\sqrt{p_i}/\pi-1/2`$. At $`(p_1,p_2,p_3)=(s,s,1-2s)`$ it is asymptotic to $`(2-\sqrt2)\sqrt{s}/\pi`$ as $`s\downarrow0`$, while the determinant is $16s^2(1-2s)$. This establishes the local exponent for this rounding rule.

## Testing a supplied operator solution for a usable common state

Let $`A_i`$ be an explicit finite-dimensional Hermitian sign observable for each source variable. Assume that within each NAE triple the three signed observables commute and their joint spectral measure has no monochromatic outcome. A zero value of the normalized trace of the violating projection suffices, since a positive projection of trace zero vanishes. Given any unit vector $`\psi`$, set $`a_i=\langle\psi,A_i\psi\rangle`$ and independently draw a Boolean sign of mean $`a_i`$ at each variable. The expected failure on a triple with signed means $`b_1,b_2,b_3`$ is exactly $`(1+b_1b_2+b_1b_3+b_2b_3)/4`$.

For signed observables $`B_i`$ in a triple, local satisfaction implies $`I+\sum_{i\lt j}B_iB_j=0`$. The three covariances in state $`\psi`$ thus cancel the numerator of the independent-rounding probability. Cauchy–Schwarz bounds the absolute value of each covariance by $`\sqrt{(1-b_i^2)(1-b_j^2)}`$. Summing and applying the arithmetic-geometric mean inequality gives
```math
  \mathbb E[V/N]\le \frac1{4N}
      \sum_i \deg(i)\big(1-\langle\psi,A_i\psi\rangle^2\big).
```
Any common eigenvector immediately gives a satisfying word. At fixed dimension, one can test the more general common-state rounding criterion deterministically: enumerate an inverse-polynomial mesh of the unit sphere, evaluate the displayed exact independent-rounding loss, and fix source bits by conditional expectation. For rational matrices use unnormalized rational grid vectors, dividing expectations by their squared norm. Each signed mean is $2$-Lipschitz on unit vectors in Euclidean norm, so the mesh suffices whenever the best mean loss beats $g$ by a known inverse polynomial. Complex vectors can be represented by their real and imaginary coordinates. The mesh has polynomial size at fixed dimension. The returned Boolean word uses one value per variable and can be scored directly.

Knowing a contextwise perfect operator solution alone supplies neither a low-determinant Gram nor such a state. For example, the canonical model fixes the old Boolean variables to zero. State-dependent independent rounding of these old variables always returns zero in that coordinate convention. The majority-reference decoder in the reduction recovers that same source word because the reference operators are fixed to zero as well. Its native score is consequently bounded below by the original loss of that word, even on a satisfiable input for which all-zero is poor. The outstanding task is to find a Gram or a state-dependent source model with a certified low classical score on every YES, without first supplying a witness.

## A quantum measurement order that produces one genuine word

There is a constructive alternative to independent rounding. On a common $d$-dimensional system start from normalized trace $`\tau(M)=\mathop{\mathrm{tr}}\nolimits(M)/d`$. Measure the source observables projectively, once apiece in a specified order $`1,\ldots,n`$, and keep the resulting classical signs $`s_i`$. In the Heisenberg picture the map for an ignored outcome is
```math
       \Phi_k(B)=(B+A_kBA_k)/2.
```
Writing $`P_\pm=(I\pm A_k)/2`$, this follows by summing $`P_\pm B P_\pm`$. Weighting by the observed sign gives instead $`(A_kB+BA_k)/2`$. The ignored earlier measurements preserve normalized trace. For $`i\lt j`$, the correlation of the *same sequentially sampled word* is therefore
```math
                  \mathbb E[s_i s_j]=
                 \tau\!\left(A_i\Phi_{i+1}\cdots\Phi_{j-1}(A_j)\right).
```
This formula accounts for intervening measurements in other clauses. [Lüders' measurement rule](https://ncatlab.org/nlab/files/Lueders-StateChange.pdf)

Use normalized Hilbert–Schmidt norm $`\|B\|_{2,\tau}^2=\tau(B^*B)`$. Each $`\Phi_k`$ contracts this norm, while $`\|(\Phi_k-I)(A_j)\|_{2,\tau}=\|[A_k,A_j]\|_{2,\tau}/2`$. Telescoping the product of maps, with earlier maps acting on each difference, and using $`\|A_i\|_{2,\tau}=1`$ gives
```math
       \left|\mathbb E[s_i s_j]-\tau(A_iA_j)\right|
              \le \tfrac12\sum_{i\lt k\lt j}\|[A_k,A_j]\|_{2,\tau}.
```
Let $D$ be the sum on the right **without** the factor $1/2$, accumulated over the three unordered index pairs in each of the $N$ NAE tests, preserving repetitions across tests. Literal signs do not affect the norm bound. If the within-context trace laws have average NAE loss $`\nu`$, the sequential word has expected loss fraction at most $`\nu+D/(8N)`$, by the exact three-pair indicator formula. In particular on a gap-NO input any contextwise perfect representation must have $`D\ge8gN`$ in **every** order.

Suppose a uniform polynomial-time construction on all inputs supplied a measurement circuit and an order with $`\nu+D/(8N)\le g-\delta`$ on every YES for known inverse-polynomial $`\delta>0`$. Assume the normalized-trace initial state and all measurements have uniform polynomial-cost quantum implementations with accumulated sampling error at most $`\delta/(2g)`$, including the cost of producing the representation. On YES a single sequential word beats the threshold with probability at least $`\delta/g`$ before that error, by Markov's inequality. On NO the original verifier rejects every word. Repeating and checking the classical words would place SAT in BQP. Thus **under $`\mathrm P=\mathrm{BQP}`$, this construction would give $`\mathrm P=\mathrm{NP}`$**. An estimate of the actual sequential loss can also certify success when the commutator sum is too large. Within-context commutation alone omits the terms that matter here.

If the instruments are instead explicit polynomial-dimensional rational matrices constructed deterministically, their entire sequential expected loss can be evaluated deterministically in polynomial bit time using the pair formula. They also support direct native witness extraction by conditional expectations. Keep the unnormalized postmeasurement state for a prefix, apply the ignored-outcome maps for unobserved positions and the sign-weighted maps for queried future endpoints, and divide by the trace of the prefix state. This evaluates every conditional test mean at positive-probability evidence. Fix each next outcome to a supported value of least conditional expected score. The total rational bit length grows polynomially in the input tables and sequence length. A uniform YES guarantee below $g$ in this explicit model would already give $`\mathrm P=\mathrm{NP}`$ without the quantum premise. The open quantum case requires both a succinct representation that can actually be implemented and a loss or disturbance bound covering every YES of the reduction. [Finite determinant and channel checks](../experiments/contextual_gram_rounding.py)

The padded contextual reduction tests this distinction on every YES as well. In its supplied representation all old bits and all reference bits are measured by $+I$. They give the same fixed sign for every initial state and for every adaptive choice of measurement order. The decoded old word is identically zero and fails the added positive clauses. No choice of state or order in this particular construction beats its advertised native budget, even with optimal completion of the other bits. Any successful quantum constructor on this image must change which shared information it represents or how it produces the classical word. [Padding and threshold](contextual-plane-relaxation.md#what-convexification-loses)

For a fixed order of explicit polynomial-dimensional instruments even a bound on their **mean** is unnecessary when inverse-polynomial mass beats the threshold by a fixed margin. Given a joint query on selected signs, insert the selected projectors at those positions and the ignored-outcome channels elsewhere. Taking the final trace gives the joint probability in polynomial bit time. Prefix evidence works the same way. The verifier-walk theorem then gives deterministic decision and direct native extraction from the robust lower tail, even if most measurement words have large loss. This includes instruments whose hidden matrix dimension grows polynomially rather than staying fixed. [Walk test and native extraction](verifier-walk-marginals.md) · [Forest separator comparison](forest-gap-derandomization.md)

The finite checker tracks one of the actual NAE tests produced by the guarded square. Measuring its three variables consecutively gives zero loss. Inserting the incompatible $IZ$ and $ZI$ observables before its third variable gives loss $1/4$. Across all 120 orders of the five observables, 54 give zero loss, 52 give $1/8$ and 14 give $1/4$. Exact enumeration verifies 1,200 pair correlations and all 120 ordered disturbance bounds. It also tests 91 determinant identities and recovers 1,024 source words by signed propagation on zero-determinant triples. [Checker](../experiments/contextual_gram_rounding.py)
