# Sign density under affine shortening and binary matroid minors

Iteration 26. Put $`p_n=\prod_{i=1}^n(1-2^{-i})`$ and $`p_*=\lim p_n>9/32`$. For an accepting tensor $T$ on $n$ paired sites write $`d(T)=D(T)/p_n`$. The normalized density of an affine solution set increases under reversing binary matroid deletion or contraction. Large rank of the nonidentity part of a systematic generator then certifies near-maximal density, even for codes with distance two. Another consequence gives the sharp $1/4$ accuracy threshold on arbitrary width-three CNFs. [Classical sign and minimum weight](cyclotomic-sign-density.md) · [Known-model threshold](planted-sign-amplification.md) · [Effective all-affine algorithm](affine-sign-estimator.md)

## AM-REPEAT. Two correlated branches and the sharp unrestricted threshold

Attach $`j\ge1`$ identical copies of one independent free bit to an arbitrary nonempty $m$-bit accepting core. The new size is $N=m+j$. Condition on its $2m$ core columns, viewed as a random map to $N$ dimensions. Pairing the image of the accepting $m$-vector with the ambient volume form supplies an alternating $j$-form. Its success probability $q$ on independent private columns lies in $`\{0\}\cup[p_j,1/2]`$. The two repetition words have disjoint private columns and the same conditional $q$, hence the XOR density is $`\mathbb E[2q(1-q)]`$. On first conditioning on the $j$ selected independent private columns instead, their full-column-rank probability is $`p_N/p_m`$ and the core is uniform in the quotient. Thus $`\mathbb E q=p_Nd(T)`$.

The pushforward of a nonzero $m$-vector survives on $N$ independent query rows with probability at least $`p_N/p_j`$. Greedily retain rows whose contraction of the current $k$-form is nonzero; this has probability at least $`1-2^{-k}`$. The time to reach degree zero is stochastically no greater than the time to obtain $m$ independent rows in $m$ dimensions. This proves the survival bound, including a decomposable core attaining equality. [Greedy contraction](planted-sign-amplification.md)

Writing $d'$ for the new normalized density,
```math
 d'-d=\mathbb E[q(1-2q)]/p_N\ge0,\qquad
 d'\ge 1+(1-2p_j)d.
```
For the latter inequality use $`q(1-2q)\ge p_j(\mathbf1_{q>0}-2q)`$ and the survival bound. After $t$ disjoint repetitions of length $j$, this gives $`d_{\rm final}\ge[1-(1-2p_j)^t]/(2p_j)`$. Hence on any nonempty input the final density is within $`O(2^{-j}+(1-2p_*)^t)`$ of $1/2$, since $`p_*/p_j\ge1-2^{-j}`$. Empty inputs stay empty. The actual operation appends fresh variables and binary equality chains. It retains width three with $O(h^2)$ extra variables and clauses at accuracy $`2^{-h}`$, choosing $j,t=O(h+1)$ independently of core size. No baseline witness is needed.

Consequently on unrestricted ordinary inputs the constant $1/4$ already estimates $D$ within $1/4$. Any deterministic polynomial estimator at any fixed error $`\epsilon<1/4`$ decides SAT by the preceding reduction. For $`\tau=(1/2-p_*)/2\le\epsilon<1/4`$ this is an equivalence to $`\mathrm P=\mathrm{NP}`$: a SAT decider returns zero on empties and can use $`(p_n+1/2)/2`$ on positives. Below $`\tau`$ the hardness still holds; a general fine-estimation converse is open. A bounded-error randomized estimator below $1/4$ likewise implies $`\mathrm{NP}=\mathrm{RP}`$ by verified SAT self-reduction.

## AM-MINOR. A monotone numerical invariant on binary matroids

Translate a nonempty affine code by a solution to make it linear; local bit flips preserve density. A physical bit is a column of a generator matrix, a linear functional on the message bits. A zero column or an independent free coordinate factors off a fixed nonzero vector. Stripping any product of $`\ell`$ such linear factors preserves normalized density, by the full-rank probability $`p_n/p_{n-\ell}`$ in the quotient.

For a nonzero column, split by its value and remove its position. The two residual truth sets are affine translates and have equal density. More generally one may split an entire group of $j$ identical columns together. Write $`q_0,q_1`$ for the conditional probabilities on the respective private columns with the other columns exposed. These probabilities lie in $`\{0\}\cup[p_j,1/2]`$. They have identical means and identical survival lower bounds as in AM-REPEAT. The XOR probability satisfies
```math
 q_0+q_1-2q_0q_1
 =q_0(1-q_0)+q_1(1-q_1)+(q_0-q_1)^2 .
```
Thus both lower bounds of AM-REPEAT still hold with $d$ the common residual normalized density. In particular, fixing one nonconstant physical bit and removing it cannot increase normalized density. This is matroid contraction, represented by the images of all remaining columns modulo that bit's functional.

For deletion use the following monotonicity. Restricting the uniform row arguments of a binary multilinear form to linear subspaces can only decrease the probability of one. Restrict one row at a time; conditional on the others its binary linear form either vanishes or has probability $1/2$, and a restriction can only make a vanishing form stay zero. Equivalently push the accepting multivector forward by a linear map on its ambient space. Send both columns at the site being removed to one common new vector in a separate line. For a non-coloop, puncturing the code at this coordinate is injective on codewords, so the resulting tensor is that common vector times the punctured tensor. Stripping it proves normalized monotonicity. A coloop was an independent free bit and can be stripped directly. This covers arbitrary sequences of binary matroid minors without changing the underlying field. A general exterior-contraction proof also gives normalized monotonicity outside affine codes. [General Grassmann minor calculus](grassmann-contraction-minors.md)

For example, if a code has dimension $k$ and minimum distance $`\Delta`$, fix $k-r$ independent physical bits to zero, for $`r\le k`$, and puncture them. Its shortened code has dimension $r$ and retains minimum distance $`\Delta`$ as a lower bound. On the $t=2^r$ remaining words the singleton-cluster estimate of WL-FLAGS uses $s=0$, with error
```math
 3^t[(t+1)(R+1)^t2^{t^2R^2-\Delta}
          +t\delta_R(1+\delta_R)^{t-1}],
 \qquad \delta_R=p_*^{-2}2^{-R(R+1)/2}.
```
With even $R$ of order $`\sqrt t`$ and $`\Delta\ge C t^3`$, choose absolute constants so the error is $`O(2^{-ct})`$. The independent comparator is within $`O((1-2p_*)^t)`$ of $1/2$. Restoring all shortened positions loses a factor at most $`p_*/p_{m}\ge1-2^{-m}`$ for shortened length $`m\ge\Delta`$. Choosing the largest eligible power of two and enlarging constants for small distances yields
```math
         0\le 1/2-D(C)\le O(2^{-c'\min(2^k,\Delta^{1/3})}).
```
Any particular shortened code with checkable pair distances furnishes a certificate independently of knowing the minimum distance of the full code. [Word-list comparison](word-list-sign-density.md)

## AM-BELL. Near-maximality on disjoint pairs with short words

Let $`E_b`$ be $b$ independent two-bit equalities. Group $`j\ge2`$ of these pairs. On one endpoint site per pair, send the value-zero column to basis vector $`u_i`$ and the value-one column to $`u_{i+1}`$ in a new common $j$-space, cyclically in $i$. Among transversal choices the selected columns are independent exactly when the set of shifted indices is empty or the full cycle: any other set has a boundary collision. Leave the other endpoints in their own literal spaces. The resulting tensor is the fixed $j$-volume times the $j$-bit repetition tensor. Apply this on $t$ groups; unused pairs can be removed by minors. Multilinear restriction, then stripping the volume, gives $`d(E_b)\ge d(\mathop{\mathrm{rep}}\nolimits_j^{\otimes t})`$ if $`jt\le b`$. For $j,t$ of order $`\sqrt b`$, AM-REPEAT yields $`1/2-D(E_b)=O(2^{-c\sqrt b})`$. The source code has minimum distance two for every $b$, and its prescribed pointwise sign queries can already be parity-P-hard. [Graphic pointwise queries](equality-sign-queries.md)

## AM-RANK. A large systematic off-diagonal rank forces the same endpoint

Let a systematic generator be $`[I\mid A]`$. Arbitrarily many disjoint parallel pairs occur as a binary matroid minor when $`\mathop{\mathrm{rank}}\nolimits A`$ is sufficiently large. The following elementary construction gives a computable threshold for any requested number $b$. At least $`\mathop{\mathrm{rank}}\nolimits A`$ rows are pairwise distinct. Repeatedly find a column where the remaining rows differ, save a row in its smaller bit class and retain its larger class. Earlier distinguishing columns are constant on the remainder. Starting with $2^L$ distinct rows supplies $L$ saved rows and columns such that entries below each selected diagonal are opposite that diagonal. Keep a subsequence with constant diagonal, losing a factor at most two in length. Two-color Ramsey on the entries strictly above the diagonal gives a homogeneous subsequence of any fixed length $q$ (for example require $`L\ge2\binom{2q-2}{q-1}`$). For the selected rows and columns contract all other systematic unit columns and delete the unwanted nonsystematic columns. The resulting generator is $`[I_q\mid B]`$.

If $`B=I_q`$ this gives $q$ parallel pairs. For the complementary identity $J+I$, choose an off-diagonal pivot with distinct row and column indices, contract its nonsystematic column $`f_j=\mathbf1+e_j`$ and the basis column $`e_j`$. Discard $`e_i`$ and the remaining unwanted nonsystematic column $`f_i`$. In the quotient $`e_i=\sum_{k\ne i,j}e_k`$; thus every $`f_k`$ for $`k\ne i,j`$ equals $`e_k`$, leaving $`I_{q-2}`$. For a triangular ones matrix consider the successive nonsystematic columns as prefix sums of the unit columns after reordering. Strict prefixes can first be reduced to a weak prefix system by a one-position shift, dropping one row and one column. Contract every even-length prefix. Their span is generated by the sums of successive disjoint pairs of unit columns, so those pairs become independent parallel pairs in the quotient. These cases exhaust the two diagonal and two upper-triangle patterns. Taking $q=2b+3$ suffices throughout.

In particular for every tolerance there is an *explicitly computable*, possibly extremely large, cut rank above which returning $1/2$ is certified accurate directly from Gaussian elimination. Use the AM-BELL normalized lower bound and $`p_n\ge p_*`$ after taking minors; this avoids using an unnormalized density as a minor invariant. At low rank, repeated row and column types are the remaining obstacle; the next note caps their multiplicities uniformly. [All affine inputs](affine-sign-estimator.md)
