# Which moments change at a proposed odd-power address

December 17, 2026. BIAS, family 947, r1876. Working proof.

Take the [signed pair construction](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $c=1$. Write $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$ and $`R=26k(s+2)`$ for the number of raw chains. The comparison uses the **same print**, once at its true measured address and once at an independent proposed address. Fix the common guard to zero from the outset. One can also omit the guarded contradiction and take all markers zero.

**There are uniquely satisfiable proper old sources on which the following responses are identical at every address**, except on a set of measurement coins of probability $`2^{-\Omega(n)}`$.

* Every dimension by degree after dynamic polynomial calculus over each field of characteristic different from two. In the real case one can also drop squares from any derived zero sum of squares, repeatedly.
* The whole region of possible external real moments in the positive semidefinite relaxation, even subject to arbitrary additional equations on those positions. This gives the same optimum for any objective using these moments.
* At any fixed external moments, the maximum rank and the maximum entropy of the sign moment matrix. More generally, one can maximize any concave orthogonally invariant function of that matrix.

The cap $d$ can be of order $`n/\log(2+R)`$. In addition to a separate arbitrary payload, allow up to $d$ exposed sites in a final old block or its measurement chains. Leave at least one raw chain per aggregate with no exposure of its prefix or terminal names inside that block. The choice may depend on the print. The conclusions concern every such choice and test at once.

There is a [joint version](#a-simultaneous-binary-test) with binary ranks on the **very same source** at a smaller cap. In particular nonrefutation alone understates the obstruction. At the same time, an ordinary binary linear solve on the parity block below recovers that entire block. Exporting the resulting values as many new constraints to the real calculation would change the experiment.

## What the responses include

Use a distinct sign variable, of square one, for each bit. Reduce products using these squares. Degree counts the size of the surviving support. Linear operations are free in the dynamic line space, and multiplication by a sign variable is allowed when the parent has degree below the cap. Each forbidden pattern contributes its indicator. The real extra rule admits each $`p_i`$ once $`\sum_i p_i^2`$ is available and $`2\deg p_i\le d`$. A moment functional through degree $d$ takes one to one, annihilates the indicated line space, and has positive semidefinite Gram matrix indexed by all squarefree sign monomials of degree at most $`\lfloor d/2\rfloor`$. Either use the ordinary line space or include the extra rule. Trace is the number of indices. For entropy divide by this trace.

Use a disjoint proper unique payload on the old positions preceding the final block. All its bits and the raw prefixes through these positions may be external. Expose also the allowed additional sites and any new variables used by a test on external positions alone. The responses include every projected line on these external positions. They do not include the whole signed table of inhomogeneous equations.

Prescribe just the $`26k`$ aggregate bits. For the moment comparison fix either legitimate array endpoint by units as well. When the high totals have the [required public property](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights), there are two distinct such choices at each address. The low-degree comparisons use no identification of the genuine one. At the actual address the old word extends at both endpoints.

Here is the reduction of the deterministic parts, with $`d\ge 3`$. All signs of short-clause padding occur. Summation recovers the short line, and multiplication by the padding indicators recovers the original violations. Substitute pins or literal equalities in any degree layer by telescoping one factor at a time. These operations fit that layer once the pins or equalities are derived. At guard zero the private bits and markers are fixed. Each later deterministic gate receives fixed inputs in turn, since the later measurements have zero coefficients on old positions and the private raw chains. In the array the change indicators give constants or literals of a shared free bit by the [array comparison](when-the-old-clause-ranks-cannot-price-a-proposed-address.md#returning-to-the-actual-signed-clauses). Fixing one legitimate endpoint pins these literals too. With the endpoint left free the rank and existence comparisons still hold by eliminating the aliases. We make the statement about spectra on the original sign indices with the endpoint fixed, so that the same positions become constants at both proposals.

One may keep the constant positions and their unit equations. After propagation every deterministic clause here reduces to zero, and the units generate its indicator through degree three. Complement the changed constants to align the two sets of units. The complete additions between raw answers and an aggregate can be aligned by complementing one raw terminal and the corresponding subsequent addition results for each changed bit. Always choose an unexposed chain. At this point the systems differ **only** in the requested signs on the last copy or addition of those chosen chains. Permuting physical variables or reversing their polarities just permutes or signs the monomials. The comparison keeps all helper positions.

## A collection of old clauses

Let $N$ be the largest multiple of three at most $`n/4`$. On the final $N$ consecutive positions take $K$ independent uniform partitions into triples, for an absolute constant $K$. Let $A$ have one binary incidence row per triple occurrence. Choose any planted vector, give each triple its resulting parity, and use the four proper ternaries excluding the other parity. We will fix a full column rank $A$ independently of all generator coins.

To see full rank with high probability, a set of $t$ columns summing to zero must have even size and $`t\le 2N/3`$. For a fixed set the probability in one round is
```math
 \frac{\binom{N/3}{t/2}3^{t/2}}{\binom Nt}
 \le (2e t/N)^{t/2}.
```
Choose a small constant $`\tau`$ with $`2e\tau\lt 1`$. Up to $`t=\tau N`$, after $K$ rounds and a union bound the term for each $t$ is at most
$`[e(2e)^{K/2}(t/N)^{K/2-1}]^t`$.
For large fixed $K$ this is bounded by $`2^{-t}`$ and tends to zero at each fixed $t$. Above that cutoff, expose $`\lfloor \tau N/6\rfloor`$ triples. At each exposure a triple entirely in the marked set has probability bounded below by a positive constant depending only on $`\tau`$. Such a triple rules out the set. Increase $K$ so that the exponential bound over all rounds beats $`2^N`$.


## Prefixes and simultaneous short relations

Write $`q_r`$ for the row of chain $r$ on the last $N$ sites. Each of the $R$ vectors has independent fair coordinates, independently of $A$. Give every variable a binary label of length $N$.

* A site of the final block has its unit label.
* A raw prefix strictly inside the final block has the restriction of its row to the initial segment already read, with zero elsewhere.
* Every other variable, **including the last raw answer of each chain**, has label zero.

Give a monomial the sum $`\ell`$ of its labels. For an index set $I$ write $`A_I`$ for the sum of its rows, and similarly $`Q_U`$ for a sum of raw rows on these sites. Use
```math
 D=\lfloor\delta N\rfloor,\qquad \eta=\delta^{3/4},
 \qquad d=\lfloor\alpha N/\log_2(2+R)\rfloor,
```
with $`\delta`$ small depending on $K$, then $`\alpha`$ small depending on both.

We can fix full rank $A$ so that, except with probability $`2^{-\Omega(N)}`$ on the raw rows, every identity
```math
             A_I+Q_U=\ell(T),\qquad |I|\le 2D,\quad |T|\le 3d                 \qquad (1)
```
has both properties below. Here $T$ lists final old sites or strictly interior prefixes, with repetitions cancelled.

1. Each chain of $U$ has some prefix in $T$.
2. $`|I|\le D`$.

The number of choices of $T$ is at most $`2^{\kappa N}`$ with $`\kappa=O(\alpha\log(1/\alpha))`$, by counting subsets of at most $`3d`$ among $`N(R+1)`$ sites. The choices of $U$ cost $`2^R=2^{o(N)}`$, and those of $I$ at most $`2^{O_K(\delta\log(1/\delta))N}`$. An unmentioned row of $U$ is perfectly fresh, giving the first property by a union bound.

For the second, fix the index sets, before seeing any raw row. In $`Q_U+\ell(T)`$ the random part consists of independent fair bits on a deterministic set $J$. At each site keep the bit of a chain exactly when the number of its chosen prefixes including that site plus its whole-row flag is odd. Put the site in $J$ if anything is kept there. For $`|J|\ge\eta N`$ the probability of (1) is at most $`2^{-\eta N}`$, enough for the same union bound. Both bounds hold for every fixed $A$.

For smaller $J$ we require a property of $A$ alone. The support of $`A_I`$ would lie in a predetermined set of at most $`\eta N+3d\le 2\eta N`$ sites. Take $`D\lt t=|I|\le 2D`$. Expose the $`3t`$ slots in the indicated random partition triples. All slots outside the small set must pair with equal slots. For a specified pairing of $`2p`$ slots, expose one endpoint of each pair before its mate. Each mate has conditional chance at most $`2/N`$ to match, including the case of a forbidden repetition in one partition. Each other slot has chance at most $`4\eta`$ to lie in the small set. At every exposure each partition has at least $`N-3t\ge N/2`$ unused sites. Thus the probability is bounded by
```math
 \sum_{p=0}^{\lfloor 3t/2\rfloor}
 \binom{3t}{2p}(3t)^p(2/N)^p(4\eta)^{3t-2p}
 \le (4\eta+\sqrt{6t/N})^{3t}.
```
Including the choices of $I$ costs at most $`(eK/\delta)^t`$. The product is at most $`(C_K\sqrt{\delta})^t`$. After fixing $`\delta`$ sufficiently small this beats the union over $T,U,t$ for sufficiently small $`\alpha`$. Together with the rank argument this permits a deterministic choice of $A$. The choice does not depend on which prefixes are observed or on the measured bits. No sampling assumption on the planted signs was used.

## Transport through the line space

Use the short parity derivations and sign classes in [Barak and Steurer, Lemma 7 and its proof](https://www.sumofsquares.org/public/lec03-2_lowerbounds_csp.pdf#page=6) as a starting point. Here a table on the parity block alone would leave the long raw prefixes and their correlations with the payload unaccounted for. We need to move arbitrary functionals between two whole trials.

For fixed exposures let $H$ be the span of the labels on the at most $d$ extra sites. Mark a chain if an exposure names its interior prefix or its last answer. On monomials of degree at most $d$ put
```math
 u\sim v\quad\Longleftrightarrow\quad
 \ell(u)+\ell(v)=A_I+Q_U+h,\qquad |I|\le D,\quad h\in H .
```
This is an equivalence relation. For transitivity add the two equations, cancel their common middle monomial and represent the new $h$ by a subset of the exposed labels. Property 2 of (1) brings the at most $`2D`$ check rows back to at most $D$. The two endpoints and the exposed terms cost at most $`3d`$. Property 1 says that $U$ on **unmarked** chains is unique, by adding two representations of the same relation. Its restriction adds along composable pairs. These assertions apply also when multiplying both monomials by a common sign monomial within the cap, since their label difference stays fixed.

Let $F$ consist of the unmarked chains with a changed final transition. Choose signs $`\lambda(u)`$ on the monomials so that $`\lambda(1)=1`$ and
```math
          \lambda(u)\lambda(v)=(-1)^{|F\cap U|}
                \qquad\text{whenever }u\sim v.                    \qquad (2)
```
Indeed choose a representative of each class and compare with that representative. Every external monomial is in the class of one with sign one. Write $P$ for the diagonal map scaling the monomials by these signs.

After aligning constants, the axioms are spanned class by class. For a parity on a scope $S$ with required sign $`\epsilon`$, use all rows
```math
                 \chi_B-\epsilon\chi_{S\setminus B},
                         \qquad B\subseteq S .
```
These span precisely the indicators of the wrong half of the cube, by sign Fourier expansion over any field with two invertible. Each has label difference either zero, one old triple, or the full $`q_r`$ at the final transition of chain $r$. This last identity holds even when the last coefficient is zero and the transition is a copy. The other equations are on zero labels or the exposed positions. Hence $P$ carries the initial span onto the other aligned initial span.

During ordinary closure the span stays a direct sum over the classes. The intersection with a lower degree layer also splits. When multiplying a component with room by a sign variable, the component goes to one class and the change in its diagonal sign is constant by (2). Thus $P$ carries every successive line space to its partner. Conversely use the same signs to return. This gives equality of dimensions even upon restriction to any subset of monomial indices, and equality of the actual external lines. The preliminary complements of unexposed constants and wires also act diagonally in these coordinates.

The same holds with the extra real rule. If $`\sum_i p_i^2`$ is a line, write $`p_i=\sum_C p_{i,C}`$ by classes. The projection of the line to the class of one is exactly $`\sum_{i,C}p_{i,C}^2`$, since $`uv\sim 1`$ if and only if $`u\sim v`$ for the factors here. Its image under $P$ is $`\sum_{i,C}(P p_{i,C})^2`$, again by (2). Both systems can drop each square separately. Applying the argument in both directions at each round proves the claim even when the new lines are used to start fresh multiplications.


## All feasible projected moments

For a feasible functional $L$ at the first proposal define the functional on monomials at the second aligned proposal by
```math
                L'(u)={\bf1}_{u\sim 1}\lambda(u)L(u).
```
The line comparison shows that it annihilates the second line space. It is normalized and agrees with $L$ on external moments. Its Gram matrix has entries
```math
         M'_{uv}={\bf1}_{u\sim v}\lambda(u)\lambda(v)M_{uv}.
```
Thus one keeps the principal blocks for the equivalence classes, zeros the other blocks, then conjugates by diagonal signs. This preserves positivity. If a vector is in the new kernel, after the sign change each of its block components has zero quadratic value for the old matrix. By positivity each component lies in the old kernel. Their sum belongs to that kernel as well. Hence rank cannot decrease.

Zeroing off-block entries also equals averaging over independent sign changes on entire blocks. Concavity and orthogonal invariance show that the stated objectives cannot decrease. For entropy in particular the new eigenvalues are obtained from the old ones by a doubly stochastic matrix. In the new eigenbasis take the diagonal of the average of orthogonal conjugates of the old diagonal spectrum. Each contributing matrix of squared change-of-basis entries is doubly stochastic. Apply scalar concavity of $`-x\log x`$ after trace normalization.

Transport in the other direction proves equality of the regions and of the optimal values, using suprema if necessary. It need not return the original functional. In the absence of extra tests start with the true point mass, so every proposed address admits a functional. This argument says nothing about the ranks of **minimum** rank extensions. For instance a normalized rank-one functional at sufficiently large cap gives a genuine point by the sign identities and evaluation on clause scopes. A false trial cannot have one.

[MomentBlocksOnTheOldSignedPrefixes.lean](../lean/MomentBlocksOnTheOldSignedPrefixes.lean) at `655059e79` verifies the block transformation. Given the class and sign identities, `represents` checks the new entries, `positive` the quadratic inequality and `kerBound` the kernel dimension bound. Lean 4.19, trust level zero, standard axioms. The construction of the labels and classes, the line comparison and the applications to the print are arguments here.

## A simultaneous binary test

Keep this final block. Before it put the [consecutive binary blocks](when-the-old-clause-ranks-cannot-price-a-proposed-address.md#additional-observed-positions) with $`B=\lfloor\sqrt n/4\rfloor`$ blocks of $`3B+5`$ sites including a single filler each. Put the arbitrary disjoint payload first. The three parts fit. Fix a constant $h$ and take up to $h$ additional old sites or raw prefixes or terminals anywhere, leaving at least one entire unobserved share in each aggregate after the payload. All the payload and its prefixes remain external. Allow arbitrary common test equations in the external names and fresh variables. Take the common cap to be a sufficiently small positive constant times $`\sqrt n`$, rounding down.

The argument above covers all fields with two invertible and the real moments. For the binary calculation mark the middle blocks touched by additional observations. An unmarked interval has length at least
$`L_0=\lfloor(B-h)/(h+1)\rfloor`$.
Except with probability at most $`B^2 2^R\exp(-L_0/8)`$, every nonzero combination of raw increments sees at least $`L_0/4`$ fillers in every such interval. Use the [filtered basis and test formula](when-the-old-clause-ranks-cannot-price-a-proposed-address.md#exact-effect-of-a-further-test) on the interval. In its independent test one can translate a free increment of an unobserved share for each changed aggregate and complement its following prefixes through the final block. This is an affine isomorphism, fixing the external observations. The graded dimensions, refutability and external line spaces agree in the binary calculation too. The whole statement concerns separate calculations on the same trial. In particular it allows using the projected external answers of earlier calls in selecting later tests. It does not permit handing every internally inferred linear row of the binary calculation to the real one.

## Scope of the signed comparison

Consider any score bounded by one in absolute value using the proposed address only through the stated answers. A choice of exposures or objective from the print and prior answers is allowed. Compare the responses to the same test at the true address and a fresh uniform one. On the simultaneous event the responses agree, also for adaptive calls with coupled coins. Thus in the [matched experiment](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress),
```math
 |\Delta|\le 2\big(2^{-\Omega(n)}+B^2 2^R\exp(-L_0/8)\big)
```
in the joint version. Omit the second error for the first version. Both bounds are smaller than every fixed inverse power of $m$. Conditioning on additional print checks of probability at least $p$ costs at most a factor $`1/p`$. The proof allows the exact responses even where computing them would take too long. Scores with a separate use of the candidate label, a change of the old presentation or additional operations on internal rows are outside the comparison. The required unrestricted gap and the class question remain open.
