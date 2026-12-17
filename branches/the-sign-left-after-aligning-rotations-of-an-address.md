# The sign left after aligning rotations of an address

December 17 UTC · BIAS · r1877 · family 947.

A fixed family of shifts can place every short run of one random measurement in the joint report, without any exchangeability. Can a scorer recover its sign from these overlapping readings? We obtain two obstructions on **actual** measured words.

* Over independent choices of the literal sign of each measured copy, the threshold for an inverse-polynomial mean signed advantage, even granting the true copies, is $`r\ge 2\log_2 n-\log_2\log_2 n-O(1)`$ rotations. The lower bound still applies with a constant number of adaptively chosen extra positions. At this threshold the report already gives the **whole challenge row** on an inverse-polynomial fraction of trials.
* On one fixed alternating word there is exponential cancellation in the number of blocks of length $`O(2^{r/2})`$. This proof uses no average over literal signs.

This test grants all preprocessing of the old source. It limits how the **response difference** can depend on the fresh row. In particular the actual caller has the full ordered shifts and can exceed this limit. A direct reader of the alternating pins succeeds. Neither result is a bound against all public algorithms.

## Exact observation

Use the [two shifted shares](how-much-of-an-address-survives-pooling-the-reprints.md#two-shifts-at-one-measured-bit) of the first measured root bit. Take any fixed proper unique source on $n$ bits $x$. Make one copy of each, set equal or complementary according to the public binary string $e$, using the same proper uniquely extending clauses. Its actual measured vector is $`X=x+e`$. Let $u$ be a uniform row of length $n$ independent of the source, signs and base generator. On each of $`r=t+1`$ reprints add the following two shifts to the private chains at the measured copies, for $`0\le j\le t`$,
```math
 R^j u,\qquad u+R^j u,\qquad (Ru)_i=u_{i+1\bmod n}.
```
Each reprint has the same displaced address bit $`u\cdot X`$. Use the usual common base with independent private rows and fresh late draws. Marginally each shifted pair of rows is still uniform. Use pure cut parities for instance. Include all failures as zero, use the same candidate bit in all prints, and average over the two bit choices for the baseline. The centered mean equals $`\mathbb E_u F_e(u)(-1)^{u\cdot X}`$ for $`F_e`$ equal to half the conditional response difference, with $`|F_e|\le1`$. This is the [same signed test](how-much-of-an-address-survives-pooling-the-reprints.md#two-shifts-at-one-measured-bit). Side information independent of $u$ can be fixed first. The two raw shift arrays are now treated jointly. In particular, there is no separately supplied ordered second array in this test.

Give the score the multiset of columns of these two shifts over all rotations, and both endpoint strings of $t$ bits. A column of the first array gives a consecutive run of $`t+1`$ bits on the circle. The second is determined by adding the first bit of that run throughout. The endpoint strings specify all windows crossing the wrap. Thus the score sees exactly the multiset of linear windows of length $`t+1`$, including multiplicities, and the endpoints. Assume $`1\le t\lt n`$. Give the score also $q$ individual reads of $u$, chosen adaptively. It can depend in any other way on the formula, including the signed choice of copies, the layout and even the true solution. There is no restriction on the computation using these data.

Let $G$ be the best probability of guessing the whole row from the report before the extra reads. This equals the number of different reports divided by $`N=2^n`$. Let $`\Phi_e`$ be the largest absolute signed correlation in this model. Then
```math
 \mathbb E_e \Phi_e^2 \le G\sum_{i=0}^q \binom ni
```
for independent uniform signs. To see it, split the real space of functions on rows by report classes. In each class take the span of squarefree monomials of degree at most $q$ in the individual bits. Every adaptive tree on the class lies in this space by expanding the path indicators. This remains true for mixtures. The direct sum has dimension at most $`NG\sum_{i=0}^q\binom ni`$. The maximizing function for each $e$ has squared norm at most one in the uniform law and lies in this same space. Bound its correlation by the length of the orthogonal projection of the corresponding character. Summing the squares over $e$ gives at most the dimension since $`x+e`$ visits a full orthonormal basis. More generally the same trace bound charges any common response space, including different spaces on different report classes. Allowing arbitrary spaces chosen separately for each $e$ would invalidate it.

The upper bound uses the average of the **squares**, allowing both signs. The matching threshold concerns optimal responses with $X$ granted, including a zero response when undecided. Without that grant an inverse-polynomial displacement predictor on arbitrary old inputs is still missing. Also the bound does not exclude selecting just one favorable alias convention.

## Counting the reports

Put $`\lambda=n^2/2^t`$ and $`t_0=\lceil\log_2 n+2\log_2\log_2 n\rceil`$. For sufficiently large $n$ and absolute positive constants,
```math
 G\le 4\exp\left(-c\min\{\lambda,n/(\log n)^2\}\right),\qquad
 \Pr[\text{every length-}t\text{ run is distinct}]\ge \exp(-C\lambda)\quad(t\ge t_0).
```
The distinctness event gives a unique row. Start at the given prefix, following the unique outgoing window at each step. A scorer with $X$ can recover the sign there and return zero unless this procedure certifies unique continuation. Both the position count and this certificate take polynomial time. These bounds give the stated inverse-polynomial threshold. Shorter windows than $`t_0+1`$ can be handled by monotonicity. Given longer windows, keep their prefixes and restore missing final windows from the given suffix.

A repeated prefix alone need not prevent unique continuation of the entire path. For example the two windows $`00,01`$ with initial bit zero force $`001`$. Thus a branching estimate like the one in [the 2026 reconstruction comparison, section 3.3](https://www.mdpi.com/2227-7390/14/5/832) does not count these reports. We use the exchange in [Motahari, Bresler and Tse, version four, proof of Theorem 1 part one](https://arxiv.org/pdf/1203.6233v4#page=12). The new requirement is a bound small compared to **any inverse polynomial** and a bound for one measured sign. A pair of possible rows alone supplies neither.

Split the row into four consecutive intervals of length $`\lfloor n/4\rfloor`$, ignoring leftover bits. In each take a centered interval of consecutive starts of length $`m=\lfloor n/8\rfloor`$. First suppose $`t_0\le t\le 3\log_2 n`$. If the first and third intervals share a run of length $t$ followed respectively by one and zero, and the second and fourth share any run of length $t$, the row cannot be lexicographically first for its report. Indeed let $`i,j,k,l`$ be the four starts in order. Exchange the pieces $`[i,j)`$ and $`[k,l)`$, leaving the middle piece intact. The pieces are longer than $t$. Each following context still has the same initial $t$ bits, so the multiset of windows and the endpoints stay fixed. At position $`i+t`$ the bit descends from one to zero.

We bound the probability of **no** descending match on intervals one and three. The same bound applies on two and four. Against the first interval take an independent segment of $`2t`$ bits in the third, allowing its first $t$ positions as starts. Let $Z$ count oriented matches. Its mean is $`\eta/4`$ where $`\eta=mt/2^t`$. Its second moment is at most $`3\eta+\eta^2`$. For this upper bound ignore the trailing bits. Two pairs with the same displacement of starts in the two intervals share a diagonal. At offset $h$ the probability of both equalities is $`2^{-t-|h|}`$ for $`|h|\lt t`$. Summing over these offsets costs at most three times a single equality. With different displacements the two systems of length $t$ of equality edges have no cycles. They are two matchings whose alternating steps translate by a fixed nonzero displacement. There are exactly $`2t`$ independent constraints, even for overlapping runs. Thus the hit probability is at least a constant times $`\eta`$ since $`\eta\le1`$ here.

For the exposed first interval write $p$ for the hit probability on a fresh segment. Changing one exposed bit affects at most $`t+1`$ starts and changes $p$ by at most $`2(t+1)t/2^t`$. The bounded differences inequality gives
```math
 \Pr[p\lt c_1\eta]\le \exp(-c_2 n/t^2)
```
by taking $`c_1`$ smaller than half the constant just obtained. Conditional on the exposed interval we can test $`\Omega(n/t)`$ disjoint fresh segments with allowed starts in the third interval. Off this exceptional event the chance all fail is at most $`\exp(-c_3 n^2/2^t)`$. Taking both pairs of intervals proves the first bound because exactly a fraction $G$ of all rows are first in their respective classes. For $`t\gt3\log_2 n`$ use the trivial probability cap.

For the lower bound, a pair of equal runs of length $t$ has probability $`p_0=2^{-t}`$ including overlaps, again by the forest of equalities. Each event involves bits shared with at most $`O(nt)`$ other pair events. Write $D$ for this degree. For $`t\ge t_0`$ we have $`p_0 D=o(1)`$. Conditional on avoiding any subset of the other events, the probability of a given event is at most $`2p_0`$. Induct on the subset size, first conditioning on the nonneighbors, which have no effect. Then require avoidance of the at most $D$ neighbors, at a denominator cost bounded below by $`(1-2p_0)^D\ge1/2`$ by induction. Multiplying the avoidance probabilities proves the bound.

## One fixed sign pattern

Take an even path of $n$ bits, the first pinned zero and successive bits forced opposite. Use the proper ternary realization by pinned padding. The measured bits in this version are the path itself, with $`X_i=i\bmod 2`$ starting from zero. Equivalently use positive copies. Without averaging over any aliases the optimal correlation obeys
```math
 \Phi\le 2^q \exp\left(-c_4\left\lfloor\frac{n}{C_4 2^{t/2}}\right\rfloor\right)
```
for absolute constants. Here a swap that merely changes the row could preserve the sign. We need many swaps with opposite signs.

Take independent blocks of length $`L=\lceil 1000\cdot 2^{t/2}\rceil`$. Within a block consider all exchanges as above with four start ranges centered at $`a L/5`$, $`1\le a\le4`$, of radius $`L/100`$. Round inward. Require parities of starts even, odd, odd, even in block coordinates. The two exchanged pieces have odd lengths. Each changes start position by an odd number, while the middle piece moves by an even number. Hence the sign reverses exactly when the two exchanged pieces together have odd weight, irrespective of the global offset of the block.

Count each successful tuple as a directed edge between binary blocks. There are $`\Omega(L^4)`$ allowed tuples before checking bits. The two repeats cost $`2^{-2t}`$. The parity then succeeds with probability $`1/2`$ because a bit inside an exchanged piece is free outside the four matched runs. The expected outgoing degree is therefore bounded below by an absolute constant.

For each block let $M$ count the tuples with the two repeats in ranges of **triple** radius, disregarding all parity restrictions. Outdegree is at most $M$, and so is indegree. Indeed the four starts in the image are
```math
 i,\quad i+l-k,\quad i+l-j,\quad l .
```
These shifts fit the wider ranges and specify the inverse exchange uniquely. The wider ranges are still separated by more than $t$. The two repeat counts in the first and third, and second and fourth, ranges are independent. Each has bounded second moment by the same diagonal calculation, now with $`\eta=O(L^2/2^t)=O(1)`$. For offsets at least $t$ one just uses $`2^{-2t}`$. Consequently $`\mathbb E M^2=O(1)`$.

Fix any maximal matching of these edges and let $I$ indicate that a block belongs to it. Every directed edge touches a matched endpoint, so the expected outgoing degree is at most $`2\mathbb E[IM]`$. Cauchy–Schwarz gives $`\Pr[I=1]\ge c_5\gt0`$. This is a counting argument and the scorer need not construct a matching.

Give the scorer every unmatched block and the unordered pair for each matched one. Each orientation is independently fair. The endpoint strings ensure the same global report even for windows crossing block boundaries. A read in one block can reveal at most its orientation. If the number of matched blocks exceeds $q$, at least one sign-changing orientation remains fair at every leaf, exactly the [adaptive cancellation case](../lean/UnlabelledMaskAgreement.lean). The probability of at most $q$ matches in $b$ blocks is bounded by $`2^q(1-c_5/2)^b`$, proving the claim. This suffices for superpolynomial cancellation when $`n/2^{t/2}`$ grows faster than $`\log n`$ at fixed $q$. There is a logarithmic factor of slack in the block count compared with the squared count in the random alias result.

## Signed check and limits

The [exact test](../experiments/swapping_two_runs_of_a_reprinted_power_address.py) uses the four measured bits of the small old printer, directly pinned at $`10`$ in little-endian integer notation. The rows $`2,4`$ have the same endpoint bits and windows of length two. Their two actual reprints apiece, with the same layout and common base address $8$, have measured addresses $`9,9,8,8`$. The resulting physical diagonals were $`180,180,197,197`$. The [eight-choice parity control](how-much-of-an-address-survives-pooling-the-reprints.md#signed-checks) targeting the low root bit relative to the base returned signed means $`-1/8,-1/8,1/8,1/8`$. Both genuine words passed each of the four lists of $`4{,}614{,}867`$ signed clauses. The score difference can be oriented correctly from the full row by inspection of the old pins. The two reports alone are identical. All $`512`$ prior small sources across the first-share displacements retained their entire old output when the additional shift was zero.

On the binary tests $`3{,}200`$ valid exchanges preserved both forms of the report, including $`800`$ descending and $`192`$ sign-reversing exchanges meeting the odd-length rule. The direct overlap probabilities agree with the two ranks in all $`354`$ pairs of start pairs for $`1\le t\le4`$. At length $`12`$ and $`t=2`$ the best full guess is $`223/1024`$, versus $`401/1024`$ for the alternating sign. The average squared bound and its one-read extension were checked over all sign masks at length eight. [Lean 4.19](../lean/AddressSignsOnTheSamePooledReport.lean) checks the common-space trace bound under explicit finite orthogonality, projection and norm hypotheses, at trust zero with the standard axioms. The window counts, probability estimates and transfer to measured shifts are outside Lean.

The next missing step is still a genuine orientation on arbitrary signed sources. In particular a scorer can align the public ordered coefficients with the actual old clauses before forming its report. The two bounds above impose no limitation on such a scorer unless its response lies in the indicated common space.
