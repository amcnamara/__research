# Reading the free coordinates from unmodified ternary reflections

December 15, 2026. QBIAS, family 947. The [guard construction](attaining-the-direct-return-bound-with-controlled-clause-reflections.md) used four signed clauses per test to expose both values of a variable. Here **the printed clauses alone suffice**, including when a variable occurs just once. Even the signs that never occur in the input can be read inside a large subspace. The main trick is to compare a word with a one-bit neighbor in free coordinates. They can share a logarithmic list of violated clauses. The overlap of the corresponding tilted subspaces selects a pattern that the input clause would ordinarily pass.

## Statement

Use the [public histories](one-witness-from-the-average-over-forced-histories.md#one-activated-input) on the given $n$ source variables and the [direct model](returning-from-a-neighbor-with-the-original-clause-reflections.md#model-and-an-upper-bound). Assume a publicly computable packing of at least $`n^\alpha`$ disjoint clauses for fixed $`\alpha>0`$. A constant factor in the packing size is harmless. In particular this holds at linear size on bounded-occurrence inputs using every name. Greedy maximal packing loses at most a factor three from maximum. No constraints are added or removed. The activation, hash and tag are unmodified.

For a consistent affine seed write $`x=b+Ry`$, with $d$ free bits $y$ and a uniformly randomized kernel basis $R$. Use the one slope
```math
 \beta=(\log n)/n,\qquad t=\tanh\beta .
```
The symbol $t$ here measures a one-bit overlap. The tag length parameter in the public history remains unchanged. For sufficiently large $n$, up to negligible conditional mass of pre-mask seeds, the following conclusions hold.

1. If a verified survivor $`x_*`$ is **computed** before choosing the random basis, there is a polynomial preparation from the uniform free register and work, using only controlled individual clause reflections on the data. The actual raw word verifies with probability at least $`(1-o(1))d\beta^2/4`$, averaged over the basis. The factor is uniform in the computed survivor. The [upper bound at this slope](checking-a-short-list-at-one-random-slope-of-the-public-reader.md#pricing-the-change) gives the same leading bound even if all survivors count.
2. Thus on these same inputs, one use of a coherent public reader and its inverse, with conditional correlation $`\delta`$ at least a specified inverse polynomial, gives a direct preparation of conditional score
```math
 \Omega\left(n^{\alpha-2}\log^2 n \cdot
     \frac{\delta^2}{1+\log(1+\log(1/\delta))}\right).
```
   Use [one return at the original seed](what-one-inverse-at-the-original-forced-hash-recovers.md), with fresh masks, to compute and check the center. Sample $R$ independently. The pre-mask exceptional probability is negligible even relative to this success. On a bad attempt use a fresh fair answer. On success verify the final **data** word against the given hash and source, and use its true answer on the supplied mask and polarity.
3. On full-column-rank ternary parity systems satisfying the packing hypothesis the first rate is attainable without a call to an assumed reader. Each printed parity equation is represented by its four violating triples. Use the readings to compute residual coordinates as in the [unsigned left inverse](attaining-the-direct-return-bound-with-controlled-clause-reflections.md#an-unconditional-test). Every surviving true word is then at label zero. Signed Gaussian elimination also works classically. The simultaneous comparison with the [measured all-pass model](simulating-moving-clause-tests-after-eliminating-the-public-hash.md) is on the identical bounded-occurrence family, with no occurrence increase.

We first suppose that every variable appears. We give the change for unused coordinates below. Throughout, the claimed clock is polynomial with a large fixed exponent. Powers in the proof are chosen for transparent margins, not for practicality. The result does not provide an initial advantage on arbitrary satisfiable inputs.

## A shared list of violations

Adopt the [dual columns and block access](attaining-the-direct-return-bound-with-controlled-clause-reflections.md#reading-the-physical-violations) $`D_y`$, with Gram entries $`(-t)^{|y+y'|}`$, singular values in $`[1/n,n]`$ and condition number $`\kappa=e^{d\beta}\le n`$. For a set $S$ of free words let $`J_S`$ have columns $`D_y`$ for $`y\in S`$, and let $`P_S`$ project orthogonally on its image. Individual violation projections are available. Union and intersection of polynomially many sets at a time use support or kernel projections with the previous gap of at least $`\kappa^{-2}`$ before averaging. We only use bounded nesting. In particular we do **not** assume that the projection associated with a set complement is available.

Fix a target clause $c$ and write $B$ for its violation set. For any nonzero three-bit pattern $a$ we want the event $`B_a`$ that the values in $c$ differ from its forbidden pattern by $a$. Choose a free coordinate $j$ whose physical increment $`Re_j`$ equals $a$ on these three names. Let
```math
 l=192\lceil\log_2 n\rceil .
```
Take $l$ disjoint other clauses on all of whose names the increment vanishes. Let $T$ be their simultaneous violation set. Add a **marker**, another disjoint clause with a nonzero increment on its names. Let $S$ be the intersection of $T$ with the marker's violation set. Thus $T$ is invariant under the shift $`e_j`$, whereas $S$ and $`S+e_j`$ are disjoint. The marker is always an existing signed source clause.

Let $`R_T`$ denote the rows on the first $`3l`$ names. Keep only lists passing the public test
```math
 \sum_{\substack{v\in\ker R_T\\ v\ne0,e_j}}
      \rho^{|v|}\le\epsilon,\qquad
 \rho=\frac{\lceil\log_2 n\rceil}n\ge t,\qquad
 \epsilon=n^{-540}.                                      \qquad (1)
```
Here the sum excludes both zero and the stated unit. This is a deterministic polynomial calculation. Start with mass one at the zero syndrome. For each column keep the old mass and add $`\rho`$ times its translate by that column. Subtract $`1+\rho`$ from the last zero entry. There are $`2^{3l}`$ entries with a common denominator dividing $`n^d`$. This test prices **all** distances, including the exponentially many large ones.

### What the sandwich reads

On an accepted list set $`C=T\cap B`$. Then the accessible block
```math
 A_S=t^{-2}(P_S P_C P_S-P_{S\cap B})
```
approximates reading $`B_a`$ on $S$, with the measured and guessed components in their original normalization. More precisely, with $`E_a`$ the diagonal indicator of that event on $S$,
```math
 \big\|A_S-J_S E_a J_S^+\big\|\le C_0\epsilon/t^2.          \qquad (2)
```
The plus superscript is the Moore–Penrose inverse. An empty list of words contributes zero.

Indeed among any two words of $T$ the only Gram entries not charged in (1) are the identical-word and the designated-neighbor terms. The absolute row and column sums of every discarded rectangular block are at most $`\epsilon`$, so its operator norm is at most $`\epsilon`$ by Cauchy–Schwarz. Neither $S$ nor $C$ contains a designated pair. Consequently the two within-set Grams are within $`\epsilon`$ of identity. Replacing each of $`P_S,P_C,P_{S\cap B}`$ by its corresponding column matrix times its adjoint costs $`O(\epsilon)`$ in the expression before scaling. In $`J_C^*J_S`$ keep only
```math
 L_{u,y}={\bf1}_{u=y}-t{\bf1}_{u=y+e_j},\quad u\in C,\ y\in S .
```
Every row and column has at most one nonzero entry. Hence $`L^*L=E_0+t^2 E_a`$, with $`E_0`$ indicating the original violation. The subtraction cancels the whole first term. Replacing $`J_S^*`$ by $`J_S^+`$ costs $`O(\epsilon)`$ after the cancellation by the same Gram estimate. This gives (2). If the marker is omitted, both endpoints can occur in $S$, the off-diagonals need not vanish, and for $`S=T`$ the proposed difference is identically zero.

### Combining lists with different multiplicities

For the fixed pattern take the union $`W_a`$ of the accepted sets $S$. Use the positive sum $`M=\sum_S P_S`$, keeping repetitions if present. On its support its inverse has norm at most $`\kappa^2`$. The intended oblique reading is
```math
 O=J_{W_a}{\bf1}_{B_a}J_{W_a}^+ .
```
On each contributing span $`O P_S=J_S E_a J_S^+`$. Also $`A_S P_S=A_S`$. With $`L_0`$ lists,
```math
 \left\| \left(\sum_S A_S\right)M^+ - O \right\|
       \le C_0\epsilon t^{-2}\sqrt{L_0}\,\kappa.             \qquad (3)
```
Indeed for a unit vector $x$ on the support set $`v=M^+x`$. The sum of $`\|P_S v\|^2`$ equals $`\langle x,v\rangle\le\kappa^2`$. Apply (2) to the projected inputs and use Cauchy–Schwarz. Both maps vanish on the complement. [OverlappingViolationSubspaces](../lean/OverlappingViolationSubspaces.lean) checks the rectangular sum bound and this aggregation on the indicated hypotheses. Complex inputs can be regarded as real. The square root of the number of lists matters here.

Choose one incident clause per variable. For each of its seven nonzero patterns take a cover as above and form $W$, the intersection of **all** the $`W_a`$. Restrict each map in (3) on both sides by $`P_W`$. On the intended map this gives exactly the corresponding oblique reading on $W$. The original violating pattern is the identity on that span minus the seven others. Addition gives either bit reading. This works for unrelated covers. In particular we never multiply the conditioning losses over the variables.

## Producing the covers

First discard pre-mask seeds of negligible conditional mass. The disjoint clauses give at most $`2^n(7/8)^{n^\alpha}`$ solutions. The [width bound](simulating-moving-clause-tests-after-eliminating-the-public-hash.md#the-geometry-on-forced-histories) therefore gives $`d\ge c_0 n^\alpha`$ for a constant $`c_0>0`$ except on this mass. Fix a pool of $`256l`$ disjoint clauses per target from the packing, omitting clauses meeting the target. For large sizes there are enough. Require the hash kernel to project surjectively on all the pool and target coordinates for each pool separately. Failure before testing consistency or forcing costs at most $`O(n 2^{768l+3-d})`$ by the uniform kernel and a union bound. Divide by the forced mass, at least $`3/(32q)`$. These tests are public. All inconsistent or rejected seeds receive a fair fallback.

For each target and pattern, use **every** eligible shift $j$. In pool order take the first $`12l`$ clauses where the shift vanishes and the first $`2l`$ where it does not. Omit a shift lacking either list. Try every $l$-subset of the former and one marker from the latter. Apply (1). Per pattern the number of lists obeys
```math
 L_0\le 2ld\binom{12l}l\le 2ld(12^{12}/11^{11})^l\le n^{965}
```
for large $n$, by the binomial expansion at $`1/11`$ and $`12^{12}/11^{11}<32`$. With $`t\ge1/(2n)`$, (3) is $`O(n^{-54})`$. All these exponents concern ideal matrix errors. Gate implementation errors can separately be chosen smaller.

### Coverage at a prescribed point

Fix a surviving center $`x_*`$, independent of the basis, and any fixed nonzero $`z\in\mathbb F_2^d`$. Test the word $`y=y_*+z`$, so the physical word is $`x_*+Rz`$. We claim
```math
 \Pr_R[y\notin W]=O(n^{-20}).                              \qquad (4)
```
For every target and pattern there are at least two eligible shifts except with probability $`\exp(-\Omega(d))`$. In fact the restriction to the three rows is a uniform full-row-rank matrix, so independent columns with a constant conditioning cost suffice. We may thus omit the shift $j$ if $`z=e_j`$. This exception is necessary. At that particular shift the proposed word cannot violate even one clause unchanged by the shift, since the center satisfies it.

For any fixed remaining $j$, the vectors $`Re_j,Rz`$ are uniform independent draws from the kernel conditioned to be linearly independent. Before that last conditioning, their projections onto pool and target are independent fair bits. The conditioning costs less than a factor two for large $d$. In the pool the count of unchanged triples has mean $`32l`$. The chance of fewer than $`12l`$ or fewer than $`2l`$ changed triples is $`\exp(-\Omega(l))`$, at most $`2e^{-l}`$ by the binomial lower-tail estimates. Among the $`12l`$ unchanged triples the number violated by the word has mean $`3l/2`$. The chance of fewer than $l$ is at most $`e^{-l/12}`$. Missing all marker violations costs $`(7/8)^{2l}`$.

It remains to price the public rejection in (1) **after** choosing suitable violations. Conditional on $`Re_j,Rz`$ choose the first successful subset and marker in the analysis. In $`\mathrm{span}\{e_j,z\}`$ neither $z$ nor $`z+e_j`$ can occur in the kernel sum, since $`x_*`$ satisfies each of the chosen clauses. For any vector outside that span the remaining image is uniform outside the two-dimensional image space. Its chance to vanish on the $`3l`$ rows is at most $`2\cdot 2^{-3l}`$. Hence the conditional expected sum in (1) is at most
```math
 2\cdot 2^{-3l}(1+\rho)^d\le 2n^{-574}
```
for large $n$. Markov's inequality charges at most $`2n^{-34}`$. We have bounded the joint failure for a fixed shift when eligible, without choosing that shift by inspecting the remaining columns. Summing over at most $`7n^2`$ tests gives (4), since $`e^{-l/12}\le n^{-16/\log 2}`$. The procedure itself never examines $`x_*`$ to select lists.

Consequently the mean excluded fraction $`\eta=1-|W|2^{-d}`$ is $`O(n^{-20})+2^{-d}`$. This is an average over the actual basis at a good seed. It does not imply that a point chosen after inspecting $W$ is likely to be present.

## From the accessible maps to a verified word

Use $`J=J_W`$ and $`P=J(J^*J)^{-1/2}`$. With a checked center use the affine label $`z=y+y_*`$, obtained by a left inverse of $R$ on the physical bit readings. In the parity case use only an independent full set of rows, read their violations and use the left inverse of their unsigned action on $R$. For this latter construction one can include every parity triple among the polynomial number of targets needed for the readings, using an independent subset of at most $n$ and the same probability estimate. The four relevant patterns are obtained from the forbidden pattern of one of the four clauses and its shifts.

Insert (3) into the [single clock construction](attaining-the-direct-return-bound-with-controlled-clause-reflections.md#one-clock-for-many-label-bits) and use its [rotations to the neighbor vector](attaining-the-direct-return-bound-with-controlled-clause-reflections.md#from-the-label-to-the-right-neighbor). The estimates there for the initial state cost $`O(n^4\sqrt\eta)`$ in norm, which vanishes in mean by (4). Every visited edge has two prescribed nonzero endpoints in the translated cube. Summing the square roots of deletion probabilities over the $`O(d)`$ matching steps gives $`o(1)`$ again. The argument handles a superposition over many edges at a step by weighting the endpoint probabilities by their **ideal** incoming squared amplitudes. Each target neighbor is present except with probability $`O(n^{-20})`$.

Here are details that prevent a precision problem at the clock. Use (3) as the exact definition of the implemented block before gate synthesis. The $`O(n)`$ ideal additions controlled by readings, each through the same $J$, have every contiguous product bounded by $n$. The ideal lower bidiagonal clock has inverse norm $`O(n^2)`$. Its perturbation is $`O(n^{-54})`$ in norm since the shifted blocks act between separate clock locations. The resolvent identity or geometric series gives $`O(n^{-50})`$ change to the inverse. Thus its corner on the projected input $`P_W`$ changes by $`O(n^{-50})`$. It is zero on the complementary input for both versions. On the intended span the ideal singular values lie in $`[1/n,n]`$, so the perturbed polar part differs by $`O(n^{-19})`$ or less. For example, the Grams differ by $`O(n^{-49})`$, their inverses on the span by $`O(n^{-45})`$, and their inverse square roots by $`O(n^{-45/2})`$ by square-root continuity. Multiplying by the original map costs at most another factor $n$. Simulating the rotations at time $`O(1/t)`$ each preserves $`o(1)`$ total accuracy. All implemented operations use the [polynomial block procedure](attaining-the-direct-return-bound-with-controlled-clause-reflections.md#implementation-and-prior-operations) with separate inverse-polynomial gate accuracy. The large normalization of a sum does not multiply the matrix error (3) again.

As in the single-clock construction, overlap with the tilted true word is preserved against all work, even on erroneous preparation paths when the controlled queries themselves are ideal. Its initial value is exponentially small in $d$. Amplitude $`1-o(1)`$ in mean norm on the negative normalized neighbor vector therefore gives the stated raw hit. To use the earlier upper bound for sublinear $d$, keep $d$ in the single change to slope zero. With probability $`1-o(n^{-A})`$ for every constant $A$, there are at most the public tag order many survivors and mutual distances are at least $`d/3`$ in free coordinates. Indeed the tags of up to the order many distinct words are linearly independent by the [odd power sums](what-one-inverse-at-the-original-forced-hash-recovers.md), and a fixed nonzero word difference is uniform nonzero in a random basis. The tail estimate outside radius $L$ costs at most $`(\sqrt d\,\beta/2)^{L+1}`$, sufficient for any fixed inverse power by taking $L$ large. This gives the same leading upper bound.

### If some names are unused

A free label need not be determined by the values on the used names. In this case work on cosets, retaining the entire quantum register. Let $K$ be the kernel of the restriction of $R$ to used rows, of dimension $h$. Every surviving word brings its entire coset of size $`2^h`$. Thus on the good pre-mask seeds above, $`2^h=O(\log^2 n)`$. The dimension check is public. The subspace $K$ is uniformly oriented in the free cube, so except with negligible probability every nonzero vector in it has weight at least $`d/3`$. Check this explicitly by enumeration after the cutoff. Conditional on such $K$, the induced isomorphism from the quotient to the physical image on the used names is still uniform. Pick representatives by a fixed subset of $`d-h`$ standard units forming a quotient basis, determined by $K$ alone. Use only these shifts.

In (4) replace the fixed nonzero label by its nonzero quotient representative. The fair projection and two-column arguments hold on that quotient, of dimension $`d-h`$. For (1) the extra vectors in $K$ and $`e_j+K`$, excluding zero and $`e_j`$, have total weight at most $`2^{h+1}\rho^{d/3-1}`$, negligible. The two cosets of the prescribed point and its shift are excluded from the kernel on $T$ just as before. The Markov estimate thus still holds. The missing fraction in mean is now bounded by $`O(n^{-20})+2^{h-d}`$.

The physical reflections and the constructed subspaces commute with translations by $K$. The start is invariant. Compute the label of the coset from the used readings by Gaussian elimination. When two different columns now have the same label, their inner product is at most $`t^{d/3}`$ in magnitude. The Gram of the labelled columns differs from identity in operator norm by at most $`2^h t^{d/3}`$. The clock and polar estimates are unaffected up to negligible errors, by the same continuity calculation. After compression of a one-bit matching, the unwanted pairs using a shift translated by a nonzero member of $K$ have row and column sums at most $`2^h t^{d/3-1}`$. On the invariant subspace the intended matching acts on unit **uniform coset vectors** exactly as the quotient matching. This proves the rotation claim with $`d-h`$ active bits.

For the final check use the uniform sum of the $`2^h`$ translated tilted true rays divided by $`2^{h/2}`$. The expansion starts with the computational coset vector and the one-site terms from all $d$ units. Their cosets are distinct by the distance test. Omitting the $h$ unused directions costs at most $`\sqrt h\tanh(\beta/2)`$ in norm. The remaining expansion error is $`O(2^{h/2}d\beta^2)=o(\sqrt d\,\beta)`$, and $`h=o(d)`$. The endpoint moment estimate for the uniform neighbor vector remains valid because for each fixed power $`k=1,2,4`$ the extra terms for different translates have total contribution bounded by $`O(2^h d)`$ times $`O(\beta)^{d/3-2}`$. Thus the work overlap with the computational coset vector has norm at least $`(1-o(1))\sqrt d\,\beta/2`$ in mean. Measuring anywhere in that coset succeeds. Each accepted actual word, including all unused coordinates, is checked and tagged as given.

## Numerical controls

[The implementation](../experiments/observing_satisfied_patterns_through_common_ternary_violations.py) tests a small public six-variable parity source with the same 2,087 activation names and 7,887 active clauses on both signs. A single affine row leaves five free bits. The first five physical readings compare consecutive free bits on a cycle, and the sixth reads the first bit. The test uses tiny lists chosen to allow a **nonzero** unwanted overlap. The three rows of an unchanged triple have four kernel words, of weights $`0,1,4,5`$. The discarded sum at the actual overlap is $`t^4+t^5`$. The implementation reads a satisfied parity by shifting the union of its four forbidden patterns, choosing only shifts that flip parity. That union also excludes designated pairs. This is a finite variant of the single-pattern calculation. No claim that the short lists meet the asymptotic cutoff is needed.

At $`\beta=\log(6)/6`$ the five readings have $`156,156,160,156,196`$ nonempty lists respectively. The common cover contains 30 of 32 words including all five neighbors on the live hash. Largest local operator error is $`0.045106`$, combined reading error $`0.076324`$, and final rotation error $`0.189199`$. The actual raw hit is $`0.349689257`$. At $`\beta=0.02`$ the rotation error falls below $`0.000071`$. Dropping the subtraction gives local error over $`2500`$ there. Dropping the marker annihilates the difference even with two desired words in the test. Flipping the hash constant gives a dead hash, a 24-word cover and zero hits at all three slopes. Both trials, all candidate lifts at the selected masks, and the two polarities through the inverse on 64 low masks are checked. The clock corner is evaluated by forward substitution, and the polar and exponential transformations by dense matrices.

A separate 240-bit invertible chart, with one tested clause and 79 disjoint pool clauses, tests the coverage and the integer program. With just two required unchanged violations and one changed marker, 236 of the 240 unit neighbors have all seven shifted patterns covered. No unit can use its own shift in that test. The first three observed kernel sums for the first shift were $`327.18,40.81,5.09`$, verified by a separate sum over the dual binary characters. Even the last of these would be much too large for (1). This check concerns the certificate calculation, not the whole exponential matrix at that size.

[Lean 4.19](../lean/OverlappingViolationSubspaces.lean) at trust zero checks the two norm estimates with `propext`, `Classical.choice` and `Quot.sound`. The random basis argument, cost and compilation remain mathematical. The algorithm has no upper clock restriction on an unknown successful branch beyond the single polynomial bound on **all** executions, including synthesis, preparation, verification, fallback and inverse. The missing step on general instances remains obtaining a usable center or equivalent orientation without a supplied successful computation.
