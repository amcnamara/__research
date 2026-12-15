# Attaining the direct return bound with controlled clause reflections

December 15, 2026. QBIAS, family 947. A single slope suffices to attain the leading probability in the [prefix upper bound](checking-a-short-list-at-one-random-slope-of-the-public-reader.md#pricing-the-change). The construction uses a proper ternary extension with a unique setting of its extra variables. We give two ways to pay for it. We use the [original public distribution](one-witness-from-the-average-over-forced-histories.md#one-activated-input) throughout, specifying exactly which source is hashed.

Take the [direct model](returning-from-a-neighbor-with-the-original-clause-reflections.md#model-and-an-upper-bound). Write $n$ for the number of variables including the extension, $d$ for the number free after the affine equations, and
```math
 \beta=\frac{\log n}n,\qquad u=e^{-\beta},\qquad \tau=\tanh(\beta/2).
```
Logs here are natural unless marked. Start the $d$ data bits in the uniform state $o$. Use arbitrary polynomial auxiliary work but allow **only individual controlled clause reflections** at this slope on the data during preparation. The verifier reads the final computational word and requires a genuine surviving solution, with a fair sign on failure. On a forced history success contributes one to the mean signed score.

* There is a uniform way, given a verified word **computed in the work**, to obtain raw verification probability at least
```math
 (1-o(1))\,d\beta^2/4 . \qquad (1)
```
  The bound averages the choice of free basis. It holds uniformly in the computed word for good pre-mask seeds. The same leading upper bound on the conditional mean applies with $d$ averaged, without assuming such a computation. All discarded public probability is negligible or can be made smaller than any prescribed inverse polynomial.
* With the extension internal to the preparation, any capped coherent response of positive inverse-polynomial conditional correlation $`\delta`$ on the **given** proper source becomes a direct reader with conditional score
```math
 \Omega\left(\frac{\log^2 n}{n}\,
 \frac{\delta^2}{1+\log(1+\log(1/\delta))}\right).
```
  This prices one forward and inverse call on a superposition with the same supplied hash. There is no test for whether a public history is forced. Conversely a direct reader is itself a response with an inverse. Thus this restriction with internal extension retains the full qualitative difficulty of QBIAS.
* With the extension part of the source itself, all data gates use printed source clauses and the new mask addresses the extended words. The class includes an NP-hard family with maximum occurrence $`O(\log n)`$. On the full-column-rank planted ternary XOR family with this extension, the direct rate (1) is achievable unconditionally by using **violation bits** instead of computing a word first. Classical signed elimination solves that family too. The measured all-pass procedure with raw verification has negligible score at this occurrence bound on the same sparse inputs.

In particular, neither the power to rotate all the required coordinates nor the preservation of a solution ray explains how to find the right center on general inputs. The transfer uses a real response or another means of computing that center. No such uniform advantage for all satisfiable inputs is proved here.

## Two uses of the extension

To $N$ original variables add $`\lceil N/2\rceil`$ guards. Partition the guards into groups of sizes between $`r=\lceil100\log_2 n\rceil`$ and $`2r`$, distributing at most two original variables to each guard in those groups. Work at sufficiently large sizes and handle smaller sizes by a finite fallback. For every guard $g$ and every other variable $`x_i`$ in its group, add
```math
 (\neg g\vee \pm x_i\vee \pm x_j)
```
with all four sign pairs. Use as $j$ the successor of $i$ in cyclic order with $g$ omitted. Deduplicate clauses. These proper clauses force just the guards to zero. Each variable gains $`O(\log n)`$ occurrences. One can first clone every occurrence of an original variable and enforce agreement around a cycle by implications padded with both signs on a distinct third name. Choose the padding names with bounded load, for example among a constant number of consecutive successors avoiding both names, using one outgoing edge at each copy. Omit singleton cycles. This gives the NP-hardness assertion for the extended sources.

1. For internal extension use the old history on $N$ names. Pad its affine rows by zeros at the guards. There is no change to the activation pair, the answer or the distribution. The auxiliary clauses count as extra reflections of the extended preparation. Require the guards zero on verification. Here $`d\ge n/3`$. This version allows extra operations compared with a demand for reflections of the old source alone.
2. Alternatively take the extended source as the public input and use exactly the ordinary history at size $n$, including fresh random coefficients on the guards. The two public distributions differ. Projecting an actual witness still gives a witness of the old source. The number of extended solutions is at most $`2^N`$, so widths above $`5n/6`$ have exponentially small live probability. Else $`d\ge n/6`$.

On a consistent affine system, write $`x=b+Ry`$ with $R$ a uniformly randomized basis of the kernel. Sample independently of the work computing a candidate. Reject inconsistencies. A good seed has the stated dimension bound and projects surjectively on the guards of each group. In the internal version this holds automatically. In the printed version, before testing liveness or masks the random kernel conditional on dimension is uniform. A fixed nonzero vector supported on a group's guards annihilates it with probability at most $`2^{-d}`$. A union bound over at most $`n 2^{2r}`$ choices suffices. To condition on forcing divide the estimates by the [forced mass](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced), at least $`3/(32q)`$ for the relevant history size. Invertibility tests, pivoting and the basis randomization are polynomial. Cap the rejection sampler of a uniform invertible binary matrix after $`n^2`$ trials, using its constant lower bound on success. Return fairly on timeout or a failed public rank test.

Let $W$ consist of the words $y$ for which each group has at least one guard set to one. In the full free cube the excluded fraction $`\eta`$ is at most $`n2^{-r}`$. Given a surviving word $`x_*=b+Ry_*`$, put $`z=y+y_*`$. Membership in these coordinates requires a nonzero guard part of $`Rz`$ in every group, independently of which true word is used. For **each fixed** $`z\ne0`$, the chance of exclusion over the basis is at most $`2n2^{-r}`$, since $`Rz`$ is uniform over nonzero kernel vectors. The origin is always excluded.

## Reading the physical violations

Use $X$ for the single-bit interchange. The normalized dual columns of the tilt are
```math
 D=\left(\frac{I-\tau X}{\sqrt{1+\tau^2}}\right)^{\otimes d},\qquad
 D_y=D|y\rangle .
```
The singular values lie between $`1/n`$ and $n$, with ratio $`\kappa=e^{d\beta}\le n`$. For a set $S$ of free words write $`P_S`$ for orthogonal projection onto the span of its columns $`D_y`$. When $S$ is a single clause's violation set, $`I-2P_S`$ is the physical [eight-address reflection](simulating-moving-clause-tests-after-eliminating-the-public-hash.md#physical-implementation). This follows also by duality with the product tilt. We never assume arbitrary preparation of $D$ on the data.

We use ancillary blocks of unitaries with polynomial normalization. The support projector of $`\sum_i P_{S_i}`$ gives the union. The kernel projector of $`\sum_i (I-P_{S_i})`$ gives the intersection, since the columns are a basis. Before averaging, every nonzero eigenvalue of either sum is at least $`\kappa^{-2}`$. Indeed
```math
 P_{S_i}\succeq \|D\|^{-2}D\,{\bf1}_{S_i}D^* ,
```
where the indicator acts diagonally. Sum and bound below by the corresponding expression on the union, which has the same support and the claimed gap by the least singular value of the restricted columns. For complements of **projectors**, use columns of $`D^{-*}`$ indexed by the set complements. In general $`I-P_S\ne P_{S^c}`$.

A guard being one is a union of the four violations. Hence $`P_W`$ uses a constant number of levels of unions and intersections. On $W$, the event $`x_i=a`$ is also accessible for both values. Take the union over guards $`g\ne x_i`$ of the two violations specifying $`g=1,x_i=a`$, and when $`x_i`$ is itself a guard and $`a=1`$, add its own violation union. Intersect with $W$. A nonzero guard in the group witnesses the condition even for $`a=0`$. This supplies both subspaces despite the failure of Boolean complementation. Constant-size Boolean functions of the physical bits use unions of their patterns.

### One clock for many label bits

Suppose we have split $W$ into zeros and ones separately for each of $s$ binary readings, with both projectors $`P_{i,0},P_{i,1}`$ available. We want to form an injective label $`f(y)`$ on $W$ by a binary affine map of these readings. The map has $d$ output bits. It may depend on verified auxiliary work. Let $J$ be the matrix of columns $`D_y`$ on $W$, and let $`P=J(J^*J)^{-1/2}`$ be its isometric polar part. Use the Moore–Penrose inverse denoted by $`+`$. Form
```math
 O_i=P_{i,1}(P_{i,0}+P_{i,1})^+,\qquad
 T_i=(I-O_i)\otimes I+O_i\otimes X^{a_i}.
```
Here $`X^{a_i}`$ adds the binary vector $`a_i`$ contributed by reading $i$. The constant part is a work translation. The two column spans are a direct sum. Decomposing the identity on their total span by multiplying the two summands by the same inverse shows that $`O_i`$ takes precisely the component in the second summand. It vanishes on the orthogonal complement of the total span. It is generally oblique.

On the span of $J$, each $`T_i`$ acts through the same change of basis $J$ as a controlled permutation. Off that span it is identity. Every contiguous product therefore has norm at most $`\kappa`$, even though multiplying all the individual block normalizations could cost exponentially. Extend $J$ on the complement by an orthonormal basis. Its condition number is unchanged or bounded by $`\kappa`$ since the column norms are one. Invert just
```math
 C=I-\sum_{i=1}^s|i\rangle\langle i-1|\otimes T_i .
```
The inverse is lower triangular with these contiguous products as entries, including identities. Thus $`\|C^{-1}\|\le (s+1)\kappa`$ and $`\|C\|\le 1+\kappa`$. The [Lean clock calculation](../lean/HistoryOfObliqueClauseLabels.lean) checks both inverse identities, the corner product, common basis substitution and the norm bound over a real inner product space. The matrices here can be taken real, or the complex space regarded as real.

Take the last-first corner with data initially projected by $`P_W`$ and label initialized to zero. Including the constant translation gives the block
```math
 V=\sum_{y\in W}|D_y\rangle |f(y)\rangle \langle y|J^+ .
```
Its output columns before $`J^+`$ are orthonormal, by injectivity and normalization. Its nonzero singular values thus lie between $`1/n`$ and $n$. Its polar part, zero on the complementary input, is
```math
 U=\sum_{y\in W}|D_y\rangle |f(y)\rangle\langle y|P^* .
```
The output label is ancillary. The input data columns of this last formula are **orthonormalized**. Assuming we could copy a label unitarily from the original nonorthogonal columns would fail inner product preservation.

### Implementation and prior operations

Grant [Gilyén, Su, Low and Wiebe, version one, Theorems 26, 31, 41 and 58](https://arxiv.org/pdf/1806.01838v1) for singular vector transformation, spectral threshold, pseudoinverse and simulation with a supplied block. [Berry's time registers](https://arxiv.org/pdf/1010.2745#page=3) already turn a sequence of updates into one linear system. The [compression gadget, Lemma 3](https://arxiv.org/pdf/2208.06941#page=15) reuses space when multiplying blocks. That gadget alone does not bound the accumulated normalization. Here the same change of basis bounds the entire inverse. The problem-specific steps are exposing both sides of a split by proper violations, obtaining $V$ from them, and using the output columns to generate rotations at the right price.

For clarity the weaker polynomial precision needed here also follows by a direct construction.

* Form sums and products with selectors and separate ancillary blocks. Reverse the gates for adjoints. Embed rectangular maps by zero padding of work registers. The initial blocks use the identity and the actual controlled reflections. Products within one level have bounded length, and indexed sums have polynomial length with polynomial coefficient sum. The long chain enters as a **sum** in $C$.
* To transform a block of a unitary $B$, use the Hermitian unitary with off-diagonal entries $`B,B^*`$ and compress to clean work. The result is the Hermitian dilation of the block, with the extra two-state selector retained. Multiplication of this unitary by the reflection positive on clean work has eigenphases with cosine equal to the compressed eigenvalue on the corresponding invariant planes. Indeed a clean eigenvector and its image span such a plane, with the scalar cases at the endpoints.
* Estimate the phase, apply an ancillary rotation encoding the desired bounded function of the cosine, and undo estimation. With polynomial Lipschitz constant, inverse-polynomial phase resolution and a polynomially small failure probability suffice. For instance the usual Fourier phase estimate puts constant mass in a fixed number of nearest bins by its geometric sum, and taking a reversible median of cosine estimates suppresses the tail. On each eigenphase the norm error before undoing is at most the maximum good-bin rotation error plus twice the square root of the tail probability. For a real scalar block the square-root completion is uniformly Hölder of exponent one half. For exponentiation use just a unit phase. The two eigenphases give the same function on the clean compression.
* Threshold, reciprocal and odd sign can interpolate across the unused spectral intervals after normalization. Set the value at zero as needed and scale reciprocals by a polynomial bound. The Hermitian dilation gives the two polar blocks by odd sign. A Hermitian compression can also be used alone by preparing the positive selector superposition. All cutoffs have inverse-polynomial gaps including normalization. The number of nested transformations is bounded independently of $n$. Working backward, choose inner accuracy to cover the outer polynomial count of uses and scales. Equivalently fix the smooth interpolants first and approximate each success block by telescoping polynomial circuits. For block errors one can compare to an exact unitary completion using the square-root bound as detailed below.

For the last error step, if a unitary has compressed columns with top block $A$, its remaining rows on those columns can be written $`Y\sqrt{I-A^*A}`$ for an isometry $Y$, enlarging unused work as necessary. Replace $A$ by the desired contraction within norm $`\epsilon`$ and keep $Y$. The columns change by $`O(\sqrt\epsilon)`$ by operator monotonicity of square root applied in both directions with slack $`2\epsilon I`$. Two isometries this close extend using a left unitary $`O(\sqrt\epsilon)`$ from identity. For instance take the polar part of the map sending the old frame to the new one and projecting its old complement onto the new complement. This map differs from identity by at most three times the frame distance. Thus the exact-block comparison, including inverse uses, costs only a fixed number of square-root losses through these levels. Arbitrary inverse-polynomial final accuracy is available. All reflections on work and all selector, precision and clock operations act outside the data. No outcome is renormalized.

## From the label to the right neighbor

Use $`f(y)=y+y_*`$. Given $`x_*`$ computed in the work, a left inverse of $R$ applied to $`x+x_*`$ gives this label from the physical bit readings. In the special XOR implementation below the label instead comes from residuals. In label coordinates let $K$ be a real skew matrix of disjoint oriented one-bit edges, entries $`1,-1`$, never using the origin. Write $`K_W`$ for its principal restriction to labels in $W$, indexed back by their $y$'s. The exact block identity is
```math
 U^*(I\otimes K)U=-\tanh(\beta)\,P K_W P^* .
```
Indeed adjacent labels correspond to adjacent free words. Their dual column inner product is $`-2\tau/(1+\tau^2)=-\tanh\beta`$. This small factor can be paid once per **rotation**, by simulating the Hermitian generator obtained by multiplying the skew matrix by the imaginary unit, for signed time scaled by $`1/\tanh\beta`$. It costs polynomial time, acts trivially on the complement, and uses fresh work to any required accuracy. The matchings below are elementary reversible work operations with an inactive flag for unused vertices.

On the entire punctured label cube perform the following sequence.

1. For $`j=2,\ldots,d`$, rotate bit $j$ through $`\pi/4`$, sending its uniform two-vector to bit zero whenever the earlier prefix is nonzero. On uniform input the amplitude first having a one at $j$ ends on $`e_j`$ with coefficient $`2^{-j/2}`$, divided by the initial punctured norm $`\sqrt{1-2^{-d}}`$.
2. Collapse this list of positive amplitudes to $`e_1`$ by ordinary two-coordinate rotations. Each rotation with $`e_j`$ uses the path $`e_j,e_j+e_1,e_1`$, exchanging the first two by a signed quarter turn, rotating, then undoing the exchange. Flip the sign at $`e_1`$ by a half turn with $`e_1+e_2`$.
3. Undo the collapse corresponding to equal positive amplitudes. The result is minus the unit uniform vector $v$ on the $d$ neighbors of the true word, now expressed in free coordinates.

There are $`O(d)`$ steps. Angles use partial Euclidean norms of the two lists and are computable to polynomially many bits. The minus sign is optional asymptotically. It makes the surviving initial overlap add to the neighbor contribution in the small examples.

Deleting edges incident with excluded labels costs $`o(1)`$ in mean norm. Compare each step on its **ideal** incoming vector in label coordinates, independent of the basis. For every endpoint in each matching, the probability of losing that edge is at most $`4n2^{-r}`$. The mean squared mass touched by deletions is at most this same quantity. The step error is at most twice its root in mean norm, so telescoping works even with the same random basis at every step. No independence across steps is used. All target neighbors are present except with probability at most $`2dn2^{-r}`$.

Two endpoint checks are important because $P$ is not the computational basis.

* Let $w$ be the unnormalized restriction of $o$ to $W$, and $`Do=\lambda o`$. Then $`\lambda\ge1/n`$, $`\|Jw-\lambda o\|\le n\sqrt\eta`$ and $`J^*o=\lambda w`$. Consequently $`\|(J^*J-\lambda^2 I)w\|\le n^2\sqrt\eta`$. Dividing the spectral difference by at least $`\lambda`$ shows $`\|Jw-\lambda Pw\|\le n^3\sqrt\eta`$. Thus $`Pw`$ is within $`O(n^4\sqrt\eta)`$ of the actual start. The removed origin alone has squared mass $`2^{-d}`$. This accounts for the initial restriction when comparing with the ideal punctured vector.
* When the neighbors are present, also write $v$ for the restricted vector. Then $`\|Pv-Jv\|\le\|(J^*J-I)v\|\le\|(D^2-I)v\|`$, with zero extension on the right. Both this last norm and $`\|(D-I)v\|`$ are $`o(1)`$. For $`k=1,2,4`$, let $`a_k,b_k`$ be the diagonal and off-diagonal entries of the $k$-th power of the one-site factor of $D$. The exact moment is
```math
 \langle v,D^k v\rangle=a_k^d(1+(d-1)(b_k/a_k)^2)=1+O(d\beta^2).
```
  This uses distance two between distinct neighbors and $`a_k=1+O(\beta^2), b_k=O(\beta)`$. A triangle bound summing all the single-column errors would be too costly.

We have therefore prepared $`-v+o(1)`$ in mean norm with all work retained. Such precision alone would not certify the claimed small probability at the **center**. Each primitive reflection fixes the tilted true word
```math
 G_*=\frac{(|0\rangle+\tau |1\rangle)^{\otimes d}
             \text{ translated by } y_*}{(1+\tau^2)^{d/2}}
     =|y_*\rangle+\tau\sqrt d\, v+O(d\tau^2)
```
in norm expansion. The initial overlap is $`2^{-d/2}(1+\tau)^d/(1+\tau^2)^{d/2}`$, exponentially small. Its norm against all work stays fixed throughout every exact controlled query and work gate. Synthesize the physical queries to sufficiently high inverse-polynomial total accuracy. Taking the work-valued inner product with $`G_*`$ now gives center amplitude of norm at least $`(1-o(1))\tau\sqrt d`$ in mean, and hence (1) by squaring. A coherent record of the computed word, clock and basis makes this comparison valid in each branch separately.

For the upper bound the [last single change of slope](checking-a-short-list-at-one-random-slope-of-the-public-reader.md#pricing-the-change) applies. It uses just linearly many free bits, at most polynomially many survivors after discarding tiny forced mass, and their mutual distances after the independent random basis change. For any two distinct surviving words the free difference is uniform nonzero, also for the internal extension. Thus the same proof applies to either version. This proves sharpness at this slope when a verified candidate is obtained with high probability.

## Paying for the center

On a given history use [one inverse at the supplied hash](what-one-inverse-at-the-original-forced-hash-recovers.md) in auxiliary work with fresh mask registers. Check the output on the original bucket. On failure return fairly. On success compute the label translation from the checked candidate, apply the preparation, verify the actual data word and use **its** tag at the original question. The conditional probability of obtaining a usable translation is at least a constant times $`\delta^2/(1+\log(1+\log(1/\delta)))`$. Multiply by (1), using the uniform dimension lower bound and paying the exceptional mass. This proves the transfer. All the operations can keep their records and be reversed. The circuit pays both public trial constructions, every forward and inverse gate, the source preprocessing, all visits and both checks even on flexible, dead and negative inputs. It never draws a conditional history.

Alternatively, a uniform reader satisfying QBIAS on all proper sources would give a SAT algorithm by [clean extraction](one-witness-from-the-average-over-forced-histories.md#one-coherent-attempt). With this **hypothesis** one can solve the supplied bucket itself by standard gate extension and bit fixing with polynomial repetition and verification. Thus the leading conditional mean $`(1+o(1))\mathbb E[d\mid\text{forced}]\beta^2/4`$ would be attainable. In the converse direction even a direct inverse-polynomial reader just on the printed extensions of bounded-occurrence inputs would suffice for SAT by applying clean extraction there and projecting. These are implications. They do not assume a solution supplied for free.

### An unconditional test

Suppose the original clauses come in groups of four specifying the violating patterns of a parity equation, with incidence matrix $B$ of full column rank and a consistent target. Use as readings the violations of these signed equations and the guard bits. For a parity equation split using the two sets of four patterns, read through the guard clauses above. With $`H=\mathrm{diag}(B,I)`$, take any left inverse of $`HR`$. Applying it to these readings gives $`y+y_*`$ whenever a solution survives. The left inverse uses only unsigned coefficients. The complementary orientation of a violated triple is determined by the printed four clauses. There is no signed linear solve in this preparation. On a dead hash the final verifier still returns no word. Thus (1) is unconditional here.

For comparison, the [measured all-pass proof](simulating-moving-clause-tests-after-eliminating-the-public-hash.md#why-the-retained-terms-are-small) still gives a negligible direct rate on the **printed** extensions of bounded-occurrence originals. Keep a fixed clock exponent and target inverse power. Fix the expansion order $l$ there first. The recurrence on the number of touched names makes $`C_{l,\Delta}`$ polynomial in $`\Delta`$ for fixed $l$. At $`\Delta=O(\log n)`$, take the final distinct-clause window $`k=(\log n)^D`$ rounded up, with a fixed $D$ large enough that $`k/C_{l,\Delta}`$ dominates $`\log n`$. The perturbation estimate still tends to zero as $`n^{-1/12}`$ times a polylogarithm or better, and the union bound in (3) there still has only $`\exp(\mathrm{polylog}(n))`$ tests. The dimension is linear by the guard count. This proves the stated loss by the same stretch and frequency arguments. Enumerating that whole window need no longer be polynomial. We use only the direct probability comparison here.

## Checks

[The replay](../experiments/copying_oblique_labels_of_public_clause_violations.py) uses four original bits, a planted parity system and one small guard group. The printed extension has either four guards and 4,103 activation names, or two guards and 2,087 names. A literal affine restriction leaves four free bits. It constructs the individual signed reflections by dense orthogonalization, recovers the bit subspaces by sums, inverts the $`1280`$-dimensional clock and compares both the resulting map and its polar part with the direct column formulas. The signed solve for the planted center is absent from the preparation. Only the checker uses the plant to predict its result.

* With four guards all fifteen nonzero labels are present. The minimum observed positive sum eigenvalue is $`0.347414`$. Replacing oblique by orthogonal reads changes the map by $`2.7410`$ in Frobenius norm. Raw hit probability is $`0.370772124`$.
* With two guards twelve labels remain. The hit probability is $`0.0386522039`$. Flipping one affine constant gives a dead test with zero hit. There are $`384`$ signed lift checks across the three runs. Both polarities and all $`64`$ low masks pass the full final inverse check including the fair fallback.
* These are small matrix tests of the clock, compressed generators and inverse. They neither execute a gate decomposition at large scale nor approximate the asymptotic constant from small dimension. The single-cube moment check separately goes to $`n=10^{16}`$. [Lean 4.19](../lean/HistoryOfObliqueClauseLabels.lean) checks the clock identities and bound at trust zero with the standard three axioms. The algorithm, uniform compilation and probability arguments are mathematical.

The first missing operation on an arbitrary satisfiable input is obtaining useful orientation of the label cube, or an alternative initial forcing signal, at polynomial cost. The signed XOR shortcut uses the actual linear equations. Membership in the guarded sector alone carries no such orientation.
